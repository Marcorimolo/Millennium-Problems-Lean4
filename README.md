import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

namespace RiemannTarget

/-- 
Paso 1: Identidad algebraica. 
Probamos que 3 + 4cos(x) + cos(2x) es exactamente 2(1 + cos(x))^2.
-/
theorem mertens_trig_identity (x : ℝ) : 
    3 + 4 * cos x + cos (2 * x) = 2 * (1 + cos x)^2 := by
  rw [cos_two_mul]
  ring

/-- 
Paso 2: Desigualdad de Mertens.
Probamos que la expresión es siempre mayor o igual a cero.
-/
theorem mertens_trig_ineq (x : ℝ) : 
    3 + 4 * cos x + cos (2 * x) ≥ 0 := by
  rw [mertens_trig_identity]
  apply mul_nonneg
  · norm_num
  · apply sq_nonneg

end RiemannTarget