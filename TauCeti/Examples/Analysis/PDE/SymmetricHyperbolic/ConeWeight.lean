/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.ConeWeight
import TauCeti.Analysis.Matrix.DotProduct

/-!
# Checks for the weight of the local energy

* **Speed `0`.** A system with symmetric spatial coefficients and propagation speed `0` has every
  `Aʲ = 0`: the speed bound in the direction `eⱼ` makes the quadratic form of `Aʲ` vanish, and a
  symmetric matrix with vanishing quadratic form is `0`
  (`Examples.eq_zero_of_isPropagationSpeed_zero`).
* **The weight at the centre.** At `t = 0` the weight is positive at the centre exactly when
  `|ε| < R`, and it vanishes at every point at distance at least `R` from the centre when
  `c t ≥ 0`.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.Examples

variable {n N : ℕ}

/-- **Speed `0`.** If the spatial coefficients are symmetric and `0` is a propagation speed, then
every spatial coefficient vanishes. -/
theorem eq_zero_of_isPropagationSpeed_zero {S : LinearSystem n N}
    (hsymm : ∀ j t x, (S.A j t x).IsSymm) (h0 : S.IsPropagationSpeed 0) (j : Fin n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : S.A j t x = 0 := by
  refine ((isHermitian_iff_isSymm.2 (hsymm j t x)).forall_star_dotProduct_mulVec_self_eq_zero_iff
    (𝕜 := ℝ)).1 fun ξ ↦ ?_
  have key := ((S.isPropagationSpeed_iff 0).1 h0).2 t x (EuclideanSpace.single j 1)
    (by simp) ξ
  simp only [zero_mul, abs_nonpos_iff, sum_mulVec, smul_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul] at key
  simpa [ite_mul, star_trivial] using key

/-- **The weight at the centre.** At `t = 0` the weight is positive at the centre exactly when
`|ε| < R`. -/
example (ε c R : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 < coneWeight ε c R x₀ 0 x₀ ↔ |ε| < R := by
  simp [coneWeight_pos_iff]

/-- For `c t ≥ 0` the weight vanishes at distance at least `R` from the centre. -/
example {ε c R t : ℝ} (hct : 0 ≤ c * t) {x₀ x : EuclideanSpace ℝ (Fin n)} (hx : R ≤ ‖x - x₀‖) :
    coneWeight ε c R x₀ t x = 0 :=
  coneWeight_eq_zero_of_le (by linarith)

end TauCeti.SymmetricHyperbolic.Examples
