/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareFunction.Bounds
public import TauCeti.Probability.Martingale.TypeCotype.LowerBound
import TauCeti.Basic.Real.ConjExponents

/-!
# Sharp constants for martingale square functions

For a nonzero Hilbert space, the optimal constant in the estimate of the terminal value
by the square function is `p - 1` for `2 ≤ p`. In the reverse direction it is
`Real.conjExponent p - 1` for `1 < p ≤ 2`. The square function includes the initial value.

These characterizations combine the Hilbert space estimates with the general lower bounds
for martingale type and cotype at inner exponent two.

## Reference

* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), Theorem 3.1, pp. 87–88.
-/

public section

open scoped NNReal

namespace TauCeti

variable {p : ℝ} {C : ℝ≥0}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Nontrivial H]

/-- **Burkholder's sharp terminal value estimate** for a nonzero Hilbert space, `2 ≤ p`.
The inequality `‖fₙ‖ₚ ≤ C ‖Sₙ‖ₚ` holds on all finite probability spaces exactly for
`C ≥ p - 1`. -/
theorem martingaleTypeBound_two_hilbert_iff (hp : 2 ≤ p) :
    MartingaleTypeBound H 2 p C ↔ p - 1 ≤ (C : ℝ) := by
  refine ⟨fun h ↦ h.sub_one_le one_lt_two, fun h ↦ ?_⟩
  have hp₁ : 1 < p := by linarith
  exact (martingaleTypeBound_hilbert H hp₁).mono (by norm_num) le_rfl
    (by rwa [Real.max_conjExponent_of_two_le hp, Real.toNNReal_le_iff_le_coe])

/-- **Burkholder's sharp square function estimate** for a nonzero Hilbert space, `1 < p ≤ 2`.
The inequality `‖Sₙ‖ₚ ≤ C ‖fₙ‖ₚ` holds on all finite probability spaces exactly for
`C ≥ p' - 1`. -/
theorem martingaleCotypeBound_two_hilbert_iff (hp : 1 < p) (hp₂ : p ≤ 2) :
    MartingaleCotypeBound H 2 p C ↔ Real.conjExponent p - 1 ≤ (C : ℝ) := by
  refine ⟨fun h ↦ h.conjExponent_sub_one_le one_lt_two, fun h ↦ ?_⟩
  exact (martingaleCotypeBound_hilbert H hp).mono (by norm_num) le_rfl
    (by rwa [Real.max_conjExponent_of_le_two hp hp₂, Real.toNNReal_le_iff_le_coe])

end TauCeti
