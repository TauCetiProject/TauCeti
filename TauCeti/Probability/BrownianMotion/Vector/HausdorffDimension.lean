/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct

import TauCeti.Probability.BrownianMotion.Vector.Regularity
import TauCeti.Topology.MetricSpace.HausdorffDimension

/-!
# Brownian motion at most doubles the Hausdorff dimension of time sets

For a standard Brownian motion `W` in a finite-dimensional real inner-product space `E`
(`TauCeti.Probability.IsBrownian W P`), almost surely, simultaneously for every set of times
`A ⊆ ℝ≥0`, the image `W(A)` has Hausdorff dimension at most `2 dimH A`. The exceptional null set
does not depend on `A`.

Almost every path is locally Hölder of every exponent `γ < 1 / 2`
(`TauCeti.Probability.IsBrownian.ae_exists_holderOnWith`), and a map that is locally Hölder of
every exponent below `1 / 2` at most doubles the Hausdorff dimension
(`TauCeti.dimH_image_le_of_locally_holder_on_of_lt`).

The bound is the upper half of McKean's dimension doubling theorem; it is not sharp when
`2 dimH A` exceeds the dimension of `E`, since `dimH W(A) ≤ dimH E`.

## Main results

* `TauCeti.Probability.IsBrownian.ae_forall_dimH_image_le`: almost surely, for every `A ⊆ ℝ≥0`,
  `dimH ((W · ω) '' A) ≤ 2 * dimH A`.

## References

* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Corollary 6.4.2 (p. 171) and the upper bound in the proof of Theorem 7.1.2 (p. 199).
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {W : ℝ≥0 → Ω → E}

/-- **Uniform dimension bound for Brownian images.** Almost surely, simultaneously for every set
of times `A ⊆ ℝ≥0`, the image of `A` under the path of a Brownian motion in a finite-dimensional
real inner-product space has Hausdorff dimension at most `2 * dimH A`. -/
theorem IsBrownian.ae_forall_dimH_image_le (hW : IsBrownian W P) :
    ∀ᵐ ω ∂P, ∀ A : Set ℝ≥0, dimH ((W · ω) '' A) ≤ 2 * dimH A := by
  filter_upwards [hW.ae_exists_holderOnWith] with ω hω A
  have h2 : 2 * dimH A = dimH A / ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, div_eq_mul_inv, inv_inv, mul_comm]
  rw [h2]
  refine dimH_image_le_of_locally_holder_on_of_lt (by norm_num) fun γ _ hγ t _ ↦ ?_
  obtain ⟨C, hC⟩ := hω γ (by rw [one_div]; exact_mod_cast hγ) (t + 1)
  exact ⟨C, Iic (t + 1), mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t)), hC⟩

end TauCeti.Probability
