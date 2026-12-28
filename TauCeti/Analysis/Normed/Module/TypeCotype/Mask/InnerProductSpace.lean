/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
import TauCeti.Probability.RandomSums.Norm.Orthogonal

/-!
# Mask constants of inner product spaces

At moment two, orthogonality of the row and of the column coefficients turns the double random norm
of an array in an inner product space into a multiple of its Euclidean norm
(`MeasureTheory.Measure.doubleNorm_two_eq`). Multiplying the entries by scalars of absolute value
at most one does not increase the Euclidean norm, so both mask constants, for the full and for the
lower triangular class, are at most one (`TauCeti.TypeCotype.maskConst_two_le_one`). For a centered
unimodular law, for instance a unit law, and a nontrivial space they are equal to one
(`TauCeti.TypeCotype.maskConst_two_eq_one`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5.a, pp. 130–132.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {M : Mask}

/-- For a centered probability law with finite second moment, the mask constants of an inner
product space at moment two are at most one. -/
theorem maskConst_two_le_one (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) :
    maskConst H M ν 2 ≤ 1 := by
  refine maskConst_le_of_forall fun k x a ha ↦ ?_
  rw [one_mul, doubleNorm_two_eq hν h0, doubleNorm_two_eq hν h0]
  gcongr
  simp only [PiLp.norm_eq_of_L2]
  gcongr with ij
  simpa [norm_smul] using
    mul_le_of_le_one_left (norm_nonneg _) (Mask.allowed_full_iff.1 ha.full ij)

/-- For a centered unimodular probability law, the mask constants of a nontrivial inner product
space at moment two are equal to one. Unit laws satisfy the hypotheses by
`MeasureTheory.Measure.IsUnitLaw.ae_norm_eq_one` and
`MeasureTheory.Measure.IsUnitLaw.integral_id`. -/
theorem maskConst_two_eq_one [Nontrivial H] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (h0 : ∫ z, z ∂ν = 0) :
    maskConst H M ν 2 = 1 :=
  le_antisymm (maskConst_two_le_one
    (.of_bound aestronglyMeasurable_id 1 (hν.mono fun _ hz ↦ hz.le)) h0)
    (one_le_maskConst hν two_ne_zero)

end TauCeti.TypeCotype
