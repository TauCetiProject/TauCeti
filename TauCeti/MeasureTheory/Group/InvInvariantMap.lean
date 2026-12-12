/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure

/-!
# Images of inversion-invariant measures under homomorphisms

A group homomorphism `f : G →* H` commutes with inversion, `f x⁻¹ = (f x)⁻¹`. Hence the image of
an inversion-invariant measure on `G` under an almost everywhere measurable homomorphism is
inversion-invariant on `H`; for instance, the image of the Haar probability measure of a compact
subgroup under its inclusion. The additive counterpart is stated for negation.

The measurability hypothesis cannot simply be dropped: Mathlib sends the image of a nonzero measure
under a map that is not almost everywhere measurable to a Dirac mass at an arbitrary point
(`MeasureTheory.Measure.map_of_not_aemeasurable_of_ne_zero`).

## Main results

* `MeasureTheory.Measure.isInvInvariant_map`: the image of an inversion-invariant measure under an
  almost everywhere measurable group homomorphism is inversion-invariant.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean`: the argument of the inversion-invariance
  instance for the image of Haar measure under `New.embedH` there, stated here for any almost
  everywhere measurable group homomorphism.
-/

public section

namespace MeasureTheory.Measure

/-- **Images of inversion-invariant measures.** The image of an inversion-invariant measure under
an almost everywhere measurable group homomorphism is inversion-invariant. -/
@[to_additive /-- **Images of negation-invariant measures.** The image of a negation-invariant
measure under an almost everywhere measurable additive group homomorphism is negation-invariant.
-/]
theorem isInvInvariant_map {G H F : Type*} [Group G] [MeasurableSpace G] [DivisionMonoid H]
    [MeasurableSpace H] [MeasurableInv G] [MeasurableInv H] [FunLike F G H] [MonoidHomClass F G H]
    (μ : Measure G) [μ.IsInvInvariant] {f : F} (hf : AEMeasurable f μ) :
    (μ.map f).IsInvInvariant := by
  have hf' : AEMeasurable f (μ.map Inv.inv) := by rwa [map_inv_eq_self]
  have h_comm : Inv.inv ∘ (f : G → H) = f ∘ Inv.inv := funext fun x ↦ (map_inv f x).symm
  refine ⟨?_⟩
  rw [Measure.inv, measurable_inv.aemeasurable.map_map_of_aemeasurable hf, h_comm,
    ← hf'.map_map_of_aemeasurable measurable_inv.aemeasurable, map_inv_eq_self]

end MeasureTheory.Measure
