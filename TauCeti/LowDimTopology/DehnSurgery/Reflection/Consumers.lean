/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.DehnSurgery.LensSpace
public import TauCeti.LowDimTopology.DehnSurgery.Reflection.Basic
public import TauCeti.LowDimTopology.DehnSurgery.Unknot

/-!
# Consumers of solid torus neighbourhood reflection

The standard unknot framing stays the zero framing after disc reflection, while every surgery
coefficient `p/q` becomes `-p/q`.  Consequently the usual lens-space filling theorem can be read
through the reflected boundary framing.
-/

public section

noncomputable section

open scoped OnePoint

open CategoryTheory Limits
open Metric

namespace TauCeti

variable
  (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))

/-- The reflected standard neighbourhood of the unknot still has framing number zero. -/
theorem framingNumber_unknotSolidTorus_comp_conjDisc :
    (isSolidTorusNeighborhood_unknotSolidTorus.comp_conjDisc).framingNumber h₁ h₂ = 0 := by
  rw [IsSolidTorusNeighborhood.framingNumber_comp_conjDisc h₁ h₂
      isSolidTorusNeighborhood_unknotSolidTorus,
    framingNumber_unknotSolidTorus, neg_zero]

/-- In the reflected standard unknot framing, a slope formerly valued `p/q` is valued `-p/q`. -/
theorem unknotSlopeValue_comp_conjDisc {p q : ℤ}
    (s : Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H)
    (hs : isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.value s =
      slopeValue (p, q)) :
    (isSolidTorusNeighborhood_unknotSolidTorus.comp_conjDisc).framedBoundaryTorus.value
        (isSolidTorusNeighborhood_unknotSolidTorus.slopeEquivCompConjDisc.symm s) =
      slopeValue (-p, q) := by
  rw [IsSolidTorusNeighborhood.value_slopeEquivCompConjDisc_symm, hs,
    ← IsSolidTorusNeighborhood.slopeValue_neg_fst]

namespace DehnFilling

variable {p : ℕ} [NeZero p] {ℓ : Fin 2 → (ZMod p)ˣ} {q : ℤ}
  {Y : Type*} [TopologicalSpace Y]

/-- The lens-space surgery theorem read through the reflected unknot framing: the reflected
coefficient `-p/q`, transported to the original boundary, is the usual `p/q` filling slope. -/
theorem nonempty_homeomorph_lensSpace_of_reflectedUnknot_slopeValue
    (hℓ : (ℓ 1 : ZMod p) = -q * ℓ 0)
    (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (isSolidTorusNeighborhood_unknotSolidTorus.slopeEquivCompConjDisc
        ((isSolidTorusNeighborhood_unknotSolidTorus.comp_conjDisc).framedBoundaryTorus.slopeEquiv
          |>.symm (slopeValue (-(p : ℤ), q)))) Y)
    {A : GL (Fin 2) ℤ}
    (hA : Isotopic F.gluing.toContinuousMap A.torusHomeomorph.toContinuousMap) :
    Nonempty (Y ≃ₜ LensSpace p ℓ) := by
  have hslope :
      isSolidTorusNeighborhood_unknotSolidTorus.slopeEquivCompConjDisc
          ((isSolidTorusNeighborhood_unknotSolidTorus.comp_conjDisc).framedBoundaryTorus.slopeEquiv
            |>.symm (slopeValue (-(p : ℤ), q))) =
        isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
          (slopeValue ((p : ℤ), q)) := by
    rw [show slopeValue (-(p : ℤ), q) =
      OnePoint.map Neg.neg (slopeValue ((p : ℤ), q)) from
        IsSolidTorusNeighborhood.slopeValue_neg_fst ((p : ℤ), q)]
    exact isSolidTorusNeighborhood_unknotSolidTorus.slopeEquivCompConjDisc_slopeEquiv_symm_map_neg _
  let F' : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
        (slopeValue ((p : ℤ), q))) Y :=
    { exteriorEmbedding := F.exteriorEmbedding
      isClosedEmbedding_exteriorEmbedding := F.isClosedEmbedding_exteriorEmbedding
      solidTorusEmbedding := F.solidTorusEmbedding
      isClosedEmbedding_solidTorusEmbedding := F.isClosedEmbedding_solidTorusEmbedding
      gluing := F.gluing
      exteriorEmbedding_exteriorBoundaryInclusion :=
        F.exteriorEmbedding_exteriorBoundaryInclusion
      range_union_range := F.range_union_range
      range_inter_range_subset := F.range_inter_range_subset
      fillingSlope_gluing := F.fillingSlope_gluing.trans hslope }
  exact F'.nonempty_homeomorph_lensSpace_of_unknot_slopeValue hℓ hA

end DehnFilling

end TauCeti
