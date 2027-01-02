/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergSteenrod.Cell.RayExcision

/-! # The shift on punctured vector spaces is natural in the homology theory -/

public noncomputable section

open CategoryTheory Limits TauCeti TauCeti.TopTriple

universe u

namespace TopPair.HomologyPretheory

variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
    (H : HomologyPretheory.{u} C c) [H.HasPairSequence] {i j : ι}

/-- The connecting map of a triple is an isomorphism if the total pair vanishes
in the two adjacent degrees. -/
theorem isIso_tripleδ_of_isZero (T : TopTriple.{u}) (hij : c.Rel i j)
    (hi : IsZero ((H.Hₚ i).obj (totalPair.obj T)))
    (hj : IsZero ((H.Hₚ j).obj (totalPair.obj T))) :
    IsIso ((H.tripleδ i j).app T) := by
  have : Mono ((H.tripleδ i j).app T) :=
    ((H.exact_triple_outer i j hij T).exact 0).mono_g (hi.eq_of_src _ _)
  have : Epi ((H.tripleδ i j).app T) :=
    ((H.exact_triple_inner i j hij T).exact 0).epi_f (hj.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable [H.IsHomotopyInvariant] [H.HasExcisionIso] (E : Type u)
  [Zero E] [TopologicalSpace E] [T1Space E] [MulActionWithZero ℝ E] [ContinuousSMul ℝ E]

/-- Passing from the punctured product to the punctured base decreases the
degree by one. The order of the new real coordinate fixes the convention. -/
def punctureShift (hij : c.Rel i j) :
    (H.Hₚ i).obj (TopPair.ofSubset (X := TopCat.of (E × ℝ)) {0}ᶜ) ≅
      (H.Hₚ j).obj (TopPair.ofSubset (X := TopCat.of E) {0}ᶜ) := by
  have := H.isIso_tripleδ_of_isZero (rayTriple E) hij
    (isZero_totalPair_rayTriple E H i) (isZero_totalPair_rayTriple E H j)
  have := isIso_upperProjection E H j
  exact asIso ((H.tripleδ i j).app (rayTriple E)) ≪≫
    (asIso ((H.Hₚ j).map (upperInclusion E))).symm ≪≫
    asIso ((H.Hₚ j).map (upperProjection E))

variable {H} {K : HomologyPretheory.{u} C c}
  [K.HasPairSequence] [K.IsHomotopyInvariant] [K.HasExcisionIso]

@[reassoc]
theorem Hom.punctureShift_hom_naturality (f : H ⟶ K) (hij : c.Rel i j) :
    (H.punctureShift E hij).hom ≫ (f.homₚ j).app _ =
      (f.homₚ i).app _ ≫ (K.punctureShift E hij).hom := by
  simp only [punctureShift, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
  have h : inv ((H.Hₚ j).map (upperInclusion E)) ≫ (f.homₚ j).app (upperPair E) =
      (f.homₚ j).app _ ≫ inv ((K.Hₚ j).map (upperInclusion E)) := by
    rw [IsIso.inv_comp_eq, (f.homₚ j).naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [(f.homₚ j).naturality, reassoc_of% h, Hom.tripleδ_comm_assoc]
  rfl

end TopPair.HomologyPretheory

end
