/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cech.Subcomplex
public import TauCeti.AlgebraicTopology.Singular.Cech.UnorderedColumns
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Coproducts
import TauCeti.CategoryTheory.Subfunctor.Coproduct

/-!
# Restricted unordered Čech columns

A restriction of the Čech nerve over a subcomplex of the small singular simplices
restricts each tuple intersection. Exactness of the coproduct indexed by the tuples
in a fixed degree passes comparison on each tuple intersection to the column.

Exactness of coproducts indexed by the cover gives exactness of the tuple coproducts in
every Čech degree (`CategoryTheory.Limits.hasExactColimitsOfShape_discrete_pi`). So if the
comparisons on all tuple intersections are quasi-isomorphisms, then the inclusion from the
chains of the chosen small subcomplex into the singular chains of the space is a
quasi-isomorphism with coefficients `R`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TopologicalSpace Opposite
open scoped Simplicial
universe u v

namespace TauCeti.TopCat

variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
variable (S : (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).toSSet.Subcomplex)

/-- The part of a tuple summand whose augmented small simplices lie in the chosen subcomplex. -/
def openCoverCechTupleSubcomplex {p : ℕ} (a : Fin (p + 1) → ι) :
    (TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a))).Subcomplex :=
  S.preimage (openCoverCechTupleAugmentation U a)

/-- The restriction of a tuple summand is the preimage of the chosen subcomplex under the tuple
augmentation. -/
theorem openCoverCechTupleSubcomplex_def {p : ℕ} (a : Fin (p + 1) → ι) :
    openCoverCechTupleSubcomplex U S a = S.preimage (openCoverCechTupleAugmentation U a) := by
  rw [openCoverCechTupleSubcomplex]

/-- The restriction of a tuple summand is the preimage, along the inclusion of the tuple
intersection into its Čech term, of the restricted Čech term. -/
theorem openCoverCechTupleSubcomplex_eq_preimage_preimage {p : ℕ} (a : Fin (p + 1) → ι) :
    openCoverCechTupleSubcomplex U S a =
      (S.preimage ((openCoverSmallAugmentedSingularNerve U).hom.app (op ⦋p⦌))).preimage
        (TopCat.toSSet.map (openCoverCechTupleInclusion U a)) := by
  rw [openCoverCechTupleSubcomplex_def]
  exact (congrArg S.preimage (openCoverCechTupleAugmentation_def U a)).trans (S.preimage_comp _ _)

/-- The restriction of a tuple summand is the preimage, along the inclusion of the tuple
intersection into the space, of the image of the chosen small subcomplex. -/
theorem openCoverCechTupleSubcomplex_eq_preimage {p : ℕ} (a : Fin (p + 1) → ι) :
    openCoverCechTupleSubcomplex U S a =
      (S.image (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι).preimage
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.subtypeVal (openCoverTupleIntersection U a)))) := by
  rw [← openCoverCechTupleAugmentation_ι U a, SSet.Subcomplex.preimage_comp,
    SSet.Subcomplex.preimage_image, openCoverCechTupleSubcomplex_def]

/-- A tuple simplex belongs to the restriction iff its ambient image lies in the image of the
chosen small subcomplex. -/
@[simp]
theorem mem_openCoverCechTupleSubcomplex_iff {p : ℕ} (a : Fin (p + 1) → ι)
    (q : SimplexCategoryᵒᵖ)
    (x : (TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a))).obj q) :
    x ∈ (openCoverCechTupleSubcomplex U S a).obj q ↔
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
        (openCoverTupleIntersection U a)))).app q x ∈
        (S.image (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι).obj q := by
  rw [openCoverCechTupleSubcomplex_eq_preimage, SSet.Subcomplex.preimage_obj, Set.mem_preimage]

/-- The inclusion from a restricted tuple summand into the restricted Čech term, which is the
preimage of the chosen subcomplex under the augmentation (`restrictSubcomplex_left_obj`). -/
def openCoverCechTupleSubcomplexInclusion {p : ℕ} (a : Fin (p + 1) → ι) :
    (openCoverCechTupleSubcomplex U S a).toSSet ⟶
      (S.preimage ((openCoverSmallAugmentedSingularNerve U).hom.app (op ⦋p⦌))).toSSet :=
  SSet.Subcomplex.homOfLE (openCoverCechTupleSubcomplex_eq_preimage_preimage U S a).le ≫
    (S.preimage ((openCoverSmallAugmentedSingularNerve U).hom.app (op ⦋p⦌))).fromPreimage
      (TopCat.toSSet.map (openCoverCechTupleInclusion U a))

/-- The restricted tuple inclusion followed by the inclusion of the restricted Čech term is the
inclusion of the restricted tuple summand followed by the ambient tuple inclusion. -/
@[reassoc (attr := simp)]
theorem openCoverCechTupleSubcomplexInclusion_ι {p : ℕ} (a : Fin (p + 1) → ι) :
    openCoverCechTupleSubcomplexInclusion U S a ≫
        (S.preimage ((openCoverSmallAugmentedSingularNerve U).hom.app (op ⦋p⦌))).ι =
      (openCoverCechTupleSubcomplex U S a).ι ≫
        TopCat.toSSet.map (openCoverCechTupleInclusion U a) := by
  rw [openCoverCechTupleSubcomplexInclusion, Category.assoc]
  exact (_ ≫= SSet.Subcomplex.fromPreimage_ι _ _).trans (SSet.Subcomplex.homOfLE_ι_assoc _ _)

/-- The restricted tuple inclusion sends a restricted tuple simplex to its image under the ambient
tuple inclusion. -/
@[simp]
theorem openCoverCechTupleSubcomplexInclusion_app_coe {p : ℕ} (a : Fin (p + 1) → ι)
    (q : SimplexCategoryᵒᵖ) (x : (openCoverCechTupleSubcomplex U S a).obj q) :
    dsimp% ((openCoverCechTupleSubcomplexInclusion U S a).app q x).val =
      (TopCat.toSSet.map (openCoverCechTupleInclusion U a)).app q x.val :=
  congr_arg (fun k ↦ k.app q x) (openCoverCechTupleSubcomplexInclusion_ι U S a)

/-- The restricted Čech term, which is the preimage of the chosen subcomplex under the
augmentation (`restrictSubcomplex_left_obj`), is the coproduct of the restricted tuple
summands. -/
def isColimitOpenCoverCechSubcomplexCofan (p : ℕ) :
    IsColimit (Cofan.mk
      (S.preimage ((openCoverSmallAugmentedSingularNerve U).hom.app (op ⦋p⦌))).toSSet
      (fun a : Fin (p + 1) → ι ↦ openCoverCechTupleSubcomplexInclusion U S a)) :=
  Subfunctor.isColimitCofanOfPreimageLE _ _ (isColimitOpenCoverTupleSSetCofan U) _
    -- Both preimages consist of the simplices whose image lies in the restricted Čech term.
    (fun a ↦ (SSet.Subcomplex.preimage_eq_subfunctor_preimage _ _).symm.trans_le
      (openCoverCechTupleSubcomplex_eq_preimage_preimage U S a).ge)
    _ (fun a ↦ openCoverCechTupleSubcomplexInclusion_ι U S a)

variable {C : Type v} [Category C] [Abelian C] [HasCoproducts.{u} C]
  (R : C)

/-- If the inclusions are quasi-isomorphisms on all tuple intersections, the restricted
Čech column includes by a quasi-isomorphism whenever its tuple coproduct is exact. -/
theorem quasiIso_openCoverSubcomplexSingularBicomplexInclusion_f (p : ℕ)
    [HasExactColimitsOfShape (Discrete (Fin (p + 1) → ι)) C]
    (h : ∀ a : Fin (p + 1) → ι, QuasiIso
      (SSet.chainComplexMap (openCoverCechTupleSubcomplex U S a).ι R)) :
    QuasiIso ((openCoverSubcomplexSingularBicomplexInclusion U S R).f p) := by
  let α : Discrete.functor (fun a : Fin (p + 1) → ι ↦ (openCoverCechTupleSubcomplex U S a).toSSet) ⟶
      Discrete.functor (fun a ↦ TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a))) :=
    Discrete.natTrans (fun a ↦ (openCoverCechTupleSubcomplex U S a.as).ι)
  let F := (SSet.chainComplexFunctor C).obj R
  have hc := MorphismProperty.IsStableUnderColimitsOfShape.condition
    (W := (HomologicalComplex.quasiIso C (ComplexShape.down ℕ)).inverseImage F)
    _ _ _ _ (isColimitOpenCoverCechSubcomplexCofan U S p) (isColimitOpenCoverTupleSSetCofan U)
    α (fun a ↦ (MorphismProperty.inverseImage_iff _ F _).mpr
      ((HomologicalComplex.mem_quasiIso_iff _).mpr (h a.as)))
    _ (fun a ↦ openCoverCechTupleSubcomplexInclusion_ι U S a.as)
  rw [openCoverSubcomplexSingularBicomplexInclusion_f]
  exact (HomologicalComplex.mem_quasiIso_iff _).mp ((MorphismProperty.inverseImage_iff _ F _).mp hc)

/-- If the restriction compares by quasi-isomorphisms on every tuple intersection of
an open cover and coproducts indexed by the cover are exact, then the inclusion from the
chains of the chosen small subcomplex into the singular chains of the space is a
quasi-isomorphism with coefficients `R`. -/
theorem quasiIso_openCoverSubcomplexSingularChainMap_of_tuples
    [HasExactColimitsOfShape (Discrete ι) C]
    (hU : ⋃ i, (U i : Set X) = Set.univ)
    (h : ∀ (p : ℕ) (a : Fin (p + 1) → ι), QuasiIso
      (SSet.chainComplexMap (openCoverCechTupleSubcomplex U S a).ι R)) :
    QuasiIso (SSet.chainComplexMap
      (S.ι ≫ (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι) R) := by
  have := hasCoproducts_shrink.{0, u} (C := C)
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  apply quasiIso_openCoverSubcomplexSingularChainMap_of_columns U S R hU
  intro p
  have := hasExactColimitsOfShape_discrete_pi C (ι := ι) (Fin (p + 1))
  exact quasiIso_openCoverSubcomplexSingularBicomplexInclusion_f U S R p (h p)

end TauCeti.TopCat
