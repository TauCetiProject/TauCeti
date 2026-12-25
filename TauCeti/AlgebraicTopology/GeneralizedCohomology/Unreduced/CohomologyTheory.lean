/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import TauCeti.AlgebraicTopology.CWPair

/-!
# Unreduced cohomology theories on CW pairs

An **unreduced cohomology theory** on CW pairs with values in a category `C` with zero morphisms
(`TauCeti.UnreducedCohomologyTheory`) consists of contravariant functors `Eⁿ` on
`TauCeti.CWPair`, one for every integer `n`, and natural connecting maps
`δ : Eⁿ(A, ∅) ⟶ Eⁿ⁺¹(X, A)`, subject to homotopy invariance, exactness of the sequence of a pair,
excision `Eⁿ(X, B) ≅ Eⁿ(A, A ∩ B)` for a CW complex `X = A ∪ B` that is the union of two
subcomplexes, and additivity for arbitrary disjoint unions of pairs. No dimension axiom is imposed.

The shape is that of Mathlib's `TopPair.HomologyPretheory` with its Eilenberg–Steenrod axioms, with
three differences. The absolute groups are the values on the pairs `(X, ∅)`, not separate functors
with a comparison isomorphism. Excision is stated for two subcomplexes, since the complement of an
open set in a CW complex need not be a CW complex. Additivity is stated for pairs.

If the inclusion `A → X` of a CW pair has a retraction, then `Eⁿ(X)` splits as `Eⁿ(A) ⊞ Eⁿ(X, A)`
(`TauCeti.UnreducedCohomologyTheory.isoBiprodOfRetraction`), naturally in maps of pairs that commute
with the retractions. In particular, for a pointed CW complex `X` the group `Eⁿ(X)` splits as
`Eⁿ(*) ⊞ Eⁿ(X, *)` (`TauCeti.UnreducedCohomologyTheory.augmentationIso`). This is the analogue on
CW pairs of `TopPair.HomologyPretheory.cohomologyAugmentationIso`, which concerns theories on all
pairs.
Reduced theories, and the comparison of `Eⁿ(X, *)` with them, are not part of this file.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 18, §1 (the axioms on CW pairs).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite Set Topology Topology.RelCWComplex

namespace TauCeti

/-- An **unreduced cohomology theory** on CW pairs with values in `C`: contravariant functors `Eⁿ`
on CW pairs, for every integer `n`, with natural connecting maps `Eⁿ(A) ⟶ Eⁿ⁺¹(X, A)`, homotopy
invariant, exact on pairs, with excision for two subcomplexes covering a CW complex, and taking
disjoint unions to products. Here `Eⁿ(A)` is `Eⁿ(A, ∅)`. -/
structure UnreducedCohomologyTheory (C : Type*) [Category* C] [HasZeroMorphisms C] where
  /-- The functor `(X, A) ↦ Eⁿ(X, A)` in degree `n`. -/
  E (n : ℤ) : CWPair.{u}ᵒᵖ ⥤ C
  /-- The natural connecting map `Eⁿ(A, ∅) ⟶ Eⁿ⁺¹(X, A)`. -/
  δ (n : ℤ) : CWPair.subspace.op ⋙ E n ⟶ E (n + 1)
  /-- **Homotopy invariance.** Homotopic maps of pairs induce the same map. -/
  map_eq_of_homotopic (n : ℤ) {X Y : CWPair.{u}} {f g : X ⟶ Y}
    (h : TopPair.Homotopic f.hom g.hom) : (E n).map f.op = (E n).map g.op
  /-- **Exactness** of `Eⁿ(X, A) → Eⁿ(X) → Eⁿ(A)`. -/
  exact_ambient (n : ℤ) (X : CWPair.{u}) :
    (ComposableArrows.mk₂ ((E n).map (CWPair.ambientπ.app X).op)
      ((E n).map (CWPair.subspaceι.app X).op)).Exact
  /-- **Exactness** of `Eⁿ(X) → Eⁿ(A) → Eⁿ⁺¹(X, A)`. -/
  exact_subspace (n : ℤ) (X : CWPair.{u}) :
    (ComposableArrows.mk₂ ((E n).map (CWPair.subspaceι.app X).op) ((δ n).app (op X))).Exact
  /-- **Exactness** of `Eⁿ(A) → Eⁿ⁺¹(X, A) → Eⁿ⁺¹(X)`. -/
  exact_pair (n : ℤ) (X : CWPair.{u}) :
    (ComposableArrows.mk₂ ((δ n).app (op X)) ((E (n + 1)).map (CWPair.ambientπ.app X).op)).Exact
  /-- **Excision.** If a Hausdorff CW complex `X` is the union of subcomplexes `A` and `B`, then
  the inclusion induces an isomorphism `Eⁿ(X, B) ≅ Eⁿ(A, A ∩ B)`. -/
  isIso_map_excision (n : ℤ) (X : TopCat.{u}) [T2Space X] [CWComplex (univ : Set X)]
    (A B : CWComplex.Subcomplex (univ : Set X)) (h : (A : Set X) ∪ B = univ) :
    IsIso ((E n).map (CWPair.excision A B).op)
  /-- **Additivity.** For `ι : Type u` in the CW carrier universe, the restrictions to the summands
  exhibit `Eⁿ(⨿ᵢ (Xᵢ, Aᵢ))` as the product of the `Eⁿ(Xᵢ, Aᵢ)`. -/
  sigmaIsLimit (n : ℤ) {ι : Type u} (X : ι → CWPair.{u}) :
    IsLimit (Fan.mk ((E n).obj (op (CWPair.sigma X))) fun i ↦ (E n).map (CWPair.sigmaι X i).op)

namespace UnreducedCohomologyTheory

variable {C : Type*} [Category* C]

section Category

variable [HasZeroMorphisms C]

/-- A **morphism of unreduced cohomology theories**: natural transformations `Eⁿ ⟶ Fⁿ` in every
degree commuting with the connecting maps. -/
@[ext]
structure Hom (E F : UnreducedCohomologyTheory.{u} C) where
  /-- The natural transformation in degree `n`. -/
  hom (n : ℤ) : E.E n ⟶ F.E n
  /-- The natural transformations commute with the connecting maps. -/
  comm (n : ℤ) : E.δ n ≫ hom (n + 1) =
    CWPair.subspace.op.whiskerLeft (hom n) ≫ F.δ n := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

@[simps]
instance : Category (UnreducedCohomologyTheory.{u} C) where
  Hom := Hom
  id _ := { hom _ := 𝟙 _ }
  comp f g := { hom n := f.hom n ≫ g.hom n }

variable {E F : UnreducedCohomologyTheory.{u} C}

@[ext]
lemma hom_ext {f g : E ⟶ F} (h : ∀ n, f.hom n = g.hom n) : f = g :=
  Hom.ext (funext h)

/-- A morphism of unreduced cohomology theories commutes with the connecting map of a CW pair. -/
@[reassoc (attr := simp)]
lemma Hom.comm_app (f : E ⟶ F) (n : ℤ) (X : CWPair.{u}ᵒᵖ) :
    (E.δ n).app X ≫ (f.hom (n + 1)).app X =
      (f.hom n).app (op (CWPair.subspace.obj X.unop)) ≫ (F.δ n).app X :=
  congr($(f.comm n).app X)

end Category

end UnreducedCohomologyTheory

/-! ### The splitting given by a retraction -/

namespace UnreducedCohomologyTheory

variable {C : Type*} [Category* C] [Preadditive C]
  (E : UnreducedCohomologyTheory.{u} C) (n : ℤ)

section Retraction

variable {X : CWPair.{u}} (r : CWPair.ambient.obj X ⟶ CWPair.subspace.obj X)
  (hr : CWPair.subspaceι.app X ≫ r = 𝟙 _)

include hr in
private lemma map_retraction_comp_map_subspaceι :
    (E.E n).map r.op ≫ (E.E n).map (CWPair.subspaceι.app X).op = 𝟙 _ := by
  rw [← Functor.map_comp, ← op_comp, hr, op_id, CategoryTheory.Functor.map_id]

include hr in
/-- If the inclusion `A → X` has a retraction, then `Eⁿ(X, A) ⟶ Eⁿ(X)` is a monomorphism. -/
lemma mono_map_ambientπ_of_retraction : Mono ((E.E n).map (CWPair.ambientπ.app X).op) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have : IsSplitEpi ((E.E m).map (CWPair.subspaceι.app X).op) :=
    .mk' ⟨_, E.map_retraction_comp_map_subspaceι m r hr⟩
  exact ((E.exact_pair m X).exact 0).mono_g ((cancel_epi
    ((E.E m).map (CWPair.subspaceι.app X).op)).1
      (((E.exact_subspace m X).toIsComplex.zero 0).trans comp_zero.symm))

variable [Balanced C]

/-- A retraction `r : X ⟶ A` of the inclusion of a CW pair `(X, A)` splits the short exact sequence
`Eⁿ(X, A) → Eⁿ(X) → Eⁿ(A)`. -/
def pairSplittingOfRetraction :
    (ShortComplex.mk ((E.E n).map (CWPair.ambientπ.app X).op)
      ((E.E n).map (CWPair.subspaceι.app X).op)
      ((E.exact_ambient n X).toIsComplex.zero 0)).Splitting :=
  .ofExactOfSection _ ((E.exact_ambient n X).exact 0) ((E.E n).map r.op)
    (E.map_retraction_comp_map_subspaceι n r hr) (E.mono_map_ambientπ_of_retraction n r hr)

/-- The section `Eⁿ(A) ⟶ Eⁿ(X)` of the splitting given by `r` is induced by `r`. -/
@[simp]
lemma pairSplittingOfRetraction_s :
    (E.pairSplittingOfRetraction n r hr).s = (E.E n).map r.op := (rfl)

variable [HasBinaryBiproducts C]

/-- The decomposition `Eⁿ(X) ≅ Eⁿ(A) ⊞ Eⁿ(X, A)` of the cohomology of a CW pair `(X, A)` with a
retraction `r : X ⟶ A` of the inclusion. The first summand is included by `r` and the second by
`(X, ∅) ⟶ (X, A)`. -/
def isoBiprodOfRetraction :
    (E.E n).obj (op (CWPair.ambient.obj X)) ≅
      (E.E n).obj (op (CWPair.subspace.obj X)) ⊞ (E.E n).obj (op X) :=
  (E.pairSplittingOfRetraction n r hr).isoBinaryBiproduct ≪≫ biprod.braiding _ _

@[reassoc (attr := simp)]
lemma inl_isoBiprodOfRetraction_inv :
    biprod.inl ≫ (E.isoBiprodOfRetraction n r hr).inv = (E.E n).map r.op := by
  simp [isoBiprodOfRetraction, ShortComplex.Splitting.isoBinaryBiproduct]

@[reassoc (attr := simp)]
lemma inr_isoBiprodOfRetraction_inv :
    biprod.inr ≫ (E.isoBiprodOfRetraction n r hr).inv =
      (E.E n).map (CWPair.ambientπ.app X).op := by
  simp [isoBiprodOfRetraction, ShortComplex.Splitting.isoBinaryBiproduct]

/-- The first component of the splitting is restriction to the subspace. -/
@[reassoc (attr := simp)]
lemma isoBiprodOfRetraction_hom_fst :
    (E.isoBiprodOfRetraction n r hr).hom ≫ biprod.fst =
      (E.E n).map (CWPair.subspaceι.app X).op := by
  simp [isoBiprodOfRetraction, ShortComplex.Splitting.isoBinaryBiproduct]

/-- The splitting is natural in maps of pairs that commute with the retractions. -/
@[reassoc]
theorem isoBiprodOfRetraction_hom_naturality {Y : CWPair.{u}}
    (r' : CWPair.ambient.obj Y ⟶ CWPair.subspace.obj Y)
    (hr' : CWPair.subspaceι.app Y ≫ r' = 𝟙 _) (f : X ⟶ Y)
    (hf : CWPair.ambient.map f ≫ r' = r ≫ CWPair.subspace.map f) :
    (E.E n).map (CWPair.ambient.map f).op ≫ (E.isoBiprodOfRetraction n r hr).hom =
      (E.isoBiprodOfRetraction n r' hr').hom ≫
        biprod.map ((E.E n).map (CWPair.subspace.map f).op) ((E.E n).map f.op) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  refine biprod.hom_ext' _ _ ?_ ?_
  · simp only [inl_isoBiprodOfRetraction_inv_assoc, biprod.inl_map_assoc,
      inl_isoBiprodOfRetraction_inv, ← Functor.map_comp, ← op_comp, hf]
  · simp only [inr_isoBiprodOfRetraction_inv_assoc, biprod.inr_map_assoc,
      inr_isoBiprodOfRetraction_inv, ← Functor.map_comp, ← op_comp,
      CWPair.ambientπ.naturality, Functor.id_map]

end Retraction

/-! ### The split augmentation -/

section Augmentation

variable [Balanced C] [HasBinaryBiproducts C]

private lemma subspaceι_app_pointed_comp_ambientToPoint
    (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    CWPair.subspaceι.app (CWPair.pointed.obj X) ≫ CWPair.ambientToPoint (CWPair.pointed.obj X) =
      𝟙 CWPair.point := by
  rw [CWPair.subspaceι_app_pointed]
  exact CWPair.basepointι_comp_ambientToPoint X

/-- **The split augmentation** `Eⁿ(X) ≅ Eⁿ(*) ⊞ Eⁿ(X, *)` of a pointed CW complex `X`: the
splitting of the pair `(X, *)` given by the retraction `X ⟶ *`. The first summand is included by
`X ⟶ *` and the second by `(X, ∅) ⟶ (X, *)`. The subspace of `(X, *)` is `CWPair.point` by
definition. -/
def augmentationIso (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (E.E n).obj (op (CWPair.ambient.obj (CWPair.pointed.obj X))) ≅
      (E.E n).obj (op CWPair.point) ⊞ (E.E n).obj (op (CWPair.pointed.obj X)) :=
  E.isoBiprodOfRetraction n (X := CWPair.pointed.obj X) (CWPair.ambientToPoint _)
    (subspaceι_app_pointed_comp_ambientToPoint X)

@[reassoc (attr := simp)]
lemma inl_augmentationIso_inv (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    biprod.inl ≫ (E.augmentationIso n X).inv =
      (E.E n).map (CWPair.ambientToPoint (CWPair.pointed.obj X)).op :=
  E.inl_isoBiprodOfRetraction_inv n (X := CWPair.pointed.obj X) _ _

@[reassoc (attr := simp)]
lemma inr_augmentationIso_inv (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    biprod.inr ≫ (E.augmentationIso n X).inv =
      (E.E n).map (CWPair.ambientπ.app (CWPair.pointed.obj X)).op :=
  E.inr_isoBiprodOfRetraction_inv n (X := CWPair.pointed.obj X) _ _

/-- The first component of the splitting is restriction to the basepoint. -/
@[reassoc (attr := simp)]
lemma augmentationIso_hom_fst (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (E.augmentationIso n X).hom ≫ biprod.fst = (E.E n).map (CWPair.basepointι X).op := by
  rw [← CWPair.subspaceι_app_pointed]
  exact E.isoBiprodOfRetraction_hom_fst n (X := CWPair.pointed.obj X) _ _

/-- The splitting is natural in based maps. -/
@[reassoc]
theorem augmentationIso_hom_naturality
    {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory} (f : X ⟶ Y) :
    (E.E n).map (CWPair.ambient.map (CWPair.pointed.map f)).op ≫ (E.augmentationIso n X).hom =
      (E.augmentationIso n Y).hom ≫ biprod.map (𝟙 _) ((E.E n).map (CWPair.pointed.map f).op) := by
  -- The subspace of `(X, *)` is `point` by definition, and `f` induces the identity on it. The
  -- equations are composed as terms, since `rw` does not see through this identification.
  have hs := CWPair.subspace_map_pointed_map f
  have hr := (CWPair.ambient_map_comp_ambientToPoint (CWPair.pointed.map f)).trans
    ((congrArg (CWPair.ambientToPoint _ ≫ ·) hs).trans (Category.comp_id _)).symm
  have hE : (E.E n).map (CWPair.subspace.map (CWPair.pointed.map f)).op = 𝟙 _ :=
    (congrArg (fun g ↦ (E.E n).map (Quiver.Hom.op g)) hs).trans ((E.E n).map_id _)
  exact (E.isoBiprodOfRetraction_hom_naturality n _ _ _ _ _ hr).trans
    (congrArg (fun g ↦ (E.augmentationIso n Y).hom ≫ biprod.map g _) hE)

end Augmentation

end UnreducedCohomologyTheory

end TauCeti
