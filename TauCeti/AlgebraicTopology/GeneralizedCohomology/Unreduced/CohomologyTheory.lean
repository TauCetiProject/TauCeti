/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.CategoryTheory.Abelian.Basic
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.CWPair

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

For a pointed CW complex `X` the group `Eⁿ(X)` splits as `Eⁿ(*) ⊞ Eⁿ(X, *)`
(`TauCeti.UnreducedCohomologyTheory.augmentationIso`). This is the analogue on CW pairs of
`TopPair.HomologyPretheory.cohomologyAugmentationIso`, which concerns theories on all pairs.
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

/-! ### The split augmentation -/

namespace UnreducedCohomologyTheory

variable {C : Type*} [Category* C]

section Splitting

variable [Preadditive C] [Balanced C] [HasBinaryBiproducts C] (E : UnreducedCohomologyTheory.{u} C)
  (n : ℤ)

/-- The split short exact sequence `Eⁿ(X, *) → Eⁿ(X) → Eⁿ(*)` of a pointed CW complex `X`, with
section induced by `X → *`. -/
private def augmentationSplitting (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (ShortComplex.mk ((E.E n).map (CWPair.ambientπ.app (CWPair.pointed.obj X)).op)
      ((E.E n).map (CWPair.basepointι X).op)
      ((E.exact_ambient n _).toIsComplex.zero 0)).Splitting := by
  have hs (m : ℤ) : (E.E m).map (CWPair.ambientToPoint (CWPair.pointed.obj X)).op ≫
      (E.E m).map (CWPair.basepointι X).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, CWPair.basepointι_comp_ambientToPoint, op_id,
      CategoryTheory.Functor.map_id]
  have : Mono ((E.E n).map (CWPair.ambientπ.app (CWPair.pointed.obj X)).op) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    have : IsSplitEpi ((E.E m).map (CWPair.subspaceι.app (CWPair.pointed.obj X)).op) :=
      .mk' ⟨_, hs m⟩
    exact ((E.exact_pair m _).exact 0).mono_g ((cancel_epi
      ((E.E m).map (CWPair.subspaceι.app (CWPair.pointed.obj X)).op)).1
        (((E.exact_subspace m _).toIsComplex.zero 0).trans comp_zero.symm))
  exact .ofExactOfSection _ ((E.exact_ambient n _).exact 0) _ (hs n) this

/-- **The split augmentation** `Eⁿ(X) ≅ Eⁿ(*) ⊞ Eⁿ(X, *)` of a pointed CW complex `X`. The first
summand is included by `X ⟶ *` and the second by `(X, ∅) ⟶ (X, *)`. -/
def augmentationIso (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (E.E n).obj (op (CWPair.ambient.obj (CWPair.pointed.obj X))) ≅
      (E.E n).obj (op CWPair.point) ⊞ (E.E n).obj (op (CWPair.pointed.obj X)) :=
  (E.augmentationSplitting n X).isoBinaryBiproduct ≪≫ biprod.braiding _ _

@[reassoc (attr := simp)]
lemma inl_augmentationIso_inv (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    biprod.inl ≫ (E.augmentationIso n X).inv =
      (E.E n).map (CWPair.ambientToPoint (CWPair.pointed.obj X)).op := by
  simp [augmentationIso, ShortComplex.Splitting.isoBinaryBiproduct, augmentationSplitting,
    ShortComplex.Splitting.ofExactOfSection]

@[reassoc (attr := simp)]
lemma inr_augmentationIso_inv (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    biprod.inr ≫ (E.augmentationIso n X).inv =
      (E.E n).map (CWPair.ambientπ.app (CWPair.pointed.obj X)).op := by
  simp [augmentationIso, ShortComplex.Splitting.isoBinaryBiproduct, augmentationSplitting]

/-- The first component of the splitting is restriction to the basepoint. -/
@[reassoc (attr := simp)]
lemma augmentationIso_hom_fst (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (E.augmentationIso n X).hom ≫ biprod.fst = (E.E n).map (CWPair.basepointι X).op := by
  simp [augmentationIso, ShortComplex.Splitting.isoBinaryBiproduct, augmentationSplitting]

/-- The splitting is natural in based maps. -/
@[reassoc]
theorem augmentationIso_hom_naturality
    {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory} (f : X ⟶ Y) :
    (E.E n).map (CWPair.ambient.map (CWPair.pointed.map f)).op ≫ (E.augmentationIso n X).hom =
      (E.augmentationIso n Y).hom ≫ biprod.map (𝟙 _) ((E.E n).map (CWPair.pointed.map f).op) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  refine biprod.hom_ext' _ _ ?_ ?_
  · simp only [inl_augmentationIso_inv_assoc, biprod.inl_map_assoc,
      inl_augmentationIso_inv, Category.id_comp, ← Functor.map_comp, ← op_comp]
    rfl
  · simp only [inr_augmentationIso_inv_assoc, biprod.inr_map_assoc,
      inr_augmentationIso_inv, ← Functor.map_comp, ← op_comp,
      CWPair.ambientπ.naturality, Functor.id_map]

end Splitting

end UnreducedCohomologyTheory

end TauCeti
