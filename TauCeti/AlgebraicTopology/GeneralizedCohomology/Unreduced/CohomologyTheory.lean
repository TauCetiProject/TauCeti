/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CW.Pair

/-!
# Unreduced cohomology theories on CW pairs

An **unreduced cohomology theory** on CW pairs with values in a category `C` with zero morphisms
(`TauCeti.UnreducedCohomologyTheory`) consists of contravariant functors `Eⁿ` on
`TauCeti.CWPair`, one for every integer `n`, and natural connecting maps
`δ : Eⁿ(A, ∅) ⟶ Eⁿ⁺¹(X, A)`, subject to homotopy invariance, exactness of the sequence of a pair,
excision `Eⁿ(X, B) ≅ Eⁿ(A, A ∩ B)` for a CW complex `X = A ∪ B` that is the union of two
subcomplexes, and additivity for arbitrary disjoint unions of pairs. No dimension axiom is imposed.

The shape is that of Mathlib's `TopPair.HomologyPretheory` with its Eilenberg–Steenrod axioms, with
three differences. The absolute cohomology objects are the values on the pairs `(X, ∅)`, not
separate functors with a comparison isomorphism. Excision is stated for two subcomplexes, since the
complement of an open set in a CW complex need not be a CW complex. Additivity is stated for pairs.

Let `C` be preadditive and balanced. If the restriction `Eⁿ(X) ⟶ Eⁿ(A)` has a section,
`Eⁿ(X, A) ⟶ Eⁿ(X)` is a monomorphism, and the biproduct `Eⁿ(A) ⊞ Eⁿ(X, A)` exists in `C`, then
`Eⁿ(X)` is isomorphic to it (`TauCeti.UnreducedCohomologyTheory.isoBiprodOfSection`), naturally in
maps of pairs that commute with the sections. This applies when the inclusion `A → X` has a
retraction (`TauCeti.UnreducedCohomologyTheory.isoBiprodOfRetraction`). In particular, for a pointed
CW complex `X` the cohomology object `Eⁿ(X)` splits as `Eⁿ(*) ⊞ Eⁿ(X, *)` when that biproduct exists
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

/-- The short complex `Eⁿ(X, A) → Eⁿ(X) → Eⁿ(A)` of a CW pair `(X, A)`. -/
abbrev pairShortComplex (E : UnreducedCohomologyTheory.{u} C) (n : ℤ) (X : CWPair.{u}) :
    ShortComplex C :=
  .mk ((E.E n).map (CWPair.ambientπ.app X).op) ((E.E n).map (CWPair.subspaceι.app X).op)
    ((E.exact_ambient n X).toIsComplex.zero 0)

end Category

end UnreducedCohomologyTheory

/-! ### Splittings of the cohomology of a pair -/

namespace UnreducedCohomologyTheory

variable {C : Type*} [Category* C] [Preadditive C]
  (E : UnreducedCohomologyTheory.{u} C) (n : ℤ)

/-- If the restriction `Eⁿ(X) ⟶ Eⁿ(A)` is an epimorphism, then `Eⁿ⁺¹(X, A) ⟶ Eⁿ⁺¹(X)` is a
monomorphism. -/
lemma mono_map_ambientπ_of_epi (X : CWPair.{u}) [Epi ((E.E n).map (CWPair.subspaceι.app X).op)] :
    Mono ((E.E (n + 1)).map (CWPair.ambientπ.app X).op) :=
  ((E.exact_pair n X).exact 0).mono_g <|
    zero_of_epi_comp ((E.E n).map (CWPair.subspaceι.app X).op)
      ((E.exact_subspace n X).toIsComplex.zero 0)

section Section

variable [Balanced C] {X : CWPair.{u}}
  (s : (E.E n).obj (op (CWPair.subspace.obj X)) ⟶ (E.E n).obj (op (CWPair.ambient.obj X)))
  (hs : s ≫ (E.E n).map (CWPair.subspaceι.app X).op = 𝟙 _)
  [Mono ((E.E n).map (CWPair.ambientπ.app X).op)]

/-- A section `s` of the restriction `Eⁿ(X) ⟶ Eⁿ(A)` splits the sequence
`Eⁿ(X, A) → Eⁿ(X) → Eⁿ(A)` of a CW pair `(X, A)` if its first map is a monomorphism. By
`mono_map_ambientπ_of_epi`, this is so if the restriction in degree `n - 1` is an epimorphism. -/
def pairSplittingOfSection : (E.pairShortComplex n X).Splitting :=
  .ofExactOfSection _ ((E.exact_ambient n X).exact 0) s hs ‹_›

@[simp]
lemma pairSplittingOfSection_s : (E.pairSplittingOfSection n s hs).s = s := (rfl)

variable [HasBinaryBiproduct ((E.E n).obj (op (CWPair.subspace.obj X))) ((E.E n).obj (op X))]

/-- The decomposition `Eⁿ(X) ≅ Eⁿ(A) ⊞ Eⁿ(X, A)` of the cohomology of a CW pair `(X, A)` given by a
section `s` of the restriction `Eⁿ(X) ⟶ Eⁿ(A)`. The first summand is included by `s` and the second
by `(X, ∅) ⟶ (X, A)`. -/
def isoBiprodOfSection :
    (E.E n).obj (op (CWPair.ambient.obj X)) ≅
      (E.E n).obj (op (CWPair.subspace.obj X)) ⊞ (E.E n).obj (op X) :=
  have : HasBinaryBiproduct (E.pairShortComplex n X).op.X₁ (E.pairShortComplex n X).op.X₃ :=
    inferInstanceAs (HasBinaryBiproduct (op ((E.E n).obj (op (CWPair.subspace.obj X))))
      (op ((E.E n).obj (op X))))
  (E.pairSplittingOfSection n s hs).op.isoBinaryBiproduct.unop.symm ≪≫
    (biprod.opIso ((E.E n).obj (op (CWPair.subspace.obj X))) ((E.E n).obj (op X))).unop

@[reassoc (attr := simp)]
lemma inl_isoBiprodOfSection_inv :
    biprod.inl ≫ (E.isoBiprodOfSection n s hs).inv = s :=
  Quiver.Hom.op_inj (by simp [isoBiprodOfSection])

@[reassoc (attr := simp)]
lemma inr_isoBiprodOfSection_inv :
    biprod.inr ≫ (E.isoBiprodOfSection n s hs).inv = (E.E n).map (CWPair.ambientπ.app X).op :=
  Quiver.Hom.op_inj (by simp [isoBiprodOfSection])

/-- The first component of the splitting is restriction to the subspace. -/
@[reassoc (attr := simp)]
lemma isoBiprodOfSection_hom_fst :
    (E.isoBiprodOfSection n s hs).hom ≫ biprod.fst = (E.E n).map (CWPair.subspaceι.app X).op :=
  Quiver.Hom.op_inj (by simp [isoBiprodOfSection])

/-- The splitting is natural in maps of pairs that commute with the sections. -/
@[reassoc]
theorem isoBiprodOfSection_hom_naturality {Y : CWPair.{u}}
    [Mono ((E.E n).map (CWPair.ambientπ.app Y).op)]
    [HasBinaryBiproduct ((E.E n).obj (op (CWPair.subspace.obj Y))) ((E.E n).obj (op Y))]
    (s' : (E.E n).obj (op (CWPair.subspace.obj Y)) ⟶ (E.E n).obj (op (CWPair.ambient.obj Y)))
    (hs' : s' ≫ (E.E n).map (CWPair.subspaceι.app Y).op = 𝟙 _) (f : X ⟶ Y)
    (hf : s' ≫ (E.E n).map (CWPair.ambient.map f).op =
      (E.E n).map (CWPair.subspace.map f).op ≫ s) :
    (E.E n).map (CWPair.ambient.map f).op ≫ (E.isoBiprodOfSection n s hs).hom =
      (E.isoBiprodOfSection n s' hs').hom ≫
        biprod.map ((E.E n).map (CWPair.subspace.map f).op) ((E.E n).map f.op) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  refine biprod.hom_ext' _ _ ?_ ?_
  · simp only [inl_isoBiprodOfSection_inv_assoc, biprod.inl_map_assoc,
      inl_isoBiprodOfSection_inv, hf]
  · simp only [inr_isoBiprodOfSection_inv_assoc, biprod.inr_map_assoc,
      inr_isoBiprodOfSection_inv, ← Functor.map_comp, ← op_comp,
      CWPair.ambientπ.naturality, Functor.id_map]

end Section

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
  exact E.mono_map_ambientπ_of_epi m X

variable [Balanced C]
  [HasBinaryBiproduct ((E.E n).obj (op (CWPair.subspace.obj X))) ((E.E n).obj (op X))]

/-- The decomposition `Eⁿ(X) ≅ Eⁿ(A) ⊞ Eⁿ(X, A)` of the cohomology of a CW pair `(X, A)` with a
retraction `r : X ⟶ A` of the inclusion. The first summand is included by `r` and the second by
`(X, ∅) ⟶ (X, A)`. -/
def isoBiprodOfRetraction :
    (E.E n).obj (op (CWPair.ambient.obj X)) ≅
      (E.E n).obj (op (CWPair.subspace.obj X)) ⊞ (E.E n).obj (op X) :=
  have := E.mono_map_ambientπ_of_retraction n r hr
  E.isoBiprodOfSection n ((E.E n).map r.op) (E.map_retraction_comp_map_subspaceι n r hr)

@[reassoc (attr := simp)]
lemma inl_isoBiprodOfRetraction_inv :
    biprod.inl ≫ (E.isoBiprodOfRetraction n r hr).inv = (E.E n).map r.op :=
  have := E.mono_map_ambientπ_of_retraction n r hr
  E.inl_isoBiprodOfSection_inv n _ _

@[reassoc (attr := simp)]
lemma inr_isoBiprodOfRetraction_inv :
    biprod.inr ≫ (E.isoBiprodOfRetraction n r hr).inv =
      (E.E n).map (CWPair.ambientπ.app X).op :=
  have := E.mono_map_ambientπ_of_retraction n r hr
  E.inr_isoBiprodOfSection_inv n _ _

/-- The first component of the splitting is restriction to the subspace. -/
@[reassoc (attr := simp)]
lemma isoBiprodOfRetraction_hom_fst :
    (E.isoBiprodOfRetraction n r hr).hom ≫ biprod.fst =
      (E.E n).map (CWPair.subspaceι.app X).op :=
  have := E.mono_map_ambientπ_of_retraction n r hr
  E.isoBiprodOfSection_hom_fst n _ _

/-- The splitting is natural in maps of pairs that commute with the retractions. -/
@[reassoc]
theorem isoBiprodOfRetraction_hom_naturality {Y : CWPair.{u}}
    [HasBinaryBiproduct ((E.E n).obj (op (CWPair.subspace.obj Y))) ((E.E n).obj (op Y))]
    (r' : CWPair.ambient.obj Y ⟶ CWPair.subspace.obj Y)
    (hr' : CWPair.subspaceι.app Y ≫ r' = 𝟙 _) (f : X ⟶ Y)
    (hf : CWPair.ambient.map f ≫ r' = r ≫ CWPair.subspace.map f) :
    (E.E n).map (CWPair.ambient.map f).op ≫ (E.isoBiprodOfRetraction n r hr).hom =
      (E.isoBiprodOfRetraction n r' hr').hom ≫
        biprod.map ((E.E n).map (CWPair.subspace.map f).op) ((E.E n).map f.op) :=
  have := E.mono_map_ambientπ_of_retraction n r hr
  have := E.mono_map_ambientπ_of_retraction n r' hr'
  E.isoBiprodOfSection_hom_naturality n _ _ _ _ f <| by
    simp only [← Functor.map_comp, ← op_comp, hf]

end Retraction

/-! ### The split augmentation -/

section Augmentation

variable [Balanced C]

/-- The biproduct in the splitting of the pair `(X, *)` exists, since its subspace is `point`. -/
private instance hasBinaryBiproduct_subspace_pointed
    (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory)
    [h : HasBinaryBiproduct ((E.E n).obj (op CWPair.point))
      ((E.E n).obj (op (CWPair.pointed.obj X)))] :
    HasBinaryBiproduct ((E.E n).obj (op (CWPair.subspace.obj (CWPair.pointed.obj X))))
      ((E.E n).obj (op (CWPair.pointed.obj X))) := h

/-- **The split augmentation** `Eⁿ(X) ≅ Eⁿ(*) ⊞ Eⁿ(X, *)` of a pointed CW complex `X`: the
splitting of the pair `(X, *)` given by the retraction `X ⟶ *`. The first summand is included by
`X ⟶ *` and the second by `(X, ∅) ⟶ (X, *)`. The subspace of `(X, *)` is `CWPair.point` by
definition. -/
def augmentationIso (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory)
    [HasBinaryBiproduct ((E.E n).obj (op CWPair.point)) ((E.E n).obj (op (CWPair.pointed.obj X)))] :
    (E.E n).obj (op (CWPair.ambient.obj (CWPair.pointed.obj X))) ≅
      (E.E n).obj (op CWPair.point) ⊞ (E.E n).obj (op (CWPair.pointed.obj X)) :=
  E.isoBiprodOfRetraction n (X := CWPair.pointed.obj X) (CWPair.ambientToPoint _)
    (by rw [CWPair.subspaceι_app_pointed]; exact CWPair.basepointι_comp_ambientToPoint X)

@[reassoc (attr := simp)]
lemma inl_augmentationIso_inv (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory)
    [HasBinaryBiproduct ((E.E n).obj (op CWPair.point)) ((E.E n).obj (op (CWPair.pointed.obj X)))] :
    biprod.inl ≫ (E.augmentationIso n X).inv =
      (E.E n).map (CWPair.ambientToPoint (CWPair.pointed.obj X)).op :=
  E.inl_isoBiprodOfRetraction_inv n (X := CWPair.pointed.obj X) _ _

@[reassoc (attr := simp)]
lemma inr_augmentationIso_inv (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory)
    [HasBinaryBiproduct ((E.E n).obj (op CWPair.point)) ((E.E n).obj (op (CWPair.pointed.obj X)))] :
    biprod.inr ≫ (E.augmentationIso n X).inv =
      (E.E n).map (CWPair.ambientπ.app (CWPair.pointed.obj X)).op :=
  E.inr_isoBiprodOfRetraction_inv n (X := CWPair.pointed.obj X) _ _

/-- The first component of the splitting is restriction to the basepoint. -/
@[reassoc (attr := simp)]
lemma augmentationIso_hom_fst (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory)
    [HasBinaryBiproduct ((E.E n).obj (op CWPair.point)) ((E.E n).obj (op (CWPair.pointed.obj X)))] :
    (E.augmentationIso n X).hom ≫ biprod.fst = (E.E n).map (CWPair.basepointι X).op := by
  rw [← CWPair.subspaceι_app_pointed]
  exact E.isoBiprodOfRetraction_hom_fst n (X := CWPair.pointed.obj X) _ _

/-- The splitting is natural in based maps. -/
@[reassoc]
theorem augmentationIso_hom_naturality
    {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory}
    [HasBinaryBiproduct ((E.E n).obj (op CWPair.point)) ((E.E n).obj (op (CWPair.pointed.obj X)))]
    [HasBinaryBiproduct ((E.E n).obj (op CWPair.point)) ((E.E n).obj (op (CWPair.pointed.obj Y)))]
    (f : X ⟶ Y) :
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
