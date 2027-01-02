/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Skeletal

/-!
# Isomorphism classes of simple objects

For a category with zero morphisms, `TauCeti.SimpleClasses C` is the subtype of the skeleton of
`C` consisting of the classes represented by simple objects.  Using the skeleton makes equality
in this type exactly isomorphism of representatives, while retaining a chosen representative in
`C` for constructions indexed by simple classes.

The type is invariant under equivalence of categories.  This lets finiteness assumptions and sums
over simple classes be transported without choosing a separate indexing family of objects.
In a preadditive category with kernels, Schur's lemma makes the chosen representatives of
distinct simple classes hom orthogonal.

## Main declarations

* `TauCeti.SimpleClasses`: the type of isomorphism classes of simple objects;
* `TauCeti.SimpleClasses.classOf`: the class of a simple object;
* `TauCeti.SimpleClasses.eq_iff_nonempty_iso`: two classes are equal exactly when their
  representatives are isomorphic;
* `TauCeti.SimpleClasses.equivOfFamily` identifies the indices of a complete family of pairwise
  nonisomorphic simple objects with the simple classes.
* `TauCeti.SimpleClasses.equiv`: an equivalence of categories induces an equivalence between their
  types of simple classes;
* `TauCeti.SimpleClasses.homOrthogonal_repr`: in a preadditive category with kernels, the chosen
  representatives of distinct simple classes are hom orthogonal (Schur's lemma);
* `TauCeti.SimpleClasses.classOf_eq_iff_exists_ne_zero`: two simple objects have the same class
  exactly when there is a nonzero morphism between them (Schur's lemma);
* `TauCeti.simpleEndFinite`: finite generation of endomorphisms for all chosen representatives
  implies finite generation of endomorphisms for every simple object;
* `TauCeti.SimpleClasses.decompProj`, `TauCeti.SimpleClasses.decompIncl`,
  `TauCeti.SimpleClasses.decompProj_def`, `TauCeti.SimpleClasses.decompIncl_def`,
  `TauCeti.SimpleClasses.decompIncl_comp_decompProj_self`,
  `TauCeti.SimpleClasses.decompIncl_comp_decompProj_ne`,
  `TauCeti.SimpleClasses.sum_decompProj_comp_decompIncl_eq_id`,
  `TauCeti.SimpleClasses.decompBicone`,
  `TauCeti.SimpleClasses.isBilimitDecompBicone`,
  `TauCeti.SimpleClasses.hom_eq_sum_comp_decompProj_comp_decompIncl`, and
  `TauCeti.SimpleClasses.hom_eq_sum_decompProj_comp_decompIncl_comp`: projections and inclusions
  through the chosen representatives of a biproduct decomposition into simple objects, their
  orthogonality, the resulting bilimit bicone, and the resolution of the identity.
* `CategoryTheory.NatTrans.app_eq_sum_decomp_to_id` and
  `CategoryTheory.NatTrans.app_eq_sum_decomp_from_id`: reconstruct a component of a natural
  transformation to or from the identity functor from any finite simple decomposition.
-/

public section

namespace TauCeti

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

variable (C : Type u₁) [_root_.CategoryTheory.Category.{v₁} C]
  [_root_.CategoryTheory.Limits.HasZeroMorphisms C]

/-- The isomorphism classes of simple objects of `C`, realized as the simple part of its
skeleton. -/
abbrev SimpleClasses := {X : Skeleton C // Simple X.out}

namespace SimpleClasses

variable {C}

/-- The chosen representative in `C` of a simple isomorphism class. -/
noncomputable abbrev repr (S : SimpleClasses C) : C := S.val.out

/-- The chosen representative of a simple class is simple. -/
instance (S : SimpleClasses C) : Simple S.repr := S.property

/-- The isomorphism class of a simple object. -/
noncomputable def classOf (X : C) [Simple X] : SimpleClasses C :=
  ⟨toSkeleton X, Simple.of_iso (fromSkeletonToSkeletonIso X)⟩

/-- The chosen representative of the class of a simple object is isomorphic to that object. -/
noncomputable def classOfReprIso (X : C) [Simple X] : (classOf X).repr ≅ X :=
  fromSkeletonToSkeletonIso X

/-- Taking the class of a chosen representative recovers the original simple class. -/
@[simp]
theorem classOf_repr (S : SimpleClasses C) : classOf S.repr = S := by
  apply Subtype.ext
  exact toSkeleton_fromSkeleton_obj S.val

/-- Two simple classes are equal exactly when their chosen representatives are isomorphic. -/
@[simp]
theorem eq_iff_nonempty_iso (S T : SimpleClasses C) :
    S = T ↔ Nonempty (S.repr ≅ T.repr) := by
  rw [Subtype.ext_iff, ← toSkeleton_fromSkeleton_obj S.val,
    ← toSkeleton_fromSkeleton_obj T.val, toSkeleton_eq_toSkeleton_iff]
  rfl

/-- Two simple objects determine the same simple class exactly when they are isomorphic. -/
theorem classOf_eq_iff_nonempty_iso (X Y : C) [Simple X] [Simple Y] :
    classOf X = classOf Y ↔ Nonempty (X ≅ Y) := by
  rw [Subtype.ext_iff]
  exact toSkeleton_eq_toSkeleton_iff

section Family

variable {ι : Type*} (S : ι → C) [∀ i, Simple (S i)]
  (complete : ∀ (X : C) [Simple X], ∃ i, Nonempty (X ≅ S i))
  (distinct : ∀ i j, Nonempty (S i ≅ S j) → i = j)

/-- A complete family of pairwise nonisomorphic simple objects indexes the simple classes.
This abstracts the construction for split simple families in
`TauCeti.IsSplitSimpleFamily.simpleClassesEquiv`. -/
noncomputable def equivOfFamily : ι ≃ SimpleClasses C :=
  Equiv.ofBijective (fun i ↦ classOf (S i)) <| by
    refine ⟨fun i j h ↦ distinct i j ((classOf_eq_iff_nonempty_iso _ _).mp h), fun T ↦ ?_⟩
    obtain ⟨i, ⟨e⟩⟩ := complete T.repr
    exact ⟨i, ((classOf_eq_iff_nonempty_iso _ _).mpr ⟨e.symm⟩).trans (classOf_repr T)⟩

@[simp]
theorem equivOfFamily_apply (i : ι) :
    equivOfFamily S complete distinct i = classOf (S i) := by
  rw [equivOfFamily]
  exact Equiv.ofBijective_apply _ _ _

end Family

/-- Every simple object is isomorphic to the representative of a unique simple class. -/
theorem existsUnique_nonempty_iso_repr (X : C) [Simple X] :
    ∃! S : SimpleClasses C, Nonempty (X ≅ S.repr) := by
  refine ⟨classOf X, ⟨(classOfReprIso X).symm⟩, ?_⟩
  rintro T ⟨i⟩
  apply (eq_iff_nonempty_iso T (classOf X)).2
  exact ⟨i.symm.trans (classOfReprIso X).symm⟩

section Equivalence

variable {D : Type u₂} [_root_.CategoryTheory.Category.{v₂} D]
  [_root_.CategoryTheory.Limits.HasZeroMorphisms D]

/-- An equivalence of categories induces an equivalence between their simple isomorphism classes. -/
noncomputable def equiv (e : C ≌ D) : SimpleClasses C ≃ SimpleClasses D where
  toFun S := by
    let _ := _root_.CategoryTheory.simple_obj e.functor S.repr
    exact classOf (e.functor.obj S.repr)
  invFun T := by
    let _ := _root_.CategoryTheory.simple_obj e.inverse T.repr
    exact classOf (e.inverse.obj T.repr)
  left_inv S := by
    let _ : Simple (e.functor.obj S.repr) :=
      _root_.CategoryTheory.simple_obj e.functor S.repr
    let _ : Simple (e.inverse.obj (classOf (e.functor.obj S.repr)).repr) :=
      _root_.CategoryTheory.simple_obj e.inverse _
    apply (eq_iff_nonempty_iso _ _).2
    exact ⟨classOfReprIso _ ≪≫ e.inverse.mapIso (classOfReprIso _) ≪≫
      (e.unitIso.app S.repr).symm⟩
  right_inv T := by
    let _ : Simple (e.inverse.obj T.repr) :=
      _root_.CategoryTheory.simple_obj e.inverse T.repr
    let _ : Simple (e.functor.obj (classOf (e.inverse.obj T.repr)).repr) :=
      _root_.CategoryTheory.simple_obj e.functor _
    apply (eq_iff_nonempty_iso _ _).2
    exact ⟨classOfReprIso _ ≪≫ e.functor.mapIso (classOfReprIso _) ≪≫
      e.counitIso.app T.repr⟩

/-- The representative of the image of a simple class under an equivalence is isomorphic to the
image of its representative. -/
noncomputable def equivApplyReprIso (e : C ≌ D) (S : SimpleClasses C) :
    (equiv e S).repr ≅ e.functor.obj S.repr :=
  by
    let _ := _root_.CategoryTheory.simple_obj e.functor S.repr
    exact classOfReprIso _

/-- The equivalence on simple classes maps the class of an object to the class of its image. -/
@[simp]
theorem equiv_apply_classOf (e : C ≌ D) (X : C) [Simple X] :
    equiv e (classOf X) =
      @classOf D _ _ (e.functor.obj X) (_root_.CategoryTheory.simple_obj e.functor X) := by
  let _ : Simple (e.functor.obj X) := _root_.CategoryTheory.simple_obj e.functor X
  apply (eq_iff_nonempty_iso _ _).2
  exact ⟨equivApplyReprIso e (classOf X) ≪≫ e.functor.mapIso (classOfReprIso X) ≪≫
    (classOfReprIso _).symm⟩

end Equivalence

/-- Distinct isomorphism classes of simple objects have no nonzero morphisms between their
representatives. -/
theorem homOrthogonal_repr {D : Type u₁} [Category.{v₁} D] [Preadditive D] [HasKernels D] :
    HomOrthogonal (repr (C := D)) := by
  intro S T h
  apply subsingleton_of_forall_eq (0 : S.repr ⟶ T.repr)
  intro f
  by_contra hf
  have := isIso_of_hom_simple hf
  exact h ((eq_iff_nonempty_iso S T).2 ⟨asIso f⟩)

/-- Two simple objects have the same class exactly when there is a nonzero morphism between them
(Schur's lemma). -/
theorem classOf_eq_iff_exists_ne_zero {D : Type u₁} [Category.{v₁} D] [Preadditive D]
    [HasKernels D] {X Y : D} [Simple X] [Simple Y] :
    classOf X = classOf Y ↔ ∃ f : X ⟶ Y, f ≠ 0 := by
  rw [classOf_eq_iff_nonempty_iso]
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom, (isIso_iff_ne_zero e.hom).1 inferInstance⟩
  · rintro ⟨f, hf⟩
    have := isIso_of_hom_simple hf
    exact ⟨asIso f⟩

/-- Projection from `Y` onto the chosen representative `(classOf (a i)).repr` of the `i`-th
summand in a biproduct decomposition `e : Y ≅ ⨁ a` into simple objects. -/
noncomputable def decompProj {Y : C} {ι : Type*} (a : ι → C) [∀ i, Simple (a i)]
    [HasBiproduct a] (e : Y ≅ ⨁ a) (i : ι) : Y ⟶ (classOf (a i)).repr :=
  e.hom ≫ biproduct.π a i ≫ (classOfReprIso (a i)).inv

/-- Inclusion from the chosen representative `(classOf (a i)).repr` of the `i`-th summand into
`Y` in a biproduct decomposition `e : Y ≅ ⨁ a` into simple objects. -/
noncomputable def decompIncl {Y : C} {ι : Type*} (a : ι → C) [∀ i, Simple (a i)]
    [HasBiproduct a] (e : Y ≅ ⨁ a) (i : ι) : (classOf (a i)).repr ⟶ Y :=
  (classOfReprIso (a i)).hom ≫ biproduct.ι a i ≫ e.inv

/-- Defining equation of `TauCeti.SimpleClasses.decompProj`. -/
theorem decompProj_def {Y : C} {ι : Type*} (a : ι → C) [∀ i, Simple (a i)]
    [HasBiproduct a] (e : Y ≅ ⨁ a) (i : ι) :
    decompProj a e i = e.hom ≫ biproduct.π a i ≫ (classOfReprIso (a i)).inv := by
  rfl

/-- Defining equation of `TauCeti.SimpleClasses.decompIncl`. -/
theorem decompIncl_def {Y : C} {ι : Type*} (a : ι → C) [∀ i, Simple (a i)]
    [HasBiproduct a] (e : Y ≅ ⨁ a) (i : ι) :
    decompIncl a e i = (classOfReprIso (a i)).hom ≫ biproduct.ι a i ≫ e.inv := by
  rfl

/-- Composing the `i`-th decomposition inclusion with the `i`-th decomposition projection gives
the identity of `(classOf (a i)).repr`. -/
@[reassoc (attr := simp)]
theorem decompIncl_comp_decompProj_self {Y : C} {ι : Type*} (a : ι → C) [∀ i, Simple (a i)]
    [HasBiproduct a] (e : Y ≅ ⨁ a) (i : ι) :
    decompIncl a e i ≫ decompProj a e i = 𝟙 (classOf (a i)).repr := by
  simp [decompIncl_def, decompProj_def]

/-- Composing the `i`-th decomposition inclusion with the `j`-th decomposition projection vanishes
for `i ≠ j`. -/
@[reassoc (attr := simp)]
theorem decompIncl_comp_decompProj_ne {Y : C} {ι : Type*} (a : ι → C) [∀ i, Simple (a i)]
    [HasBiproduct a] (e : Y ≅ ⨁ a) {i j : ι} (h : i ≠ j) :
    decompIncl a e i ≫ decompProj a e j = 0 := by
  simp [decompIncl_def, decompProj_def, biproduct.ι_π_ne_assoc a h]

/-- A biproduct decomposition `e : Y ≅ ⨁ a` into simple objects resolves `𝟙 Y` through the chosen
representatives `(classOf (a i)).repr` of their isomorphism classes. -/
theorem sum_decompProj_comp_decompIncl_eq_id {D : Type u₁} [Category.{v₁} D] [Preadditive D]
    {Y : D} {ι : Type*} [Fintype ι] (a : ι → D) [∀ i, Simple (a i)] [HasBiproduct a]
    (e : Y ≅ ⨁ a) :
    ∑ i : ι, decompProj a e i ≫ decompIncl a e i = 𝟙 Y := by
  simp only [decompProj_def, decompIncl_def, Category.assoc, Iso.inv_hom_id_assoc]
  calc ∑ i, e.hom ≫ biproduct.π a i ≫ biproduct.ι a i ≫ e.inv
      = e.hom ≫ (∑ i, biproduct.π a i ≫ biproduct.ι a i) ≫ e.inv := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = 𝟙 Y := by rw [biproduct.total, Category.id_comp, e.hom_inv_id]

/-- The bicone on `Y` over the chosen simple representatives `(classOf (a i)).repr` induced by a
simple biproduct decomposition `e : Y ≅ ⨁ a`. -/
@[expose] noncomputable def decompBicone {Y : C} {ι : Type*} (a : ι → C) [∀ i, Simple (a i)]
    [HasBiproduct a] (e : Y ≅ ⨁ a) : Bicone (fun i ↦ (classOf (a i)).repr) where
  pt := Y
  π := decompProj a e
  ι := decompIncl a e
  ι_π i j := by
    split_ifs with h
    · subst h; simp
    · simp [h]

/-- The cone point of `decompBicone a e` is `Y`. -/
@[simp]
theorem decompBicone_pt {Y : C} {ι : Type*} (a : ι → C) [∀ i, Simple (a i)] [HasBiproduct a]
    (e : Y ≅ ⨁ a) : (decompBicone a e).pt = Y :=
  (rfl)

/-- The `i`-th projection of `decompBicone a e` is `decompProj a e i`. -/
@[simp]
theorem decompBicone_π {Y : C} {ι : Type*} (a : ι → C) [∀ i, Simple (a i)] [HasBiproduct a]
    (e : Y ≅ ⨁ a) (i : ι) : (decompBicone a e).π i = decompProj a e i :=
  (rfl)

/-- The `i`-th inclusion of `decompBicone a e` is `decompIncl a e i`. -/
@[simp]
theorem decompBicone_ι {Y : C} {ι : Type*} (a : ι → C) [∀ i, Simple (a i)] [HasBiproduct a]
    (e : Y ≅ ⨁ a) (i : ι) : (decompBicone a e).ι i = decompIncl a e i :=
  (rfl)

/-- `decompBicone a e` is a bilimit bicone. -/
noncomputable def isBilimitDecompBicone {D : Type u₁} [Category.{v₁} D] [Preadditive D]
    {Y : D} {ι : Type*} [Fintype ι] (a : ι → D) [∀ i, Simple (a i)] [HasBiproduct a]
    (e : Y ≅ ⨁ a) : (decompBicone a e).IsBilimit :=
  isBilimitOfTotal _ (sum_decompProj_comp_decompIncl_eq_id a e)

/-- Factoring a morphism `f : Z ⟶ Y` through the chosen representatives `(classOf (a i)).repr`
of a simple biproduct decomposition `e : Y ≅ ⨁ a`. -/
theorem hom_eq_sum_comp_decompProj_comp_decompIncl {D : Type u₁} [Category.{v₁} D] [Preadditive D]
    {Z Y : D} {ι : Type*} [Fintype ι] (a : ι → D) [∀ i, Simple (a i)] [HasBiproduct a]
    (e : Y ≅ ⨁ a) (f : Z ⟶ Y) :
    f = ∑ i : ι, (f ≫ decompProj a e i) ≫ decompIncl a e i := by
  simp only [Category.assoc, ← Preadditive.comp_sum, sum_decompProj_comp_decompIncl_eq_id,
    Category.comp_id]

/-- Factoring a morphism `f : Y ⟶ Z` through the chosen representatives `(classOf (a i)).repr`
of a simple biproduct decomposition `e : Y ≅ ⨁ a`. -/
theorem hom_eq_sum_decompProj_comp_decompIncl_comp {D : Type u₁} [Category.{v₁} D] [Preadditive D]
    {Y Z : D} {ι : Type*} [Fintype ι] (a : ι → D) [∀ i, Simple (a i)] [HasBiproduct a]
    (e : Y ≅ ⨁ a) (f : Y ⟶ Z) :
    f = ∑ i : ι, decompProj a e i ≫ (decompIncl a e i ≫ f) := by
  simp only [← Category.assoc, ← Preadditive.sum_comp, sum_decompProj_comp_decompIncl_eq_id,
    Category.id_comp]

end SimpleClasses

/-- A component of a natural transformation to the identity is the sum of its components on any
finite decomposition into simple objects. The source functor need not be additive. -/
theorem _root_.CategoryTheory.NatTrans.app_eq_sum_decomp_to_id
    {D : Type u₁} [Category.{v₁} D] [Preadditive D] {T : D ⥤ D} (a : T ⟶ 𝟭 D)
    {X : D} {ι : Type*} [Fintype ι] (S : ι → D) [∀ i, Simple (S i)] [HasBiproduct S]
    (e : X ≅ ⨁ S) :
    a.app X = ∑ i, T.map (SimpleClasses.decompProj S e i) ≫
      a.app (SimpleClasses.classOf (S i)).repr ≫
      SimpleClasses.decompIncl S e i := by
  rw [SimpleClasses.hom_eq_sum_comp_decompProj_comp_decompIncl S e (a.app X)]
  apply Finset.sum_congr rfl
  intro i _
  have h := a.naturality (SimpleClasses.decompProj S e i)
  rw [Functor.id_map] at h
  simpa only [Category.assoc] using congrArg
    (fun q ↦ q ≫ SimpleClasses.decompIncl S e i) h.symm

/-- A component of a natural transformation from the identity is the sum of its components on any
finite decomposition into simple objects. The target functor need not be additive. -/
theorem _root_.CategoryTheory.NatTrans.app_eq_sum_decomp_from_id
    {D : Type u₁} [Category.{v₁} D] [Preadditive D] {T : D ⥤ D} (a : 𝟭 D ⟶ T)
    {X : D} {ι : Type*} [Fintype ι] (S : ι → D) [∀ i, Simple (S i)] [HasBiproduct S]
    (e : X ≅ ⨁ S) :
    a.app X = ∑ i, SimpleClasses.decompProj S e i ≫
      a.app (SimpleClasses.classOf (S i)).repr ≫
      T.map (SimpleClasses.decompIncl S e i) := by
  rw [SimpleClasses.hom_eq_sum_decompProj_comp_decompIncl_comp S e (a.app X)]
  apply Finset.sum_congr rfl
  intro i _
  have h := a.naturality (SimpleClasses.decompIncl S e i)
  rw [Functor.id_map] at h
  simpa only [Category.assoc] using congrArg
    (fun q ↦ SimpleClasses.decompProj S e i ≫ q) h

universe v u w

/-- Finiteness of endomorphisms transports from simple representatives to every simple object. -/
instance simpleEndFinite
    {C : Type u} [Category.{v} C] [Preadditive C] (R : Type w) [Semiring R] [Linear R C]
    [∀ S : SimpleClasses C, Module.Finite R (S.repr ⟶ S.repr)]
    (X : C) [Simple X] : Module.Finite R (X ⟶ X) :=
  Module.Finite.equiv (CategoryTheory.Linear.homCongr R (SimpleClasses.classOfReprIso X)
    (SimpleClasses.classOfReprIso X))


end TauCeti
