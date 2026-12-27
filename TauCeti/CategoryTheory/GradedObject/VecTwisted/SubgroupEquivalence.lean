/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Centralizer.Basic
public import TauCeti.CategoryTheory.GradedObject.Reindex
public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction

/-!
# Braided equivalence for subgroup-supported pointed categories

Restriction to a subgroup and extension by zero give an explicit braided monoidal
equivalence. Fibre coproduct inclusions and projections describe both tensorators,
both unit comparisons and both equivalence natural isomorphisms.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.4.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.GradedObject.Monoidal

universe u

namespace TauCeti.VecTwisted

variable {k G : Type u} [CommRing k] [CommGroup G] [DecidableEq G]
  (σ : GradedObject.AbelianCocycle (Additive G) k)

/-- The original braiding on ambient subgroup-supported objects. -/
local instance subgroupAmbientBraiding :
    BraidedCategory (VecTwisted k G σ.toTwistingCocycle) := braidedCategory σ

omit [DecidableEq G] in
/-- Degreewise restriction of a subgroup-supported object to the subgroup, with
the pulled-back associator and braiding cocycle. -/
@[expose]
def subgroupRestrict (H : Subgroup G) : (supported σ H).FullSubcategory ⥤
    VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle where
  obj X := ⟨fun h ↦ X.obj.obj (H.subtype.toAdditive h), (objects_iff _ _).mpr ⟨
    X.obj.hasFiniteSupport.of_injective (f := fun h ↦ H.subtype.toAdditive h)
      (fun _ _ he ↦ Subtype.ext he) (fun _ ↦ id), fun _ ↦ ⟨inferInstance, inferInstance⟩⟩⟩
  map f := ObjectProperty.homMk fun h ↦ f.hom.hom (H.subtype.toAdditive h)

omit [DecidableEq G] in
/-- Restriction reads exactly the original module in each subgroup degree. -/
@[simp]
theorem subgroupRestrict_obj_obj (H : Subgroup G) (X : (supported σ H).FullSubcategory)
    (h : Additive H) : ((subgroupRestrict σ H).obj X).obj h = X.obj.obj (H.subtype.toAdditive h) :=
  rfl

omit [DecidableEq G] in
/-- Restriction reads the original component of every graded morphism. -/
@[simp]
theorem subgroupRestrict_map_hom (H : Subgroup G) {X Y : (supported σ H).FullSubcategory}
    (f : X ⟶ Y) (h : Additive H) :
    ((subgroupRestrict σ H).map f).hom h = f.hom.hom (H.subtype.toAdditive h) := rfl

omit [DecidableEq G] in
/-- A supported object has zero components outside the subgroup. -/
theorem isZero_obj_of_not_mem {H : Subgroup G} (X : (supported σ H).FullSubcategory)
    (g : Additive G) (hg : g.toMul ∉ H) : IsZero (X.obj.obj g) := by
  by_contra h
  exact hg (X.property g ((CategoryTheory.GradedObject.mem_support X.obj.obj g).2 h))

/-- Restricting subgroup-supported objects loses no morphism information. -/
instance subgroupRestrict_faithful (H : Subgroup G) : (subgroupRestrict σ H).Faithful where
  map_injective {X Y} f f' he := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply CategoryTheory.GradedObject.hom_ext
    intro g
    by_cases hg : g.toMul ∈ H
    · have h := congr(($he).hom (.ofMul ⟨g.toMul, hg⟩))
      rw [subgroupRestrict_map_hom, subgroupRestrict_map_hom] at h
      change f.hom.hom g = f'.hom.hom g at h
      exact h
    · exact (isZero_obj_of_not_mem σ X g hg).eq_of_src _ _

open Classical in
/-- Extend a morphism between the restrictions of supported objects by zero in the
degrees outside the subgroup. -/
@[expose]
def subgroupExtendMap (H : Subgroup G) {X Y : (supported σ H).FullSubcategory}
    (f : (subgroupRestrict σ H).obj X ⟶ (subgroupRestrict σ H).obj Y) : X ⟶ Y :=
  ObjectProperty.homMk (ObjectProperty.homMk fun g ↦
    if hg : g.toMul ∈ H then f.hom (.ofMul ⟨g.toMul, hg⟩) else 0)

omit [DecidableEq G] in
/-- Restriction of a degreewise zero-extended map recovers every component of the map. -/
@[simp]
theorem subgroupRestrict_map_subgroupExtendMap (H : Subgroup G)
    {X Y : (supported σ H).FullSubcategory}
    (f : (subgroupRestrict σ H).obj X ⟶ (subgroupRestrict σ H).obj Y) :
    (subgroupRestrict σ H).map (subgroupExtendMap σ H f) = f := by
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro h
  dsimp only [subgroupRestrict, subgroupExtendMap, ObjectProperty.homMk]
  exact dite_eq_left (α := X.obj.obj (H.subtype.toAdditive h) ⟶
    Y.obj.obj (H.subtype.toAdditive h)) h.toMul.property

/-- Every morphism between restricted objects extends to the supported full subcategory. -/
instance subgroupRestrict_full (H : Subgroup G) : (subgroupRestrict σ H).Full where
  map_surjective f := ⟨subgroupExtendMap σ H f, subgroupRestrict_map_subgroupExtendMap σ H f⟩

omit [DecidableEq G] in
/-- Extension by zero is the coproduct reindexing along the subgroup injection. Its
components are finite projective and its support lies in the subgroup. -/
@[expose]
def subgroupExtend (H : Subgroup G) :
    VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle ⥤
      (supported σ H).FullSubcategory where
  obj X := ⟨⟨X.obj.mapObj H.subtype.toAdditive, (objects_iff _ _).mpr
    ⟨X.hasFiniteSupport.mapObj H.subtype.toAdditive, fun g ↦
      ⟨X.hasFiniteSupport.finite_mapObj H.subtype.toAdditive g,
        CategoryTheory.GradedObject.projective_mapObj X.obj H.subtype.toAdditive g⟩⟩⟩, by
    intro g hg
    obtain ⟨h, _, rfl⟩ := X.obj.support_mapObj_subset H.subtype.toAdditive hg
    exact h.toMul.property⟩
  map f := ObjectProperty.homMk (ObjectProperty.homMk
    (CategoryTheory.GradedObject.mapMap f.hom H.subtype.toAdditive))
  map_id X := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact CategoryTheory.GradedObject.mapMap_id X.obj H.subtype.toAdditive
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact CategoryTheory.GradedObject.mapMap_comp f.hom g.hom H.subtype.toAdditive

omit [DecidableEq G] in
/-- Restricting an extended object recovers each subgroup component by the
canonical coproduct descent and inclusion. -/
@[expose]
def subgroupExtendRestrictIso (H : Subgroup G) :
    subgroupExtend σ H ⋙ subgroupRestrict σ H ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _
    (CategoryTheory.GradedObject.isoMk _ _ fun h ↦
      X.obj.mapObjIsoOfInjective H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) h))
    (fun {X Y} f ↦ by
      apply ObjectProperty.hom_ext
      apply CategoryTheory.GradedObject.hom_ext
      intro h
      exact CategoryTheory.GradedObject.mapObjIsoOfInjective_naturality
        X.obj H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) f.hom h)

open Classical in
/-- In a subgroup degree the comparison is coproduct descent; outside the subgroup
both components are zero. -/
@[expose]
def subgroupRestrictExtendComponentIso (H : Subgroup G)
    (X : (supported σ H).FullSubcategory) (g : Additive G) :
    ((subgroupExtend σ H).obj ((subgroupRestrict σ H).obj X)).obj.obj g ≅ X.obj.obj g :=
  if hg : g.toMul ∈ H then
    ((subgroupRestrict σ H).obj X).obj.mapObjIsoOfInjective H.subtype.toAdditive
      (fun _ _ he ↦ Subtype.ext he) (.ofMul ⟨g.toMul, hg⟩)
  else
    (isZero_obj_of_not_mem σ ((subgroupExtend σ H).obj ((subgroupRestrict σ H).obj X))
      g hg).iso (isZero_obj_of_not_mem σ X g hg)

omit [DecidableEq G] in
/-- The inverse comparison in a subgroup degree is the canonical coproduct
inclusion, and the forward comparison is its descent inverse. -/
theorem subgroupRestrictExtendComponentIso_of_mem (H : Subgroup G)
    (X : (supported σ H).FullSubcategory) (g : Additive G) (hg : g.toMul ∈ H) :
    subgroupRestrictExtendComponentIso σ H X g =
      ((subgroupRestrict σ H).obj X).obj.mapObjIsoOfInjective H.subtype.toAdditive
        (fun _ _ he ↦ Subtype.ext he) (.ofMul ⟨g.toMul, hg⟩) := by
  exact dite_eq_left hg

/-- Extension after restriction recovers every supported object, naturally on all
graded morphisms, including the zero components outside the subgroup. -/
@[expose]
def subgroupRestrictExtendIso (H : Subgroup G) :
    subgroupRestrict σ H ⋙ subgroupExtend σ H ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (CategoryTheory.GradedObject.isoMk _ _ (subgroupRestrictExtendComponentIso σ H X))))
    (fun {X Y} f ↦ by
      apply ObjectProperty.hom_ext
      apply ObjectProperty.hom_ext
      apply CategoryTheory.GradedObject.hom_ext
      intro g
      classical
      by_cases hg : g.toMul ∈ H
      · change CategoryTheory.GradedObject.mapMap ((subgroupRestrict σ H).map f).hom
          H.subtype.toAdditive g ≫ (subgroupRestrictExtendComponentIso σ H Y g).hom =
            (subgroupRestrictExtendComponentIso σ H X g).hom ≫ f.hom.hom g
        rw [subgroupRestrictExtendComponentIso_of_mem σ H Y g hg,
          subgroupRestrictExtendComponentIso_of_mem σ H X g hg]
        exact CategoryTheory.GradedObject.mapObjIsoOfInjective_naturality
          ((subgroupRestrict σ H).obj X).obj H.subtype.toAdditive
          (fun _ _ he ↦ Subtype.ext he) ((subgroupRestrict σ H).map f).hom
          (.ofMul ⟨g.toMul, hg⟩)
      · exact (isZero_obj_of_not_mem σ
          ((subgroupExtend σ H).obj ((subgroupRestrict σ H).obj X)) g hg).eq_of_src _ _)

omit [DecidableEq G] in
/-- The raw restriction/extension comparisons already satisfy the equivalence
triangle; no adjustment of their component formulas is needed. -/
theorem subgroupExtend_unit_comp_counit (H : Subgroup G)
    (X : VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle) :
    (subgroupExtend σ H).map ((subgroupExtendRestrictIso σ H).inv.app X) ≫
      (subgroupRestrictExtendIso σ H).hom.app ((subgroupExtend σ H).obj X) =
        𝟙 ((subgroupExtend σ H).obj X) := by
  apply (subgroupRestrict σ H).map_injective
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro h
  change CategoryTheory.GradedObject.mapMap
      (fun j ↦ (X.obj.mapObjIsoOfInjective H.subtype.toAdditive
        (fun _ _ he ↦ Subtype.ext he) j).inv) H.subtype.toAdditive (H.subtype.toAdditive h) ≫
      (subgroupRestrictExtendComponentIso σ H ((subgroupExtend σ H).obj X)
        (H.subtype.toAdditive h)).hom =
      𝟙 (X.obj.mapObj H.subtype.toAdditive (H.subtype.toAdditive h))
  rw [subgroupRestrictExtendComponentIso_of_mem σ H ((subgroupExtend σ H).obj X)
    (H.subtype.toAdditive h) h.toMul.property]
  exact X.obj.mapObjIsoOfInjective_triangle H.subtype.toAdditive
    (fun _ _ he ↦ Subtype.ext he) h

/-- The explicit extension-by-zero equivalence with the supported full subcategory.
Both natural isomorphisms are degreewise coproduct comparisons. -/
@[expose]
def subgroupEquivalence (H : Subgroup G) :
    VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle ≌
      (supported σ H).FullSubcategory where
  functor := subgroupExtend σ H
  inverse := subgroupRestrict σ H
  unitIso := (subgroupExtendRestrictIso σ H).symm
  counitIso := subgroupRestrictExtendIso σ H
  functor_unitIso_comp := subgroupExtend_unit_comp_counit σ H

omit [DecidableEq G] in
/-- Extension reads the coproduct over the fibre of the subgroup inclusion. -/
@[simp]
theorem subgroupExtend_obj_obj (H : Subgroup G)
    (X : VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle) (g : Additive G) :
    ((subgroupExtend σ H).obj X).obj.obj g = X.obj.mapObj H.subtype.toAdditive g := rfl

omit [DecidableEq G] in
/-- Extension maps every morphism by its component maps on the fibre coproduct. -/
@[simp]
theorem subgroupExtend_map_hom (H : Subgroup G)
    {X Y : VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle}
    (f : X ⟶ Y) (g : Additive G) :
    ((subgroupExtend σ H).map f).hom.hom g =
      CategoryTheory.GradedObject.mapMap f.hom H.subtype.toAdditive g := rfl

/-- The forward tensor comparison includes every subgroup tensor summand in the
same summand of the ambient convolution tensor product. -/
@[expose]
def subgroupRestrictTensorHom (H : Subgroup G) (X Y : (supported σ H).FullSubcategory) :
    (subgroupRestrict σ H).obj X ⊗ (subgroupRestrict σ H).obj Y ⟶
      (subgroupRestrict σ H).obj (X ⊗ Y) :=
  ObjectProperty.homMk fun n ↦ tensorObjDesc
    (X₁ := ((subgroupRestrict σ H).obj X).obj)
    (X₂ := ((subgroupRestrict σ H).obj Y).obj) fun i j hij ↦
      ιTensorObj X.obj.obj Y.obj.obj (H.subtype.toAdditive i) (H.subtype.toAdditive j)
        (H.subtype.toAdditive n) (by rw [← hij, map_add])

open Classical in
/-- The inverse tensor comparison retains the summands whose two degrees lie in
`H`, and sends the remaining zero summands to zero. -/
@[expose]
def subgroupRestrictTensorInv (H : Subgroup G) (X Y : (supported σ H).FullSubcategory) :
    (subgroupRestrict σ H).obj (X ⊗ Y) ⟶
      (subgroupRestrict σ H).obj X ⊗ (subgroupRestrict σ H).obj Y :=
  ObjectProperty.homMk fun n ↦ tensorObjDesc (X₁ := X.obj.obj) (X₂ := Y.obj.obj)
    fun a b hab ↦ if ha : a.toMul ∈ H then if hb : b.toMul ∈ H then
      ιTensorObj ((subgroupRestrict σ H).obj X).obj ((subgroupRestrict σ H).obj Y).obj
        (.ofMul ⟨a.toMul, ha⟩) (.ofMul ⟨b.toMul, hb⟩) n (by
          apply Subtype.ext
          exact hab)
    else 0 else 0

/-- The tensor comparison followed by its inverse is the identity on every
subgroup tensor summand. -/
theorem subgroupRestrictTensorHom_comp_inv (H : Subgroup G)
    (X Y : (supported σ H).FullSubcategory) :
    subgroupRestrictTensorHom σ H X Y ≫ subgroupRestrictTensorInv σ H X Y = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  change (subgroupRestrictTensorHom σ H X Y).hom n ≫
      (subgroupRestrictTensorInv σ H X Y).hom n = 𝟙 _
  refine tensorObj_ext _ _ fun i j hij ↦ ?_
  dsimp only [subgroupRestrictTensorHom, subgroupRestrictTensorInv, ObjectProperty.homMk]
  erw [ι_tensorObjDesc_assoc, ι_tensorObjDesc, Category.comp_id]
  simp [i.toMul.property, j.toMul.property]
  rfl

/-- The inverse followed by the tensor comparison is the identity, including the
zero summands with a degree outside the subgroup. -/
theorem subgroupRestrictTensorInv_comp_hom (H : Subgroup G)
    (X Y : (supported σ H).FullSubcategory) :
    subgroupRestrictTensorInv σ H X Y ≫ subgroupRestrictTensorHom σ H X Y = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  change (subgroupRestrictTensorInv σ H X Y).hom n ≫
      (subgroupRestrictTensorHom σ H X Y).hom n = 𝟙 _
  refine tensorObj_ext _ _ fun a b hab ↦ ?_
  classical
  by_cases ha : a.toMul ∈ H
  · by_cases hb : b.toMul ∈ H
    · dsimp only [subgroupRestrictTensorHom, subgroupRestrictTensorInv, ObjectProperty.homMk]
      erw [ι_tensorObjDesc_assoc]
      erw [dite_eq_left ha, dite_eq_left hb]
      simp only [GradedObject.AbelianCocycle.comap_toTwistingCocycle,
        subgroupRestrict_obj_obj, ObjectProperty.tensorObj_obj, MonoidHom.coe_toAdditive,
        Subgroup.coe_subtype, Function.comp_apply]
      erw [ι_tensorObjDesc, Category.comp_id]
      rfl
    · exact ((tensorLeft (X.obj.obj a)).map_isZero
        (isZero_obj_of_not_mem σ Y b hb)).eq_of_src _ _
  · exact ((tensorRight (Y.obj.obj b)).map_isZero
      (isZero_obj_of_not_mem σ X a ha)).eq_of_src _ _

/-- The tensor comparison is an isomorphism with the explicit zero-summand inverse. -/
@[expose]
def subgroupRestrictTensorIso (H : Subgroup G) (X Y : (supported σ H).FullSubcategory) :
    (subgroupRestrict σ H).obj X ⊗ (subgroupRestrict σ H).obj Y ≅
      (subgroupRestrict σ H).obj (X ⊗ Y) where
  hom := subgroupRestrictTensorHom σ H X Y
  inv := subgroupRestrictTensorInv σ H X Y
  hom_inv_id := subgroupRestrictTensorHom_comp_inv σ H X Y
  inv_hom_id := subgroupRestrictTensorInv_comp_hom σ H X Y

/-- The unit comparison identifies the degree-zero unit module and the zero
components in all other subgroup degrees. -/
@[expose]
def subgroupRestrictUnitIso (H : Subgroup G) :
    𝟙_ (VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle) ≅
      (subgroupRestrict σ H).obj (𝟙_ (supported σ H).FullSubcategory) :=
  ObjectProperty.isoMk _ (CategoryTheory.GradedObject.isoMk _ _ fun n ↦ eqToIso (by
    change tensorUnit n = tensorUnit (H.subtype.toAdditive n)
    simp [CategoryTheory.GradedObject.Monoidal.tensorUnit, CategoryTheory.GradedObject.single]))

/-- The forward tensor comparison on each subgroup homogeneous summand. -/
@[reassoc (attr := simp)]
theorem ι_subgroupRestrictTensorHom (H : Subgroup G)
    (X Y : (supported σ H).FullSubcategory) (i j n : Additive H) (h : i + j = n) :
    ιTensorObj ((subgroupRestrict σ H).obj X).obj ((subgroupRestrict σ H).obj Y).obj i j n h ≫
        (subgroupRestrictTensorHom σ H X Y).hom n =
      ιTensorObj X.obj.obj Y.obj.obj (H.subtype.toAdditive i) (H.subtype.toAdditive j)
        (H.subtype.toAdditive n) (by rw [← h, map_add]) := by
  dsimp only [subgroupRestrictTensorHom, ObjectProperty.homMk]
  exact ι_tensorObjDesc _ i j h

/-- The tensor comparison is natural in the left input on every graded morphism. -/
theorem subgroupRestrictTensorHom_natural_left (H : Subgroup G)
    {X Y : (supported σ H).FullSubcategory} (f : X ⟶ Y)
    (Z : (supported σ H).FullSubcategory) :
    (subgroupRestrict σ H).map f ▷ (subgroupRestrict σ H).obj Z ≫
        subgroupRestrictTensorHom σ H Y Z =
      subgroupRestrictTensorHom σ H X Z ≫ (subgroupRestrict σ H).map (f ▷ Z) := by
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  change CategoryTheory.GradedObject.Monoidal.tensorHom ((subgroupRestrict σ H).map f).hom
      (𝟙 ((subgroupRestrict σ H).obj Z).obj) n ≫
        (subgroupRestrictTensorHom σ H Y Z).hom n =
      (subgroupRestrictTensorHom σ H X Z).hom n ≫
        CategoryTheory.GradedObject.Monoidal.tensorHom f.hom.hom (𝟙 Z.obj.obj)
          (H.subtype.toAdditive n)
  refine tensorObj_ext _ _ fun i j h ↦ ?_
  erw [ι_tensorHom_assoc, ι_subgroupRestrictTensorHom,
    ι_subgroupRestrictTensorHom_assoc, ι_tensorHom]
  rfl

/-- The tensor comparison is natural in the right input on every graded morphism. -/
theorem subgroupRestrictTensorHom_natural_right (H : Subgroup G)
    {X Y : (supported σ H).FullSubcategory} (Z : (supported σ H).FullSubcategory)
    (f : X ⟶ Y) :
    (subgroupRestrict σ H).obj Z ◁ (subgroupRestrict σ H).map f ≫
        subgroupRestrictTensorHom σ H Z Y =
      subgroupRestrictTensorHom σ H Z X ≫ (subgroupRestrict σ H).map (Z ◁ f) := by
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  change CategoryTheory.GradedObject.Monoidal.tensorHom (𝟙 ((subgroupRestrict σ H).obj Z).obj)
      ((subgroupRestrict σ H).map f).hom n ≫
        (subgroupRestrictTensorHom σ H Z Y).hom n =
      (subgroupRestrictTensorHom σ H Z X).hom n ≫
        CategoryTheory.GradedObject.Monoidal.tensorHom (𝟙 Z.obj.obj) f.hom.hom
          (H.subtype.toAdditive n)
  refine tensorObj_ext _ _ fun i j h ↦ ?_
  erw [ι_tensorHom_assoc, ι_subgroupRestrictTensorHom,
    ι_subgroupRestrictTensorHom_assoc, ι_tensorHom]
  rfl

/-- Restriction retains the actual cocycle braiding, through the homogeneous
tensor comparison, for every pair of supported objects. -/
theorem subgroupRestrictTensorHom_braided (H : Subgroup G)
    (X Y : (supported σ H).FullSubcategory) :
    (@BraidedCategory.braiding _ _ _ (braidedCategory (σ.comap H.subtype.toAdditive))
        ((subgroupRestrict σ H).obj X) ((subgroupRestrict σ H).obj Y)).hom ≫
      subgroupRestrictTensorHom σ H Y X =
    subgroupRestrictTensorHom σ H X Y ≫ (subgroupRestrict σ H).map
      (@BraidedCategory.braiding _ _ _ (supportedBraidedCategory σ H) X Y).hom := by
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  change (@BraidedCategory.braiding _ _ _ (braidedCategory (σ.comap H.subtype.toAdditive))
      ((subgroupRestrict σ H).obj X) ((subgroupRestrict σ H).obj Y)).hom.hom n ≫
        (subgroupRestrictTensorHom σ H Y X).hom n =
      (subgroupRestrictTensorHom σ H X Y).hom n ≫
        (@BraidedCategory.braiding _ _ _ (braidedCategory σ) X.obj Y.obj).hom.hom
          (H.subtype.toAdditive n)
  rw [braiding_hom_hom, braiding_hom_hom]
  refine tensorObj_ext _ _ fun i j h ↦ ?_
  erw [ι_twistedBraiding_hom_assoc, ι_subgroupRestrictTensorHom_assoc,
    ι_twistedBraiding_hom, Linear.smul_comp, Category.assoc,
    ι_subgroupRestrictTensorHom]
  rfl

/-- On a left-associated homogeneous triple, the two tensor comparisons include
the same ambient triple summand. -/
@[reassoc (attr := simp)]
theorem ιTensorObj₃'_subgroupRestrictTensorHom (H : Subgroup G)
    (X Y Z : (supported σ H).FullSubcategory) (i j k n : Additive H)
    (h : i + j + k = n) :
    ιTensorObj₃' ((subgroupRestrict σ H).obj X).obj ((subgroupRestrict σ H).obj Y).obj
        ((subgroupRestrict σ H).obj Z).obj i j k n h ≫
      CategoryTheory.GradedObject.Monoidal.tensorHom (subgroupRestrictTensorHom σ H X Y).hom
        (𝟙 ((subgroupRestrict σ H).obj Z).obj) n ≫
      (subgroupRestrictTensorHom σ H (X ⊗ Y) Z).hom n =
    ιTensorObj₃' X.obj.obj Y.obj.obj Z.obj.obj (H.subtype.toAdditive i)
      (H.subtype.toAdditive j) (H.subtype.toAdditive k) (H.subtype.toAdditive n)
      (by rw [← h, map_add, map_add]) := by
  erw [ιTensorObj₃'_eq X.obj.obj Y.obj.obj Z.obj.obj _ _ _ _ _
    (H.subtype.toAdditive (i + j)) (map_add H.subtype.toAdditive i j).symm]
  dsimp only [ιTensorObj₃']
  erw [Category.assoc, ι_tensorHom_assoc, tensorHom_id,
    ι_subgroupRestrictTensorHom, ← comp_whiskerRight_assoc,
    ι_subgroupRestrictTensorHom]
  rfl

/-- On a right-associated homogeneous triple, the two tensor comparisons include
the same ambient triple summand. -/
@[reassoc (attr := simp)]
theorem ιTensorObj₃_subgroupRestrictTensorHom (H : Subgroup G)
    (X Y Z : (supported σ H).FullSubcategory) (i j k n : Additive H)
    (h : i + j + k = n) :
    ιTensorObj₃ ((subgroupRestrict σ H).obj X).obj ((subgroupRestrict σ H).obj Y).obj
        ((subgroupRestrict σ H).obj Z).obj i j k n h ≫
      CategoryTheory.GradedObject.Monoidal.tensorHom (𝟙 ((subgroupRestrict σ H).obj X).obj)
        (subgroupRestrictTensorHom σ H Y Z).hom n ≫
      (subgroupRestrictTensorHom σ H X (Y ⊗ Z)).hom n =
    ιTensorObj₃ X.obj.obj Y.obj.obj Z.obj.obj (H.subtype.toAdditive i)
      (H.subtype.toAdditive j) (H.subtype.toAdditive k) (H.subtype.toAdditive n)
      (by rw [← h, map_add, map_add]) := by
  erw [ιTensorObj₃_eq X.obj.obj Y.obj.obj Z.obj.obj _ _ _ _ _
    (H.subtype.toAdditive (j + k)) (map_add H.subtype.toAdditive j k).symm,
    ιTensorObj₃_eq _ _ _ _ _ _ _ _ (j + k) rfl]
  erw [Category.assoc, ι_tensorHom_assoc, id_tensorHom,
    ι_subgroupRestrictTensorHom, ← whiskerLeft_comp_assoc,
    ι_subgroupRestrictTensorHom]
  rfl

/-- Restriction preserves the associator twisted by the original cocycle. The
pullback is evaluated on subgroup degrees, with no assumption that `ω = 1`. -/
theorem subgroupRestrictTensorHom_associativity (H : Subgroup G)
    (X Y Z : (supported σ H).FullSubcategory) :
    subgroupRestrictTensorHom σ H X Y ▷ (subgroupRestrict σ H).obj Z ≫
        subgroupRestrictTensorHom σ H (X ⊗ Y) Z ≫
        (subgroupRestrict σ H).map (α_ X Y Z).hom =
      (α_ ((subgroupRestrict σ H).obj X) ((subgroupRestrict σ H).obj Y)
        ((subgroupRestrict σ H).obj Z)).hom ≫
        (subgroupRestrict σ H).obj X ◁ subgroupRestrictTensorHom σ H Y Z ≫
        subgroupRestrictTensorHom σ H X (Y ⊗ Z) := by
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  have (g : Additive G) : PreservesFiniteCoproducts (tensorRight (Z.obj.obj g)) := inferInstance
  have (g : Additive G) : PreservesFiniteCoproducts (tensorLeft (X.obj.obj g)) := inferInstance
  have (g : Additive H) : PreservesFiniteCoproducts
      (tensorRight (((subgroupRestrict σ H).obj Z).obj g)) := inferInstance
  have (g : Additive H) : PreservesFiniteCoproducts
      (tensorLeft (((subgroupRestrict σ H).obj X).obj g)) := inferInstance
  let := X.obj.hasFiniteSupport.hasGoodTensor₁₂Tensor Y.obj.hasFiniteSupport Z.obj.obj
  let := Y.obj.hasFiniteSupport.hasGoodTensorTensor₂₃ Z.obj.hasFiniteSupport X.obj.obj
  let := ((subgroupRestrict σ H).obj X).hasFiniteSupport.hasGoodTensor₁₂Tensor
    ((subgroupRestrict σ H).obj Y).hasFiniteSupport ((subgroupRestrict σ H).obj Z).obj
  let := ((subgroupRestrict σ H).obj Y).hasFiniteSupport.hasGoodTensorTensor₂₃
    ((subgroupRestrict σ H).obj Z).hasFiniteSupport ((subgroupRestrict σ H).obj X).obj
  change CategoryTheory.GradedObject.Monoidal.tensorHom
      (subgroupRestrictTensorHom σ H X Y).hom (𝟙 ((subgroupRestrict σ H).obj Z).obj) n ≫
      (subgroupRestrictTensorHom σ H (X ⊗ Y) Z).hom n ≫
      (twistedAssociator σ.ω X.obj.obj Y.obj.obj Z.obj.obj).hom (H.subtype.toAdditive n) =
    (twistedAssociator (σ.comap H.subtype.toAdditive).ω
      ((subgroupRestrict σ H).obj X).obj ((subgroupRestrict σ H).obj Y).obj
      ((subgroupRestrict σ H).obj Z).obj).hom n ≫
      CategoryTheory.GradedObject.Monoidal.tensorHom (𝟙 ((subgroupRestrict σ H).obj X).obj)
        (subgroupRestrictTensorHom σ H Y Z).hom n ≫
      (subgroupRestrictTensorHom σ H X (Y ⊗ Z)).hom n
  refine tensorObj₃'_ext _ _ fun i j k h ↦ ?_
  erw [ιTensorObj₃'_subgroupRestrictTensorHom_assoc,
    ιTensorObj₃'_twistedAssociator_hom, ιTensorObj₃'_twistedAssociator_hom_assoc,
    Linear.smul_comp, Category.assoc, ιTensorObj₃_subgroupRestrictTensorHom]
  simp only [GradedObject.AbelianCocycle.comap_toTwistingCocycle,
    GradedObject.TwistingCocycle.comap_ω]
  rfl

/-- The unit comparison in each degree is transport between the two unit modules. -/
@[simp]
theorem subgroupRestrictUnitIso_hom_hom (H : Subgroup G) (n : Additive H) :
    (subgroupRestrictUnitIso σ H).hom.hom n =
      (eqToHom (by
        change CategoryTheory.GradedObject.Monoidal.tensorUnit n =
          CategoryTheory.GradedObject.Monoidal.tensorUnit (H.subtype.toAdditive n)
        simp [CategoryTheory.GradedObject.Monoidal.tensorUnit,
          CategoryTheory.GradedObject.single]) :
        (𝟙_ (VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle)).obj n ⟶
          (𝟙_ (VecTwisted k G σ.toTwistingCocycle)).obj (H.subtype.toAdditive n)) := rfl

/-- The unit and tensor comparisons preserve the left unitor. -/
theorem subgroupRestrictTensorHom_left_unitality (H : Subgroup G)
    (X : (supported σ H).FullSubcategory) :
    (λ_ ((subgroupRestrict σ H).obj X)).hom =
      (subgroupRestrictUnitIso σ H).hom ▷ (subgroupRestrict σ H).obj X ≫
        subgroupRestrictTensorHom σ H (𝟙_ _) X ≫ (subgroupRestrict σ H).map (λ_ X).hom := by
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  have (M : ModuleCat.{u} k) : PreservesColimit (Functor.empty.{0} (ModuleCat.{u} k))
      ((curriedTensor (ModuleCat.{u} k)).flip.obj M) := inferInstance
  change (CategoryTheory.GradedObject.Monoidal.leftUnitor
      ((subgroupRestrict σ H).obj X).obj).hom n =
    CategoryTheory.GradedObject.Monoidal.tensorHom (subgroupRestrictUnitIso σ H).hom.hom
      (𝟙 ((subgroupRestrict σ H).obj X).obj) n ≫
      (subgroupRestrictTensorHom σ H (𝟙_ _) X).hom n ≫
      (CategoryTheory.GradedObject.Monoidal.leftUnitor X.obj.obj).hom (H.subtype.toAdditive n)
  refine tensorObj_ext _ _ fun i j h ↦ ?_
  by_cases hi : i = 0
  · subst i
    obtain rfl : j = n := by simpa using h
    erw [ι_tensorHom_assoc, subgroupRestrictUnitIso_hom_hom σ H 0, tensorHom_id]
    erw [ι_subgroupRestrictTensorHom_assoc σ H
      (𝟙_ (supported σ H).FullSubcategory) X 0 j j (zero_add j)]
    erw [ιTensorObj_leftUnitor_hom, ιTensorObj_leftUnitor_hom,
      ← comp_whiskerRight_assoc, eqToHom_comp_tensorUnit₀_hom]
    rfl
  · exact ((isInitialTensorUnitApply (C := ModuleCat.{u} k) i hi).isInitialObj
      ((curriedTensor (ModuleCat.{u} k)).flip.obj
        (((subgroupRestrict σ H).obj X).obj j))).hom_ext _ _

/-- The unit and tensor comparisons preserve the right unitor. -/
theorem subgroupRestrictTensorHom_right_unitality (H : Subgroup G)
    (X : (supported σ H).FullSubcategory) :
    (ρ_ ((subgroupRestrict σ H).obj X)).hom =
      (subgroupRestrict σ H).obj X ◁ (subgroupRestrictUnitIso σ H).hom ≫
        subgroupRestrictTensorHom σ H X (𝟙_ _) ≫ (subgroupRestrict σ H).map (ρ_ X).hom := by
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  have (M : ModuleCat.{u} k) : PreservesColimit (Functor.empty.{0} (ModuleCat.{u} k))
      ((curriedTensor (ModuleCat.{u} k)).obj M) := inferInstance
  change (CategoryTheory.GradedObject.Monoidal.rightUnitor
      ((subgroupRestrict σ H).obj X).obj).hom n =
    CategoryTheory.GradedObject.Monoidal.tensorHom (𝟙 ((subgroupRestrict σ H).obj X).obj)
      (subgroupRestrictUnitIso σ H).hom.hom n ≫
      (subgroupRestrictTensorHom σ H X (𝟙_ _)).hom n ≫
      (CategoryTheory.GradedObject.Monoidal.rightUnitor X.obj.obj).hom (H.subtype.toAdditive n)
  refine tensorObj_ext _ _ fun i j h ↦ ?_
  by_cases hj : j = 0
  · subst j
    obtain rfl : i = n := by simpa using h
    erw [ι_tensorHom_assoc, subgroupRestrictUnitIso_hom_hom σ H 0, id_tensorHom]
    erw [ι_subgroupRestrictTensorHom_assoc σ H
      X (𝟙_ (supported σ H).FullSubcategory) i 0 i (add_zero i)]
    erw [ιTensorObj_rightUnitor_hom, ιTensorObj_rightUnitor_hom,
      ← whiskerLeft_comp_assoc, eqToHom_comp_tensorUnit₀_hom]
    rfl
  · exact ((isInitialTensorUnitApply (C := ModuleCat.{u} k) j hj).isInitialObj
      ((curriedTensor (ModuleCat.{u} k)).obj (((subgroupRestrict σ H).obj X).obj i))).hom_ext _ _

/-- Degreewise restriction is strong monoidal, with the explicit unit and tensor
comparisons and all coherence proved above. -/
instance subgroupRestrictMonoidal (H : Subgroup G) : (subgroupRestrict σ H).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := subgroupRestrictUnitIso σ H
    μIso := subgroupRestrictTensorIso σ H
    μIso_hom_natural_left f Z := subgroupRestrictTensorHom_natural_left σ H f Z
    μIso_hom_natural_right Z f := subgroupRestrictTensorHom_natural_right σ H Z f
    associativity := subgroupRestrictTensorHom_associativity σ H
    left_unitality := subgroupRestrictTensorHom_left_unitality σ H
    right_unitality := subgroupRestrictTensorHom_right_unitality σ H }

/-- Restriction is braided for the original and pulled-back cocycle braidings. -/
@[instance_reducible]
def subgroupRestrictBraided (H : Subgroup G) :
    letI := braidedCategory (σ.comap H.subtype.toAdditive)
    letI := supportedBraidedCategory σ H
    (subgroupRestrict σ H).Braided :=
  letI := braidedCategory (σ.comap H.subtype.toAdditive)
  letI := supportedBraidedCategory σ H
  { braided X Y := (subgroupRestrictTensorHom_braided σ H X Y).symm }

/-- The inverse of the explicit subgroup equivalence is the strong monoidal
restriction functor. -/
instance subgroupEquivalenceInverseMonoidal (H : Subgroup G) :
    (subgroupEquivalence σ H).inverse.Monoidal :=
  inferInstanceAs (subgroupRestrict σ H).Monoidal

/-- Extension by zero carries the inverse monoidal structure of restriction. -/
instance subgroupEquivalenceFunctorMonoidal (H : Subgroup G) :
    (subgroupEquivalence σ H).functor.Monoidal :=
  (subgroupEquivalence σ H).symm.inverseMonoidal

/-- The subgroup equivalence has monoidal unit and counit natural isomorphisms. -/
instance subgroupEquivalenceIsMonoidal (H : Subgroup G) :
    (subgroupEquivalence σ H).IsMonoidal := by
  let : (subgroupEquivalence σ H).symm.IsMonoidal := inferInstance
  exact (subgroupEquivalence σ H).symm.isMonoidal_symm

/-- The zero-extension direction of the subgroup equivalence is braided, using
the native inverse-braiding construction for a monoidal equivalence. -/
@[instance_reducible]
def subgroupEquivalenceFunctorBraided (H : Subgroup G) :
    letI := braidedCategory (σ.comap H.subtype.toAdditive)
    letI := supportedBraidedCategory σ H
    (subgroupEquivalence σ H).functor.Braided :=
  letI := braidedCategory (σ.comap H.subtype.toAdditive)
  letI := supportedBraidedCategory σ H
  letI : (subgroupEquivalence σ H).symm.functor.Braided := subgroupRestrictBraided σ H
  (subgroupEquivalence σ H).symm.inverseBraided

/-- The restriction direction of the subgroup equivalence retains the original
braiding under the pulled-back abelian cocycle. -/
@[instance_reducible]
def subgroupEquivalenceInverseBraided (H : Subgroup G) :
    letI := braidedCategory (σ.comap H.subtype.toAdditive)
    letI := supportedBraidedCategory σ H
    (subgroupEquivalence σ H).inverse.Braided := subgroupRestrictBraided σ H

/-- The restriction tensorator is the explicit homogeneous inclusion comparison. -/
@[simp]
theorem subgroupRestrict_μ (H : Subgroup G) (X Y : (supported σ H).FullSubcategory) :
    Functor.LaxMonoidal.μ (subgroupRestrict σ H) X Y = subgroupRestrictTensorHom σ H X Y := rfl

/-- The inverse restriction tensorator is the explicit zero-summand projection. -/
@[simp]
theorem subgroupRestrict_δ (H : Subgroup G) (X Y : (supported σ H).FullSubcategory) :
    Functor.OplaxMonoidal.δ (subgroupRestrict σ H) X Y = subgroupRestrictTensorInv σ H X Y := rfl

/-- The restriction unit map is the degreewise unit comparison. -/
@[simp]
theorem subgroupRestrict_ε (H : Subgroup G) :
    Functor.LaxMonoidal.ε (subgroupRestrict σ H) = (subgroupRestrictUnitIso σ H).hom := rfl

/-- The inverse restriction unit map is the inverse degreewise comparison. -/
@[simp]
theorem subgroupRestrict_η (H : Subgroup G) :
    Functor.OplaxMonoidal.η (subgroupRestrict σ H) = (subgroupRestrictUnitIso σ H).inv := rfl

omit [DecidableEq G] in
/-- The actual equivalence unit includes each original subgroup component in its
fibre coproduct; it is the raw comparison, with no adjointification adjustment. -/
@[simp]
theorem subgroupEquivalence_unitIso_hom_hom (H : Subgroup G)
    (X : VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle) (h : Additive H) :
    ((subgroupEquivalence σ H).unitIso.hom.app X).hom h =
      X.obj.ιMapObj H.subtype.toAdditive h (H.subtype.toAdditive h) rfl := rfl

omit [DecidableEq G] in
/-- The actual equivalence unit inverse descends the fibre coproduct. -/
@[simp]
theorem subgroupEquivalence_unitIso_inv_hom (H : Subgroup G)
    (X : VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle) (h : Additive H) :
    ((subgroupEquivalence σ H).unitIso.inv.app X).hom h =
      (X.obj.mapObjIsoOfInjective H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) h).hom := rfl

omit [DecidableEq G] in
/-- The actual equivalence counit reads the supported component comparison. -/
@[simp]
theorem subgroupEquivalence_counitIso_hom_hom (H : Subgroup G)
    (X : (supported σ H).FullSubcategory) (g : Additive G) :
    ((subgroupEquivalence σ H).counitIso.hom.app X).hom.hom g =
      (subgroupRestrictExtendComponentIso σ H X g).hom := rfl

omit [DecidableEq G] in
/-- The actual equivalence counit inverse reads its inverse component comparison. -/
@[simp]
theorem subgroupEquivalence_counitIso_inv_hom (H : Subgroup G)
    (X : (supported σ H).FullSubcategory) (g : Additive G) :
    ((subgroupEquivalence σ H).counitIso.inv.app X).hom.hom g =
      (subgroupRestrictExtendComponentIso σ H X g).inv := rfl

/-- In an image degree the extension tensorator projects to the subgroup tensor
summands, descends each fibre, and includes the resulting subgroup component. -/
theorem subgroupEquivalence_μ_hom (H : Subgroup G)
    (X Y : VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle) (h : Additive H) :
    (Functor.LaxMonoidal.μ (subgroupEquivalence σ H).functor X Y).hom.hom
        (H.subtype.toAdditive h) =
      (subgroupRestrictTensorInv σ H ((subgroupExtend σ H).obj X)
        ((subgroupExtend σ H).obj Y)).hom h ≫
      CategoryTheory.GradedObject.Monoidal.tensorHom
        (fun j ↦ (X.obj.mapObjIsoOfInjective H.subtype.toAdditive
          (fun _ _ he ↦ Subtype.ext he) j).hom)
        (fun j ↦ (Y.obj.mapObjIsoOfInjective H.subtype.toAdditive
          (fun _ _ he ↦ Subtype.ext he) j).hom) h ≫
      (X ⊗ Y).obj.ιMapObj H.subtype.toAdditive h (H.subtype.toAdditive h) rfl := by
  let : (subgroupEquivalence σ H).symm.IsMonoidal := (subgroupEquivalence σ H).isMonoidal_symm
  have hm := (subgroupEquivalence σ H).symm.functor_map_μ_inverse_comp_counitIso_hom_app_tensor X Y
  have hi := congr(($hm).hom h)
  change (Functor.LaxMonoidal.μ (subgroupEquivalence σ H).functor X Y).hom.hom
      (H.subtype.toAdditive h) ≫
      ((X ⊗ Y).obj.mapObjIsoOfInjective H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) h).hom =
    (subgroupRestrictTensorInv σ H ((subgroupExtend σ H).obj X)
        ((subgroupExtend σ H).obj Y)).hom h ≫
      CategoryTheory.GradedObject.Monoidal.tensorHom
        (fun j ↦ (X.obj.mapObjIsoOfInjective H.subtype.toAdditive
          (fun _ _ he ↦ Subtype.ext he) j).hom)
        (fun j ↦ (Y.obj.mapObjIsoOfInjective H.subtype.toAdditive
          (fun _ _ he ↦ Subtype.ext he) j).hom) h at hi
  exact (Iso.eq_comp_inv ((X ⊗ Y).obj.mapObjIsoOfInjective H.subtype.toAdditive
    (fun _ _ he ↦ Subtype.ext he) h)).2 hi

/-- In every image degree the extension unit map is the inverse restriction unit
comparison followed by the inclusion of the subgroup unit component. -/
theorem subgroupEquivalence_ε_hom (H : Subgroup G) (h : Additive H) :
    (Functor.LaxMonoidal.ε (subgroupEquivalence σ H).functor).hom.hom
        (H.subtype.toAdditive h) =
      (subgroupRestrictUnitIso σ H).inv.hom h ≫
      (𝟙_ (VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle)).obj.ιMapObj
        H.subtype.toAdditive h (H.subtype.toAdditive h) rfl := by
  let : (subgroupEquivalence σ H).symm.IsMonoidal := (subgroupEquivalence σ H).isMonoidal_symm
  have hm := (subgroupEquivalence σ H).symm.functor_map_ε_inverse_comp_counitIso_hom_app
  have hi := congr(($hm).hom h)
  change (Functor.LaxMonoidal.ε (subgroupEquivalence σ H).functor).hom.hom
      (H.subtype.toAdditive h) ≫
      ((𝟙_ (VecTwisted k H
        (σ.comap H.subtype.toAdditive).toTwistingCocycle)).obj.mapObjIsoOfInjective
        H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) h).hom =
      (subgroupRestrictUnitIso σ H).inv.hom h at hi
  exact (Iso.eq_comp_inv ((𝟙_ (VecTwisted k H
    (σ.comap H.subtype.toAdditive).toTwistingCocycle)).obj.mapObjIsoOfInjective H.subtype.toAdditive
    (fun _ _ he ↦ Subtype.ext he) h)).2 hi

/-- The inverse extension tensorator includes both subgroup fibres, then uses
restriction's homogeneous tensor inclusion. This is the inverse of the actual
strong monoidal tensorator, not an independently chosen comparison. -/
theorem subgroupEquivalence_δ_hom (H : Subgroup G)
    (X Y : VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle) (h : Additive H) :
    (Functor.OplaxMonoidal.δ (subgroupEquivalence σ H).functor X Y).hom.hom
        (H.subtype.toAdditive h) =
      ((X ⊗ Y).obj.mapObjIsoOfInjective H.subtype.toAdditive
        (fun _ _ he ↦ Subtype.ext he) h).hom ≫
      CategoryTheory.GradedObject.Monoidal.tensorHom
        (fun j ↦ X.obj.ιMapObj H.subtype.toAdditive j (H.subtype.toAdditive j) rfl)
        (fun j ↦ Y.obj.ιMapObj H.subtype.toAdditive j (H.subtype.toAdditive j) rfl) h ≫
      (subgroupRestrictTensorHom σ H ((subgroupExtend σ H).obj X)
        ((subgroupExtend σ H).obj Y)).hom h := by
  let A := (CategoryTheory.GradedObject.eval (H.subtype.toAdditive h)).mapIso
    ((forget σ.toTwistingCocycle).mapIso ((supported σ H).ι.mapIso
      (Functor.Monoidal.μIso (subgroupEquivalence σ H).functor X Y)))
  let B := (CategoryTheory.GradedObject.eval h).mapIso
      ((forget (σ.comap H.subtype.toAdditive).toTwistingCocycle).mapIso
        (subgroupRestrictTensorIso σ H ((subgroupExtend σ H).obj X)
          ((subgroupExtend σ H).obj Y)).symm) ≪≫
    (CategoryTheory.GradedObject.eval h).mapIso
      ((forget (σ.comap H.subtype.toAdditive).toTwistingCocycle).mapIso
        (tensorIso ((subgroupExtendRestrictIso σ H).app X)
          ((subgroupExtendRestrictIso σ H).app Y))) ≪≫
    ((X ⊗ Y).obj.mapObjIsoOfInjective H.subtype.toAdditive
      (fun _ _ he ↦ Subtype.ext he) h).symm
  have he : A = B := Iso.ext (subgroupEquivalence_μ_hom σ H X Y h)
  exact congrArg Iso.inv he

/-- The inverse extension unit map descends its fibre, then applies the
restriction unit comparison. -/
theorem subgroupEquivalence_η_hom (H : Subgroup G) (h : Additive H) :
    (Functor.OplaxMonoidal.η (subgroupEquivalence σ H).functor).hom.hom
        (H.subtype.toAdditive h) =
      ((𝟙_ (VecTwisted k H
        (σ.comap H.subtype.toAdditive).toTwistingCocycle)).obj.mapObjIsoOfInjective
        H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) h).hom ≫
      (subgroupRestrictUnitIso σ H).hom.hom h := by
  let A := (CategoryTheory.GradedObject.eval (H.subtype.toAdditive h)).mapIso
    ((forget σ.toTwistingCocycle).mapIso ((supported σ H).ι.mapIso
      (Functor.Monoidal.εIso (subgroupEquivalence σ H).functor)))
  let B := (CategoryTheory.GradedObject.eval h).mapIso
      ((forget (σ.comap H.subtype.toAdditive).toTwistingCocycle).mapIso
        (subgroupRestrictUnitIso σ H).symm) ≪≫
    ((𝟙_ (VecTwisted k H
        (σ.comap H.subtype.toAdditive).toTwistingCocycle)).obj.mapObjIsoOfInjective
      H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) h).symm
  have he : A = B := Iso.ext (subgroupEquivalence_ε_hom σ H h)
  exact congrArg Iso.inv he

end TauCeti.VecTwisted
