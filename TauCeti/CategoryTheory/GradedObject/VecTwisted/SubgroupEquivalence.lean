/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Centralizer.Basic
public import TauCeti.CategoryTheory.GradedObject.Twisted.AbelianCocycle.Comap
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

section Components

/-! The monoidal structure maps of a monoidal full subcategory of `VecTwisted` are, by definition,
those of `VecTwisted`. These private lemmas record the identifications used below, so that the
proofs rewrite through them rather than through definitional unfolding. -/

variable {k M : Type u} [CommRing k] [Monoid M] [DecidableEq M]
  {c : GradedObject.TwistingCocycle (Additive M) k}

/-- A homogeneous element of the unit in a nonzero degree vanishes; this is the zero-summand step
of the unitality laws. -/
private theorem eq_zero_of_tensorUnit_obj {i : Additive M} (hi : i ≠ 0)
    (r : (𝟙_ (VecTwisted k M c)).obj i) : r = 0 :=
  have := ModuleCat.isZero_iff_subsingleton.mp (isZero_tensorUnit_obj (c := c) hi)
  Subsingleton.elim r 0

variable {P : ObjectProperty (VecTwisted k M c)} [P.IsMonoidal]

private theorem fullSubcategory_whiskerRight_hom {X₁ X₂ : P.FullSubcategory} (f : X₁ ⟶ X₂)
    (Y : P.FullSubcategory) : (f ▷ Y).hom = f.hom ▷ Y.obj := rfl

private theorem fullSubcategory_whiskerLeft_hom (X : P.FullSubcategory)
    {Y₁ Y₂ : P.FullSubcategory} (f : Y₁ ⟶ Y₂) : (X ◁ f).hom = X.obj ◁ f.hom := rfl

private theorem fullSubcategory_leftUnitor_hom_hom (X : P.FullSubcategory) :
    (λ_ X).hom.hom = (λ_ X.obj).hom := rfl

private theorem fullSubcategory_rightUnitor_hom_hom (X : P.FullSubcategory) :
    (ρ_ X).hom.hom = (ρ_ X.obj).hom := rfl

end Components

section BraidedComponents

variable {k M : Type u} [CommRing k] [CommMonoid M] [DecidableEq M]

/-- The braiding given by an abelian cocycle acts on a tensor product of homogeneous elements by
the braiding scalar and the swap. -/
private theorem braiding_hom_hom_tmul (τ : GradedObject.AbelianCocycle (Additive M) k)
    (X Y : VecTwisted k M τ.toTwistingCocycle) {i j n : Additive M} (h : i + j = n)
    (x : X.obj i) (y : Y.obj j) :
    ((@BraidedCategory.braiding _ _ _ (braidedCategory τ) X Y).hom.hom n).hom (tmul X Y h x y) =
      (τ.c i j : k) • tmul Y X (by rw [add_comm, h]) y x := by
  have e := congr(($(ι_braiding_hom_hom X Y i j n h)).hom (x ⊗ₜ y))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply] at e
  rw [tmul_def]
  exact e.trans (congrArg _ (tmul_def _ _ _ _ _).symm)

end BraidedComponents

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

omit [DecidableEq G] in
/-- Restricting an extended object recovers it, degreewise by the canonical coproduct descent
and inclusion `CategoryTheory.GradedObject.mapObjIsoOfInjective`. -/
def subgroupExtendRestrictObjIso (H : Subgroup G)
    (X : VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle) :
    (subgroupRestrict σ H).obj ((subgroupExtend σ H).obj X) ≅ X :=
  ObjectProperty.isoMk _ (CategoryTheory.GradedObject.isoMk _ _ fun h ↦
    X.obj.mapObjIsoOfInjective H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) h)

omit [DecidableEq G] in
/-- The comparison `subgroupExtendRestrictObjIso` is coproduct descent in every degree. -/
theorem subgroupExtendRestrictObjIso_hom_hom (H : Subgroup G)
    (X : VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle) :
    (subgroupExtendRestrictObjIso σ H X).hom.hom = fun h ↦
      (X.obj.mapObjIsoOfInjective H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) h).hom := by
  rw [subgroupExtendRestrictObjIso]
  rfl

omit [DecidableEq G] in
/-- The inverse of `subgroupExtendRestrictObjIso` is the coproduct inclusion in every degree. -/
theorem subgroupExtendRestrictObjIso_inv_hom (H : Subgroup G)
    (X : VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle) :
    (subgroupExtendRestrictObjIso σ H X).inv.hom = fun h ↦
      (X.obj.mapObjIsoOfInjective H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) h).inv := by
  rw [subgroupExtendRestrictObjIso]
  rfl

omit [DecidableEq G] in
/-- Restricting an extended object recovers each subgroup component by the
canonical coproduct descent and inclusion. -/
@[expose]
def subgroupExtendRestrictIso (H : Subgroup G) :
    subgroupExtend σ H ⋙ subgroupRestrict σ H ≅ 𝟭 _ :=
  NatIso.ofComponents (subgroupExtendRestrictObjIso σ H)
    (fun {X Y} f ↦ by
      apply ObjectProperty.hom_ext
      apply CategoryTheory.GradedObject.hom_ext
      intro h
      simp only [Functor.comp_map, Functor.id_map, ObjectProperty.FullSubcategory.comp_hom,
        subgroupExtendRestrictObjIso_hom_hom]
      exact CategoryTheory.GradedObject.mapObjIsoOfInjective_naturality
        X.obj H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) f.hom h)

open Classical in
/-- In a subgroup degree the comparison is coproduct descent; outside the subgroup
both components are zero. -/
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

/-- Extension after restriction recovers a supported object, degreewise by the component
comparisons `subgroupRestrictExtendComponentIso`. -/
def subgroupRestrictExtendObjIso (H : Subgroup G) (X : (supported σ H).FullSubcategory) :
    (subgroupExtend σ H).obj ((subgroupRestrict σ H).obj X) ≅ X :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (CategoryTheory.GradedObject.isoMk _ _ (subgroupRestrictExtendComponentIso σ H X)))

omit [DecidableEq G] in
/-- The comparison `subgroupRestrictExtendObjIso` is the component comparison in every degree. -/
@[simp]
theorem subgroupRestrictExtendObjIso_hom_hom_hom (H : Subgroup G)
    (X : (supported σ H).FullSubcategory) (g : Additive G) :
    (subgroupRestrictExtendObjIso σ H X).hom.hom.hom g =
      (subgroupRestrictExtendComponentIso σ H X g).hom := by
  rw [subgroupRestrictExtendObjIso]
  rfl

omit [DecidableEq G] in
/-- The inverse of `subgroupRestrictExtendObjIso` is the inverse component comparison in every
degree. -/
@[simp]
theorem subgroupRestrictExtendObjIso_inv_hom_hom (H : Subgroup G)
    (X : (supported σ H).FullSubcategory) (g : Additive G) :
    (subgroupRestrictExtendObjIso σ H X).inv.hom.hom g =
      (subgroupRestrictExtendComponentIso σ H X g).inv := by
  rw [subgroupRestrictExtendObjIso]
  rfl

/-- Extension after restriction recovers every supported object, naturally on all
graded morphisms, including the zero components outside the subgroup. -/
@[expose]
def subgroupRestrictExtendIso (H : Subgroup G) :
    subgroupRestrict σ H ⋙ subgroupExtend σ H ≅ 𝟭 _ :=
  NatIso.ofComponents (subgroupRestrictExtendObjIso σ H)
    (fun {X Y} f ↦ by
      apply ObjectProperty.hom_ext
      apply ObjectProperty.hom_ext
      apply CategoryTheory.GradedObject.hom_ext
      intro g
      classical
      simp only [Functor.comp_map, Functor.id_map, ObjectProperty.FullSubcategory.comp_hom,
        TwistedGradedObject.comp_apply, subgroupRestrictExtendObjIso_hom_hom_hom,
        subgroupExtend_map_hom]
      by_cases hg : g.toMul ∈ H
      · rw [subgroupRestrictExtendComponentIso_of_mem σ H Y g hg,
          subgroupRestrictExtendComponentIso_of_mem σ H X g hg]
        exact CategoryTheory.GradedObject.mapObjIsoOfInjective_naturality
          ((subgroupRestrict σ H).obj X).obj H.subtype.toAdditive
          (fun _ _ he ↦ Subtype.ext he) ((subgroupRestrict σ H).map f).hom
          (.ofMul ⟨g.toMul, hg⟩)
      · exact (isZero_obj_of_not_mem σ
          ((subgroupExtend σ H).obj ((subgroupRestrict σ H).obj X)) g hg).eq_of_src _ _)

omit [DecidableEq G] in
/-- Extension by zero is faithful, being a left inverse of restriction up to isomorphism. -/
instance subgroupExtend_faithful (H : Subgroup G) : (subgroupExtend σ H).Faithful :=
  Functor.Faithful.of_comp_iso (subgroupExtendRestrictIso σ H)

/-- Restricting subgroup-supported objects loses no morphism information, since extension by zero
recovers every supported object. -/
instance subgroupRestrict_faithful (H : Subgroup G) : (subgroupRestrict σ H).Faithful :=
  Functor.Faithful.of_comp_iso (subgroupRestrictExtendIso σ H)

/-- Every morphism between restricted objects comes from the supported full subcategory. -/
instance subgroupRestrict_full (H : Subgroup G) : (subgroupRestrict σ H).Full :=
  Functor.Full.of_comp_faithful_iso (subgroupRestrictExtendIso σ H)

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
  simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.id_hom, TwistedGradedObject.comp_apply,
    TwistedGradedObject.id_apply, subgroupRestrict_map_hom, subgroupExtend_map_hom,
    NatIso.ofComponents_inv_app, NatIso.ofComponents_hom_app, subgroupExtendRestrictIso,
    subgroupRestrictExtendIso, subgroupExtendRestrictObjIso_inv_hom,
    subgroupRestrictExtendObjIso_hom_hom_hom]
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

/-- The forward tensor comparison includes every subgroup tensor summand in the
same summand of the ambient convolution tensor product. -/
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

/-- The forward tensor comparison sends a tensor product of homogeneous elements of subgroup
degrees to the same tensor product in the ambient convolution. -/
theorem subgroupRestrictTensorHom_hom_tmul (H : Subgroup G)
    (X Y : (supported σ H).FullSubcategory) {i j n : Additive H} (h : i + j = n)
    (x : ((subgroupRestrict σ H).obj X).obj i) (y : ((subgroupRestrict σ H).obj Y).obj j) :
    ((subgroupRestrictTensorHom σ H X Y).hom n).hom
        (tmul ((subgroupRestrict σ H).obj X) ((subgroupRestrict σ H).obj Y) h x y) =
      tmul X.obj Y.obj (by rw [← h, map_add]) x y := by
  rw [tmul_def]
  exact congr(($(ι_subgroupRestrictTensorHom σ H X Y i j n h)).hom (x ⊗ₜ y)).trans
    (tmul_def _ _ _ _ _).symm

/-- The inverse tensor comparison on each ambient summand whose degrees lie in the subgroup is
the corresponding subgroup summand inclusion. It is not a `simp` lemma: its left-hand side, with
the degrees `H.subtype.toAdditive i`, is not in `simp` normal form. -/
@[reassoc]
theorem ι_subgroupRestrictTensorInv (H : Subgroup G)
    (X Y : (supported σ H).FullSubcategory) (i j n : Additive H) (h : i + j = n) :
    ιTensorObj X.obj.obj Y.obj.obj (H.subtype.toAdditive i) (H.subtype.toAdditive j)
        (H.subtype.toAdditive n) (by rw [← h, map_add]) ≫
        (subgroupRestrictTensorInv σ H X Y).hom n =
      ιTensorObj ((subgroupRestrict σ H).obj X).obj ((subgroupRestrict σ H).obj Y).obj i j n h := by
  dsimp only [subgroupRestrictTensorInv, ObjectProperty.homMk]
  refine (ι_tensorObjDesc _ _ _ _).trans ?_
  -- Both conditions hold, and `Additive.ofMul ⟨↑(Additive.toMul i), _⟩` is `i` by eta.
  simp only [MonoidHom.coe_toAdditive, Subgroup.coe_subtype, Function.comp_apply, toMul_ofMul]
  simp only [i.toMul.property, j.toMul.property, ↓reduceDIte]
  rfl

/-- The tensor comparison followed by its inverse is the identity on every
subgroup tensor summand. -/
theorem subgroupRestrictTensorHom_comp_inv (H : Subgroup G)
    (X Y : (supported σ H).FullSubcategory) :
    subgroupRestrictTensorHom σ H X Y ≫ subgroupRestrictTensorInv σ H X Y = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  rw [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
    ObjectProperty.FullSubcategory.id_hom, TwistedGradedObject.id_apply]
  refine tensorObj_ext _ _ fun i j hij ↦ ?_
  rw [ι_subgroupRestrictTensorHom_assoc]
  exact (ι_subgroupRestrictTensorInv σ H X Y i j n hij).trans (Category.comp_id _).symm

/-- The inverse followed by the tensor comparison is the identity, including the
zero summands with a degree outside the subgroup. -/
theorem subgroupRestrictTensorInv_comp_hom (H : Subgroup G)
    (X Y : (supported σ H).FullSubcategory) :
    subgroupRestrictTensorInv σ H X Y ≫ subgroupRestrictTensorHom σ H X Y = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  rw [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
    ObjectProperty.FullSubcategory.id_hom, TwistedGradedObject.id_apply]
  refine tensorObj_ext _ _ fun a b hab ↦ ?_
  by_cases ha : a.toMul ∈ H
  · by_cases hb : b.toMul ∈ H
    · obtain ⟨i, rfl⟩ : ∃ i : Additive H, H.subtype.toAdditive i = a := ⟨.ofMul ⟨a.toMul, ha⟩, rfl⟩
      obtain ⟨j, rfl⟩ : ∃ j : Additive H, H.subtype.toAdditive j = b := ⟨.ofMul ⟨b.toMul, hb⟩, rfl⟩
      have hinj : Function.Injective H.subtype.toAdditive := fun _ _ he ↦ Subtype.ext he
      have h : i + j = n := hinj (by rw [map_add]; exact hab)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (subgroupRestrictTensorHom σ H X Y).hom n)
          (ι_subgroupRestrictTensorInv σ H X Y i j n h)).trans
        ((ι_subgroupRestrictTensorHom σ H X Y i j n h).trans (Category.comp_id _).symm))
    · exact ((tensorLeft (X.obj.obj a)).map_isZero
        (isZero_obj_of_not_mem σ Y b hb)).eq_of_src _ _
  · exact ((tensorRight (Y.obj.obj b)).map_isZero
      (isZero_obj_of_not_mem σ X a ha)).eq_of_src _ _

/-- The tensor comparison is an isomorphism with the explicit zero-summand inverse. -/
def subgroupRestrictTensorIso (H : Subgroup G) (X Y : (supported σ H).FullSubcategory) :
    (subgroupRestrict σ H).obj X ⊗ (subgroupRestrict σ H).obj Y ≅
      (subgroupRestrict σ H).obj (X ⊗ Y) where
  hom := subgroupRestrictTensorHom σ H X Y
  inv := subgroupRestrictTensorInv σ H X Y
  hom_inv_id := subgroupRestrictTensorHom_comp_inv σ H X Y
  inv_hom_id := subgroupRestrictTensorInv_comp_hom σ H X Y

/-- The forward map of the tensor comparison isomorphism. -/
@[simp]
theorem subgroupRestrictTensorIso_hom (H : Subgroup G) (X Y : (supported σ H).FullSubcategory) :
    (subgroupRestrictTensorIso σ H X Y).hom = subgroupRestrictTensorHom σ H X Y := by
  rw [subgroupRestrictTensorIso]

/-- The inverse map of the tensor comparison isomorphism. -/
@[simp]
theorem subgroupRestrictTensorIso_inv (H : Subgroup G) (X Y : (supported σ H).FullSubcategory) :
    (subgroupRestrictTensorIso σ H X Y).inv = subgroupRestrictTensorInv σ H X Y := by
  rw [subgroupRestrictTensorIso]

/-- The unit modules of the subgroup grading and of the ambient grading agree in every
subgroup degree: both are the ring in degree zero and zero elsewhere. -/
theorem tensorUnit_obj_subgroup (H : Subgroup G) (n : Additive H) :
    (𝟙_ (VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle)).obj n =
      (𝟙_ (VecTwisted k G σ.toTwistingCocycle)).obj (H.subtype.toAdditive n) := by
  simp only [ObjectProperty.tensorUnit_obj, TwistedGradedObject.tensorUnit_eq]
  simp [CategoryTheory.GradedObject.Monoidal.tensorUnit, CategoryTheory.GradedObject.single]

/-- The unit comparison identifies the degree-zero unit module and the zero
components in all other subgroup degrees. -/
def subgroupRestrictUnitIso (H : Subgroup G) :
    𝟙_ (VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle) ≅
      (subgroupRestrict σ H).obj (𝟙_ (supported σ H).FullSubcategory) :=
  ObjectProperty.isoMk _ (CategoryTheory.GradedObject.isoMk _ _ fun n ↦
    eqToIso (tensorUnit_obj_subgroup σ H n))

/-- The unit comparison in each degree is transport between the two unit modules. -/
@[simp]
theorem subgroupRestrictUnitIso_hom_hom (H : Subgroup G) (n : Additive H) :
    (subgroupRestrictUnitIso σ H).hom.hom n = eqToHom (tensorUnit_obj_subgroup σ H n) := by
  rw [subgroupRestrictUnitIso]
  rfl

/-- The inverse unit comparison in each degree is the reverse transport. -/
@[simp]
theorem subgroupRestrictUnitIso_inv_hom (H : Subgroup G) (n : Additive H) :
    (subgroupRestrictUnitIso σ H).inv.hom n = eqToHom (tensorUnit_obj_subgroup σ H n).symm := by
  rw [subgroupRestrictUnitIso]
  rfl

/-- The tensor comparison is natural in the left input on every graded morphism. -/
theorem subgroupRestrictTensorHom_natural_left (H : Subgroup G)
    {X Y : (supported σ H).FullSubcategory} (f : X ⟶ Y)
    (Z : (supported σ H).FullSubcategory) :
    (subgroupRestrict σ H).map f ▷ (subgroupRestrict σ H).obj Z ≫
        subgroupRestrictTensorHom σ H Y Z =
      subgroupRestrictTensorHom σ H X Z ≫ (subgroupRestrict σ H).map (f ▷ Z) := by
  apply tensor_hom_ext
  intro i j n h x z
  rw [comp_hom_hom_apply, comp_hom_hom_apply, whiskerRight_hom_tmul,
    subgroupRestrictTensorHom_hom_tmul, subgroupRestrictTensorHom_hom_tmul,
    subgroupRestrict_map_hom, subgroupRestrict_map_hom,
    fullSubcategory_whiskerRight_hom]
  exact (whiskerRight_hom_tmul f.hom Z.obj _ x z).symm

/-- The tensor comparison is natural in the right input on every graded morphism. -/
theorem subgroupRestrictTensorHom_natural_right (H : Subgroup G)
    {X Y : (supported σ H).FullSubcategory} (Z : (supported σ H).FullSubcategory)
    (f : X ⟶ Y) :
    (subgroupRestrict σ H).obj Z ◁ (subgroupRestrict σ H).map f ≫
        subgroupRestrictTensorHom σ H Z Y =
      subgroupRestrictTensorHom σ H Z X ≫ (subgroupRestrict σ H).map (Z ◁ f) := by
  apply tensor_hom_ext
  intro i j n h z x
  rw [comp_hom_hom_apply, comp_hom_hom_apply, whiskerLeft_hom_tmul,
    subgroupRestrictTensorHom_hom_tmul, subgroupRestrictTensorHom_hom_tmul,
    subgroupRestrict_map_hom, subgroupRestrict_map_hom,
    fullSubcategory_whiskerLeft_hom]
  exact (whiskerLeft_hom_tmul Z.obj f.hom _ z x).symm

/-- Restriction retains the actual cocycle braiding, through the homogeneous
tensor comparison, for every pair of supported objects. -/
theorem subgroupRestrictTensorHom_braided (H : Subgroup G)
    (X Y : (supported σ H).FullSubcategory) :
    (@BraidedCategory.braiding _ _ _ (braidedCategory (σ.comap H.subtype.toAdditive))
        ((subgroupRestrict σ H).obj X) ((subgroupRestrict σ H).obj Y)).hom ≫
      subgroupRestrictTensorHom σ H Y X =
    subgroupRestrictTensorHom σ H X Y ≫ (subgroupRestrict σ H).map
      (@BraidedCategory.braiding _ _ _ (supportedBraidedCategory σ H) X Y).hom := by
  apply tensor_hom_ext
  intro i j n h x y
  have hb : (@BraidedCategory.braiding _ _ _ (supportedBraidedCategory σ H) X Y).hom.hom =
      (@BraidedCategory.braiding _ _ _ (braidedCategory σ) X.obj Y.obj).hom :=
    -- The braiding of the supported full subcategory is the ambient braiding.
    rfl
  rw [comp_hom_hom_apply, comp_hom_hom_apply, braiding_hom_hom_tmul, map_smul,
    subgroupRestrictTensorHom_hom_tmul, subgroupRestrictTensorHom_hom_tmul,
    subgroupRestrict_map_hom, hb, GradedObject.AbelianCocycle.comap_c]
  exact (braiding_hom_hom_tmul σ X.obj Y.obj _ x y).symm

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
  apply tensor_hom_ext
  intro l m n hlm w z
  have hα : (α_ X Y Z).hom.hom = (α_ X.obj Y.obj Z.obj).hom :=
    -- The associator of the supported full subcategory is the ambient associator.
    rfl
  refine LinearMap.congr_fun (linearMap_ext_tmul
    (f := ((subgroupRestrictTensorHom σ H X Y ▷ (subgroupRestrict σ H).obj Z ≫
        subgroupRestrictTensorHom σ H (X ⊗ Y) Z ≫
        (subgroupRestrict σ H).map (α_ X Y Z).hom).hom n).hom ∘ₗ
      (tmul _ ((subgroupRestrict σ H).obj Z) hlm).flip z)
    (g := (((α_ ((subgroupRestrict σ H).obj X) ((subgroupRestrict σ H).obj Y)
        ((subgroupRestrict σ H).obj Z)).hom ≫
        (subgroupRestrict σ H).obj X ◁ subgroupRestrictTensorHom σ H Y Z ≫
        subgroupRestrictTensorHom σ H X (Y ⊗ Z)).hom n).hom ∘ₗ
      (tmul _ ((subgroupRestrict σ H).obj Z) hlm).flip z) fun i j hij x y ↦ ?_) w
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [comp_hom_hom_apply, comp_hom_hom_apply, whiskerRight_hom_tmul,
    subgroupRestrictTensorHom_hom_tmul, subgroupRestrictTensorHom_hom_tmul,
    subgroupRestrict_map_hom, hα, comp_hom_hom_apply, comp_hom_hom_apply,
    associator_hom_hom_tmul _ _ _ hij hlm rfl (by rw [← add_assoc, hij, hlm]), map_smul,
    whiskerLeft_hom_tmul, map_smul, subgroupRestrictTensorHom_hom_tmul,
    subgroupRestrictTensorHom_hom_tmul]
  refine (associator_hom_hom_tmul X.obj Y.obj Z.obj _ _ (map_add H.subtype.toAdditive j m).symm
    (by rw [← map_add, ← add_assoc, hij, hlm]) x y z).trans ?_
  simp only [GradedObject.AbelianCocycle.comap_toTwistingCocycle,
    GradedObject.TwistingCocycle.comap_ω]
  -- `(Y ⊗ Z).obj` is `Y.obj ⊗ Z.obj` (`ObjectProperty.tensorObj_obj`).
  rfl

/-- The unit comparison is compatible with the identifications `unitCoeff` of both units in
degree zero with the ring. This is the unit-summand step shared by both unitality laws. -/
private theorem unitCoeff_subgroupRestrictUnitIso_hom (H : Subgroup G)
    (r : (𝟙_ (VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle)).obj 0) :
    unitCoeff (c := σ.toTwistingCocycle) (((subgroupRestrictUnitIso σ H).hom.hom 0).hom r) =
      unitCoeff r := by
  rw [unitCoeff_apply]
  refine (unitCoeff_apply (c := σ.toTwistingCocycle) _).trans ?_
  rw [subgroupRestrictUnitIso_hom_hom]
  exact congr(($(CategoryTheory.GradedObject.Monoidal.eqToHom_comp_tensorUnit₀_hom
    (C := ModuleCat.{u} k) (tensorUnit_obj_subgroup σ H 0))).hom r)

/-- The unit and tensor comparisons preserve the left unitor. -/
theorem subgroupRestrictTensorHom_left_unitality (H : Subgroup G)
    (X : (supported σ H).FullSubcategory) :
    (λ_ ((subgroupRestrict σ H).obj X)).hom =
      (subgroupRestrictUnitIso σ H).hom ▷ (subgroupRestrict σ H).obj X ≫
        subgroupRestrictTensorHom σ H (𝟙_ _) X ≫ (subgroupRestrict σ H).map (λ_ X).hom := by
  apply tensor_hom_ext
  intro i j n h r x
  by_cases hi : i = 0
  · subst hi
    obtain rfl : j = n := by simpa using h
    rw [leftUnitor_hom_hom_tmul, comp_hom_hom_apply, comp_hom_hom_apply, whiskerRight_hom_tmul,
      subgroupRestrictTensorHom_hom_tmul, subgroupRestrict_map_hom,
      fullSubcategory_leftUnitor_hom_hom, ← unitCoeff_subgroupRestrictUnitIso_hom]
    exact (leftUnitor_hom_hom_tmul X.obj _ x).symm
  · rw [eq_zero_of_tensorUnit_obj hi r]
    simp only [map_zero, LinearMap.zero_apply]

/-- The unit and tensor comparisons preserve the right unitor. -/
theorem subgroupRestrictTensorHom_right_unitality (H : Subgroup G)
    (X : (supported σ H).FullSubcategory) :
    (ρ_ ((subgroupRestrict σ H).obj X)).hom =
      (subgroupRestrict σ H).obj X ◁ (subgroupRestrictUnitIso σ H).hom ≫
        subgroupRestrictTensorHom σ H X (𝟙_ _) ≫ (subgroupRestrict σ H).map (ρ_ X).hom := by
  apply tensor_hom_ext
  intro i j n h x r
  by_cases hj : j = 0
  · subst hj
    obtain rfl : i = n := by simpa using h
    rw [rightUnitor_hom_hom_tmul, comp_hom_hom_apply, comp_hom_hom_apply, whiskerLeft_hom_tmul,
      subgroupRestrictTensorHom_hom_tmul, subgroupRestrict_map_hom,
      fullSubcategory_rightUnitor_hom_hom, ← unitCoeff_subgroupRestrictUnitIso_hom]
    exact (rightUnitor_hom_hom_tmul X.obj x _).symm
  · rw [eq_zero_of_tensorUnit_obj hj r]
    simp only [map_zero]

/-- Degreewise restriction is strong monoidal, with the explicit unit and tensor
comparisons and all coherence proved above. -/
instance subgroupRestrictMonoidal (H : Subgroup G) : (subgroupRestrict σ H).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := subgroupRestrictUnitIso σ H
    μIso := subgroupRestrictTensorIso σ H
    μIso_hom_natural_left f Z := by
      simpa only [subgroupRestrictTensorIso_hom] using
        subgroupRestrictTensorHom_natural_left σ H f Z
    μIso_hom_natural_right Z f := by
      simpa only [subgroupRestrictTensorIso_hom] using
        subgroupRestrictTensorHom_natural_right σ H Z f
    associativity X Y Z := by
      simpa only [subgroupRestrictTensorIso_hom] using
        subgroupRestrictTensorHom_associativity σ H X Y Z
    left_unitality X := by
      simpa only [subgroupRestrictTensorIso_hom] using
        subgroupRestrictTensorHom_left_unitality σ H X
    right_unitality X := by
      simpa only [subgroupRestrictTensorIso_hom] using
        subgroupRestrictTensorHom_right_unitality σ H X }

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
    Functor.LaxMonoidal.μ (subgroupRestrict σ H) X Y = subgroupRestrictTensorHom σ H X Y :=
  subgroupRestrictTensorIso_hom σ H X Y

/-- The inverse restriction tensorator is the explicit zero-summand projection. -/
@[simp]
theorem subgroupRestrict_δ (H : Subgroup G) (X Y : (supported σ H).FullSubcategory) :
    Functor.OplaxMonoidal.δ (subgroupRestrict σ H) X Y = subgroupRestrictTensorInv σ H X Y :=
  subgroupRestrictTensorIso_inv σ H X Y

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
      X.obj.ιMapObj H.subtype.toAdditive h (H.subtype.toAdditive h) rfl :=
  (congrFun (subgroupExtendRestrictObjIso_inv_hom σ H X) h).trans
    (X.obj.mapObjIsoOfInjective_inv _ _ h)

omit [DecidableEq G] in
/-- The actual equivalence unit inverse descends the fibre coproduct. -/
@[simp]
theorem subgroupEquivalence_unitIso_inv_hom (H : Subgroup G)
    (X : VecTwisted k H (σ.comap H.subtype.toAdditive).toTwistingCocycle) (h : Additive H) :
    ((subgroupEquivalence σ H).unitIso.inv.app X).hom h =
      (X.obj.mapObjIsoOfInjective H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) h).hom :=
  congrFun (subgroupExtendRestrictObjIso_hom_hom σ H X) h

omit [DecidableEq G] in
/-- The actual equivalence counit reads the supported component comparison. -/
@[simp]
theorem subgroupEquivalence_counitIso_hom_hom (H : Subgroup G)
    (X : (supported σ H).FullSubcategory) (g : Additive G) :
    ((subgroupEquivalence σ H).counitIso.hom.app X).hom.hom g =
      (subgroupRestrictExtendComponentIso σ H X g).hom :=
  subgroupRestrictExtendObjIso_hom_hom_hom σ H X g

omit [DecidableEq G] in
/-- The actual equivalence counit inverse reads its inverse component comparison. -/
@[simp]
theorem subgroupEquivalence_counitIso_inv_hom (H : Subgroup G)
    (X : (supported σ H).FullSubcategory) (g : Additive G) :
    ((subgroupEquivalence σ H).counitIso.inv.app X).hom.hom g =
      (subgroupRestrictExtendComponentIso σ H X g).inv :=
  subgroupRestrictExtendObjIso_inv_hom_hom σ H X g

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
  -- Evaluate the compatibility of `μ` with the counit of the inverse equivalence in degree `h`;
  -- that counit component is the fibre descent `mapObjIsoOfInjective.hom`.
  have hm := (subgroupEquivalence σ H).symm.functor_map_μ_inverse_comp_counitIso_hom_app_tensor X Y
  have hi := congr(($hm).hom h)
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
  -- Evaluate the compatibility of `ε` with the counit of the inverse equivalence in degree `h`;
  -- that counit component is the fibre descent `mapObjIsoOfInjective.hom`.
  have hm := (subgroupEquivalence σ H).symm.functor_map_ε_inverse_comp_counitIso_hom_app
  have hi := congr(($hm).hom h)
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
  -- Evaluate the monoidal-equivalence compatibility of `δ` with the unit in degree `h`, and
  -- cancel the unit component, which is the fibre inclusion `mapObjIsoOfInjective.inv`.
  have hm := (subgroupEquivalence σ H).unitIso_hom_app_tensor_comp_inverse_map_δ_functor X Y
  exact (Iso.inv_comp_eq ((X ⊗ Y).obj.mapObjIsoOfInjective H.subtype.toAdditive
    (fun _ _ he ↦ Subtype.ext he) h)).1 congr(($hm).hom h)

/-- The inverse extension unit map descends its fibre, then applies the
restriction unit comparison. -/
theorem subgroupEquivalence_η_hom (H : Subgroup G) (h : Additive H) :
    (Functor.OplaxMonoidal.η (subgroupEquivalence σ H).functor).hom.hom
        (H.subtype.toAdditive h) =
      ((𝟙_ (VecTwisted k H
        (σ.comap H.subtype.toAdditive).toTwistingCocycle)).obj.mapObjIsoOfInjective
        H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) h).hom ≫
      (subgroupRestrictUnitIso σ H).hom.hom h := by
  -- Evaluate the monoidal-equivalence compatibility of `η` with the unit in degree `h`, and
  -- cancel the unit component, which is the fibre inclusion `mapObjIsoOfInjective.inv`.
  have hm := (subgroupEquivalence σ H).unitIso_hom_app_comp_inverse_map_η_functor
  exact (Iso.inv_comp_eq ((𝟙_ (VecTwisted k H
    (σ.comap H.subtype.toAdditive).toTwistingCocycle)).obj.mapObjIsoOfInjective
    H.subtype.toAdditive (fun _ _ he ↦ Subtype.ext he) h)).1 congr(($hm).hom h)

end TauCeti.VecTwisted
