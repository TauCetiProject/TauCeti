/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Basic

/-!
# The stabilizer extension of an object under a categorical action

Let a group `G` act on a category `C`, and let `X` be an object of `C`. The pairs `(g, v)` of an
element `g` of `G` and an isomorphism `v : g ⊙ₗ X ≅ X` form a group, with the product

`(g, v) (h, w) = (g h, (g h) ⊙ₗ X ≅ g ⊙ₗ (h ⊙ₗ X) ≅ g ⊙ₗ X ≅ X)`

given by the associator of the action, `g ⊴ₗ w` and `v`. The projection to `G` has kernel `Aut X`
and its range is the stabilizer of the isomorphism class of `X`. This extension of the stabilizer
by `Aut X` measures whether `X` has an equivariant structure: the equivariant structures on `X`
are the homomorphic sections of the projection.

## Main definitions and results

* `TauCeti.StabilizerPair H X`: the monoid of pairs, for the action of a monoid `H`. It is a group
  when `H` is a group.
* `TauCeti.StabilizerPair.proj` and `TauCeti.StabilizerPair.inl`: the projection to `H` and the
  inclusion of `Aut X`, with `TauCeti.StabilizerPair.range_inl`.
* `TauCeti.StabilizerPair.sectionEquiv`: the homomorphic sections of the projection are the
  equivariant objects with underlying object `X`, for the action of a monoid.
* `TauCeti.StabilizerPair.stabilizerExtension`: the extension of the stabilizer of `X` by `Aut X`,
  for the action of a group.
* `TauCeti.StabilizerPair.groupExtension`: the extension of `G` by `Aut X`, when `g ⊙ₗ X ≅ X` for
  every `g` in the group `G`.
* `TauCeti.StabilizerPair.splittingEquiv`: the splittings of `groupExtension` are the equivariant
  objects with underlying object `X`.
* `TauCeti.StabilizerPair.isConj_iff_nonempty_iso`: two splittings are conjugate under `Aut X`
  exactly when their equivariant objects are isomorphic.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), Remark 4.15.8 and Proposition 4.15.9.
-/

public section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction

/-- For an action of a monoid `H` on a category and an object `X`, a pair of an element `c` of `H`
and an isomorphism `c ⊙ₗ X ≅ X`. -/
structure StabilizerPair (H : Type*) [Monoid H] {C : Type*} [Category* C]
    [MonoidalLeftAction (Discrete H) C] (X : C) where
  /-- The element of the acting monoid. -/
  elt : Discrete H
  /-- The isomorphism of the twist of the object by the element with the object. -/
  iso : elt ⊙ₗ X ≅ X

namespace StabilizerPair

section Monoid

variable {H : Type*} [Monoid H] {C : Type*} [Category* C] [MonoidalLeftAction (Discrete H) C]
  {X : C}

/-- Two pairs are equal when a morphism between their elements identifies their isomorphisms. -/
lemma ext_of_hom {x y : StabilizerPair H X} (f : x.elt ⟶ y.elt)
    (h : f ⊵ₗ X ≫ y.iso.hom = x.iso.hom) : x = y := by
  obtain ⟨c, v⟩ := x
  obtain ⟨d, w⟩ := y
  obtain rfl : c = d := obj_ext_of_isDiscrete f
  obtain rfl : w = v := Iso.ext (by simpa [Subsingleton.elim f (𝟙 c)] using h)
  rfl

/-- The product of `(c, v)` and `(d, w)` is `c ⊗ d` with the composite of the associator, `c ⊴ₗ w`
and `v`. -/
instance : Mul (StabilizerPair H X) where
  mul x y := ⟨x.elt ⊗ y.elt, αₗ x.elt y.elt X ≪≫ (actionLeft C x.elt).mapIso y.iso ≪≫ x.iso⟩

/-- The unit is the unit of `H` with the unitor of the action. -/
instance : One (StabilizerPair H X) where
  one := ⟨𝟙_ _, λₗ X⟩

@[simp]
lemma mul_elt (x y : StabilizerPair H X) : (x * y).elt = x.elt ⊗ y.elt := rfl

@[simp]
lemma mul_iso_hom (x y : StabilizerPair H X) :
    (x * y).iso.hom = (αₗ x.elt y.elt X).hom ≫ x.elt ⊴ₗ y.iso.hom ≫ x.iso.hom := rfl

@[simp]
lemma mul_iso_inv (x y : StabilizerPair H X) :
    (x * y).iso.inv = x.iso.inv ≫ x.elt ⊴ₗ y.iso.inv ≫ (αₗ x.elt y.elt X).inv := by
  exact Category.assoc _ _ _


@[simp]
lemma one_elt : (1 : StabilizerPair H X).elt = 𝟙_ _ := rfl

@[simp]
lemma one_iso : (1 : StabilizerPair H X).iso = λₗ X := rfl

instance : Monoid (StabilizerPair H X) where
  mul_assoc x y z := ext_of_hom (α_ x.elt y.elt z.elt).hom (by simp [-Discrete.monoidal_associator])
  one_mul x := ext_of_hom (λ_ x.elt).hom (by simp [-Discrete.monoidal_leftUnitor])
  mul_one x := ext_of_hom (ρ_ x.elt).hom (by simp [-Discrete.monoidal_rightUnitor])

variable (H X) in
/-- The projection of a pair to its element of `H`. -/
def proj : StabilizerPair H X →* H where
  toFun x := x.elt.as
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma proj_apply (x : StabilizerPair H X) : proj H X x = x.elt.as := (rfl)

/-- The elements in the range of the projection are those whose twist of `X` is isomorphic to
`X`. -/
lemma exists_proj_eq_iff {h : H} : (∃ x, proj H X x = h) ↔ Nonempty (Discrete.mk h ⊙ₗ X ≅ X) :=
  ⟨by rintro ⟨x, rfl⟩; exact ⟨x.iso⟩, fun ⟨v⟩ ↦ ⟨⟨⟨h⟩, v⟩, by simp⟩⟩

variable (H X) in
/-- The inclusion of the automorphisms of `X`, as the pairs over the unit of `H`. -/
def inl : Aut X →* StabilizerPair H X where
  toFun a := ⟨𝟙_ _, λₗ X ≪≫ a.asIso⟩
  map_one' := congrArg (StabilizerPair.mk (𝟙_ (Discrete H))) (Iso.trans_refl _)
  map_mul' a b := (ext_of_hom (λ_ (𝟙_ (Discrete H))).hom
    (by simp [-Discrete.monoidal_leftUnitor])).symm

@[simp]
lemma inl_apply (a : Aut X) : inl H X a = ⟨𝟙_ _, λₗ X ≪≫ a.asIso⟩ := (rfl)

/-- Multiplication by an automorphism `a` of `X` on the left composes the isomorphism with `a`. -/
lemma inl_mul (a : Aut X) (x : StabilizerPair H X) : inl H X a * x = ⟨x.elt, x.iso ≪≫ a.asIso⟩ := by
  rw [inl_apply]
  exact ext_of_hom (λ_ x.elt).hom (by simp [-Discrete.monoidal_leftUnitor])

/-- Multiplication by an automorphism `a` of `X` on the right composes the isomorphism with the
twist of `a`. -/
lemma mul_inl (x : StabilizerPair H X) (a : Aut X) :
    x * inl H X a = ⟨x.elt, asIso (x.elt ⊴ₗ a.asIso.hom) ≪≫ x.iso⟩ := by
  rw [inl_apply]
  exact ext_of_hom (ρ_ x.elt).hom (by simp [-Discrete.monoidal_rightUnitor])

/-- An automorphism `a` of `X` conjugates the pair `(c, v)` to `(c, w)` exactly when it intertwines
the isomorphisms `v` and `w`. -/
lemma inl_mul_mk_eq_iff (a : Aut X) {c : Discrete H} (v w : c ⊙ₗ X ≅ X) :
    inl H X a * ⟨c, v⟩ = ⟨c, w⟩ * inl H X a ↔ c ⊴ₗ a.asIso.hom ≫ w.hom = v.hom ≫ a.asIso.hom := by
  rw [inl_mul, mul_inl, StabilizerPair.mk.injEq, eq_self, true_and, heq_eq_eq, Iso.ext_iff]
  simp [eq_comm]

variable (H X) in
/-- The inclusion of the automorphisms of `X` is injective. -/
lemma inl_injective : Function.Injective (inl H X) := fun a b h ↦ by
  simpa [Aut.ext_iff, Iso.ext_iff] using h

/-- A pair lies over the unit of `H` exactly when it comes from an automorphism of `X`. -/
lemma mem_range_inl_iff {x : StabilizerPair H X} : x ∈ Set.range (inl H X) ↔ proj H X x = 1 := by
  refine ⟨by rintro ⟨a, rfl⟩; simp, fun h ↦ ?_⟩
  obtain ⟨⟨c⟩, v⟩ := x
  obtain rfl : c = 1 := by simpa using h
  exact ⟨.of ((λₗ X).symm ≪≫ v), by rw [inl_apply]; exact ext_of_hom (𝟙 _) (by simp)⟩

/-- The isomorphism of a pair `x`, read at an element `c` equal to that of `x`. -/
def isoAt (x : StabilizerPair H X) {c : Discrete H} (h : x.elt = c) : c ⊙ₗ X ≅ X :=
  h ▸ x.iso

@[simp]
lemma isoAt_rfl (x : StabilizerPair H X) : x.isoAt rfl = x.iso := (rfl)

@[simp]
lemma mk_isoAt (x : StabilizerPair H X) {c : Discrete H} (h : x.elt = c) :
    ⟨c, x.isoAt h⟩ = x := by
  subst h
  rfl

/-- The value of a section of the projection at `c` lies over `c`. -/
lemma elt_eq_of_proj_comp_eq_id {s : H →* StabilizerPair H X} (hs : (proj H X).comp s = .id H)
    (c : Discrete H) : (s c.as).elt = c :=
  Discrete.ext (by simpa using DFunLike.congr_fun hs c.as)

/-- A homomorphic section of the projection equips `X` with an equivariant structure. -/
@[expose, simps obj]
def toEquivariantObject (s : H →* StabilizerPair H X) (hs : (proj H X).comp s = .id H) :
    EquivariantObject H C where
  obj := X
  iso c := (s c.as).isoAt (elt_eq_of_proj_comp_eq_id hs c)
  iso_tensor c c' := by
    -- Both sides are the isomorphism of the pair `s (c c') = s c * s c'`.
    have hc := elt_eq_of_proj_comp_eq_id hs
    have h : (⟨c ⊗ c', (s (c ⊗ c').as).isoAt (hc _)⟩ : StabilizerPair H X) =
        ⟨c, (s c.as).isoAt (hc c)⟩ * ⟨c', (s c'.as).isoAt (hc c')⟩ := by
      simp only [mk_isoAt, Discrete.monoidal_tensorObj_as, map_mul]
    exact congrArg Iso.hom (eq_of_heq (StabilizerPair.mk.inj h).2)

/-- The pair of `c` and the isomorphism of `toEquivariantObject s hs` at `c` is the value of the
section `s`. -/
@[simp]
lemma mk_toEquivariantObject_iso (s : H →* StabilizerPair H X)
    (hs : (proj H X).comp s = .id H) (c : Discrete H) :
    (⟨c, (toEquivariantObject s hs).iso c⟩ : StabilizerPair H X) = s c.as :=
  mk_isoAt _ _

/-- The isomorphism at `c` is the one supplied by the section. -/
lemma toEquivariantObject_iso (s : H →* StabilizerPair H X)
    (hs : (proj H X).comp s = .id H) (c : Discrete H) :
    (toEquivariantObject s hs).iso c = (s c.as).isoAt (elt_eq_of_proj_comp_eq_id hs c) := (rfl)

/-- The section of the projection given by the isomorphisms of an equivariant object. -/
def ofEquivariantObject (Y : EquivariantObject H C) : H →* StabilizerPair H Y.obj where
  toFun h := ⟨⟨h⟩, Y.iso ⟨h⟩⟩
  map_one' := congrArg (StabilizerPair.mk (𝟙_ (Discrete H))) Y.iso_unit
  map_mul' g h := congrArg (StabilizerPair.mk (Discrete.mk g ⊗ Discrete.mk h))
    (Iso.ext (Y.iso_tensor ⟨g⟩ ⟨h⟩))

@[simp]
lemma ofEquivariantObject_apply (Y : EquivariantObject H C) (h : H) :
    ofEquivariantObject Y h = ⟨⟨h⟩, Y.iso ⟨h⟩⟩ := (rfl)

@[simp]
lemma proj_comp_ofEquivariantObject (Y : EquivariantObject H C) :
    (proj H Y.obj).comp (ofEquivariantObject Y) = .id H := by
  ext
  simp

variable (H X) in
/-- The homomorphic sections of the projection `StabilizerPair H X →* H` are the equivariant
objects with underlying object `X`. -/
def sectionEquiv : {s : H →* StabilizerPair H X // (proj H X).comp s = .id H} ≃
    {Y : EquivariantObject H C // Y.obj = X} where
  toFun s := ⟨toEquivariantObject s.val s.property, rfl⟩
  invFun Y := Y.property ▸ ⟨ofEquivariantObject Y.val, proj_comp_ofEquivariantObject Y.val⟩
  left_inv s := Subtype.ext <| MonoidHom.ext fun h ↦ mk_toEquivariantObject_iso s.val s.property ⟨h⟩
  right_inv := by
    rintro ⟨Y, rfl⟩
    rfl

@[simp]
lemma sectionEquiv_apply_coe
    (s : {s : H →* StabilizerPair H X // (proj H X).comp s = .id H}) :
    (sectionEquiv H X s).val = toEquivariantObject s.val s.property := (rfl)

@[simp]
lemma sectionEquiv_symm_apply_coe (Y : EquivariantObject H C) :
    ((sectionEquiv H Y.obj).symm ⟨Y, rfl⟩).val = ofEquivariantObject Y := (rfl)

/-- The equivariant objects of two sections are isomorphic exactly when an automorphism of `X`
conjugates one section to the other. -/
lemma nonempty_toEquivariantObject_iso_iff {s t : H →* StabilizerPair H X}
    (hs : (proj H X).comp s = .id H) (ht : (proj H X).comp t = .id H) :
    Nonempty (toEquivariantObject s hs ≅ toEquivariantObject t ht) ↔
      ∃ a : Aut X, ∀ h, inl H X a * s h = t h * inl H X a := by
  have key (a : Aut X) (c : Discrete H) : inl H X a * s c.as = t c.as * inl H X a ↔
      c ⊴ₗ a.asIso.hom ≫ ((toEquivariantObject t ht).iso c).hom =
        ((toEquivariantObject s hs).iso c).hom ≫ a.asIso.hom := by
    rw [← mk_toEquivariantObject_iso s hs, ← mk_toEquivariantObject_iso t ht]
    exact inl_mul_mk_eq_iff a _ _
  refine ⟨fun ⟨e⟩ ↦ ⟨.of ((EquivariantObject.forget H C).mapIso e), fun h ↦ ?_⟩,
    fun ⟨a, ha⟩ ↦ ⟨EquivariantObject.isoMk a.asIso fun c ↦ (key a c).1 (ha c.as)⟩⟩
  exact (key _ ⟨h⟩).2 (e.hom.comm ⟨h⟩)

/-- The projection is surjective exactly when every element of `H` twists `X` to an isomorphic
object. -/
lemma proj_surjective_iff :
    Function.Surjective (proj H X) ↔ ∀ g : H, Nonempty (Discrete.mk g ⊙ₗ X ≅ X) :=
  forall_congr' fun _ ↦ exists_proj_eq_iff

end Monoid

section Group

variable {G : Type*} [Group G] {C : Type*} [Category* C] [MonoidalLeftAction (Discrete G) C]
  {X : C}

/-- The inverse of `(g, v)` is `g⁻¹` with the composite
`g⁻¹ ⊙ₗ X ≅ g⁻¹ ⊙ₗ (g ⊙ₗ X) ≅ (g⁻¹ g) ⊙ₗ X ≅ X`. -/
instance : Inv (StabilizerPair G X) where
  inv x := ⟨⟨x.elt.as⁻¹⟩, (actionLeft C _).mapIso x.iso.symm ≪≫ (αₗ _ x.elt X).symm ≪≫
    (actionRight (C := Discrete G) X).mapIso
      (Discrete.eqToIso (inv_mul_cancel x.elt.as) : _ ⊗ x.elt ≅ 𝟙_ _) ≪≫ λₗ X⟩

@[simp]
lemma inv_elt (x : StabilizerPair G X) : x⁻¹.elt = ⟨x.elt.as⁻¹⟩ := rfl

@[simp]
lemma inv_iso_hom (x : StabilizerPair G X) :
    x⁻¹.iso.hom = Discrete.mk x.elt.as⁻¹ ⊴ₗ x.iso.inv ≫ (αₗ ⟨x.elt.as⁻¹⟩ x.elt X).inv ≫
      (Discrete.eqToHom (inv_mul_cancel x.elt.as) : ⟨x.elt.as⁻¹⟩ ⊗ x.elt ⟶ 𝟙_ _) ⊵ₗ X ≫
        (λₗ X).hom := rfl

@[simp]
lemma inv_iso_inv (x : StabilizerPair G X) :
    x⁻¹.iso.inv = (λₗ X).inv ≫
      (Discrete.eqToIso (inv_mul_cancel x.elt.as) : ⟨x.elt.as⁻¹⟩ ⊗ x.elt ≅ 𝟙_ _).inv ⊵ₗ X ≫
      (αₗ ⟨x.elt.as⁻¹⟩ x.elt X).hom ≫ Discrete.mk x.elt.as⁻¹ ⊴ₗ x.iso.hom := by
  exact (Category.assoc (_ ≫ _) _ _).trans (Category.assoc _ _ _)



instance : Group (StabilizerPair G X) where
  inv_mul_cancel x := ext_of_hom
    (Discrete.eqToHom (inv_mul_cancel x.elt.as) : x⁻¹.elt ⊗ x.elt ⟶ 𝟙_ _) (by simp)

variable (G X) in
/-- The image of the inclusion of `Aut X` is the kernel of the projection. -/
lemma range_inl : (inl G X).range = (proj G X).ker := by
  ext x
  exact mem_range_inl_iff

variable (G X) in
/-- The extension of the stabilizer of the isomorphism class of `X`, which is the range of the
projection, by the automorphism group of `X`. -/
def stabilizerExtension : GroupExtension (Aut X) (StabilizerPair G X) (proj G X).range where
  inl := inl G X
  rightHom := (proj G X).rangeRestrict
  inl_injective := inl_injective G X
  range_inl_eq_ker_rightHom := by rw [range_inl, MonoidHom.ker_rangeRestrict]
  rightHom_surjective := (proj G X).rangeRestrict_surjective

@[simp]
lemma stabilizerExtension_inl : (stabilizerExtension G X).inl = inl G X := (rfl)

@[simp]
lemma stabilizerExtension_rightHom :
    (stabilizerExtension G X).rightHom = (proj G X).rangeRestrict := (rfl)

/-- When every element of `G` twists `X` to an isomorphic object, the pairs form an extension of
`G` by the automorphism group of `X`. -/
def groupExtension (hX : ∀ g : G, Nonempty (Discrete.mk g ⊙ₗ X ≅ X)) :
    GroupExtension (Aut X) (StabilizerPair G X) G where
  inl := inl G X
  rightHom := proj G X
  inl_injective := inl_injective G X
  range_inl_eq_ker_rightHom := range_inl G X
  rightHom_surjective := proj_surjective_iff.2 hX

variable (hX : ∀ g : G, Nonempty (Discrete.mk g ⊙ₗ X ≅ X))

@[simp]
lemma groupExtension_inl : (groupExtension hX).inl = inl G X := (rfl)

@[simp]
lemma groupExtension_rightHom : (groupExtension hX).rightHom = proj G X := (rfl)

/-- The splittings of the extension of `G` by `Aut X` are the equivariant objects with underlying
object `X`. -/
def splittingEquiv :
    (groupExtension hX).Splitting ≃ {Y : EquivariantObject G C // Y.obj = X} :=
  .trans
    { toFun s := ⟨s, by rw [← groupExtension_rightHom hX, s.rightHom_comp_splitting]⟩
      invFun s := ⟨s.val, by
        rw [groupExtension_rightHom]
        exact DFunLike.congr_fun s.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (sectionEquiv G X)

/-- The equivariant object of a splitting is that of the underlying homomorphic section. -/
@[simp]
lemma splittingEquiv_apply_coe (s : (groupExtension hX).Splitting) :
    (splittingEquiv hX s).val = toEquivariantObject (s : G →* StabilizerPair G X)
      (by rw [← groupExtension_rightHom hX, s.rightHom_comp_splitting]) := (rfl)

/-- The splitting of an equivariant object `Y` with underlying object `X` consists of the
isomorphisms of `Y`. -/
@[simp]
lemma splittingEquiv_symm_apply (Y : EquivariantObject G C)
    (hY : ∀ g : G, Nonempty (Discrete.mk g ⊙ₗ Y.obj ≅ Y.obj)) (g : G) :
    (splittingEquiv hY).symm ⟨Y, rfl⟩ g = ⟨⟨g⟩, Y.iso ⟨g⟩⟩ := (rfl)

/-- Two splittings are conjugate under `Aut X` exactly when their equivariant objects are
isomorphic. -/
theorem isConj_iff_nonempty_iso (s t : (groupExtension hX).Splitting) :
    (groupExtension hX).IsConj s t ↔
      Nonempty ((splittingEquiv hX s).val ≅ (splittingEquiv hX t).val) := by
  rw [splittingEquiv_apply_coe, splittingEquiv_apply_coe,
    (Iso.nonempty_iso_symm _ _), nonempty_toEquivariantObject_iso_iff]
  simp only [GroupExtension.IsConj, funext_iff, eq_mul_inv_iff_mul_eq, groupExtension_inl,
    MonoidHom.coe_ofClass, eq_comm]

end Group

end StabilizerPair

end TauCeti
