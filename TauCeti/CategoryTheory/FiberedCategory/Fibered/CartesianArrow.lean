/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.InGroupoids

/-!
# The category of arrows with a property and cartesian squares

Let `P` be a property of morphisms of a category `C`. The morphisms `Y ⟶ S` of `C` with property
`P`, thought of as families over a varying base `S`, are the objects of a category
`P.CartesianArrow` whose morphisms `(Y' ⟶ S') ⟶ (Y ⟶ S)` are the cartesian squares

```
  Y' ⟶ Y
  |     |
  v     v
  S' ⟶ S
```

The functor `CartesianArrow.forget P : P.CartesianArrow ⥤ C` remembers the base. Every morphism of
`P.CartesianArrow` is strongly cartesian over its morphism of bases, by the universal property of
the fibre product. If `C` has pullbacks and `P` is stable under base change, then every morphism
`T ⟶ S` lifts to the base change of a given family over `S`, so `P.CartesianArrow` is a category
fibred in groupoids over `C`. Its fibre over `S` is the groupoid of morphisms `Y ⟶ S` with property
`P` and their isomorphisms over `S`.

This is the category underlying a moduli problem whose objects over `S` are the morphisms to `S`
with a given property, such as the families of varieties of a given kind.

## Main declarations

* `CategoryTheory.MorphismProperty.CartesianArrow`: the category of arrows with property `P` and
  cartesian squares.
* `CategoryTheory.MorphismProperty.CartesianArrow.forget`: the functor to the base.
* `CategoryTheory.MorphismProperty.CartesianArrow.isStronglyCartesian`: every morphism is strongly
  cartesian.
* `CategoryTheory.MorphismProperty.CartesianArrow.baseChange`: the base change of an arrow along a
  morphism to its base, functorial by `CartesianArrow.baseChangeMap`.
* `CategoryTheory.MorphismProperty.CartesianArrow.isFiberedInGroupoids_forget`: the category is
  fibred in groupoids.
* `CategoryTheory.MorphismProperty.CartesianArrow.homOverIdEquivIsoOver`: morphisms over the
  identity of `S` are isomorphisms over `S`.
-/

public section

universe v u

namespace CategoryTheory.MorphismProperty

open Limits

variable {C : Type u} [Category.{v} C]

/-- An arrow `hom : total ⟶ base` with property `P`, as an object of the category whose morphisms
are the cartesian squares: a family with property `P` over a varying base. -/
structure CartesianArrow (P : MorphismProperty C) where
  /-- The base of the family. -/
  base : C
  /-- The total space of the family. -/
  total : C
  /-- The structure morphism of the family. -/
  hom : total ⟶ base
  /-- The structure morphism has property `P`. -/
  prop : P hom

namespace CartesianArrow

variable {P : MorphismProperty C}

/-- A morphism from `Y' ⟶ S'` to `Y ⟶ S` in `P.CartesianArrow`: a morphism of bases `S' ⟶ S` and a
morphism of total spaces `Y' ⟶ Y` forming a cartesian square. It exhibits the source as the base
change of the target along the morphism of bases. -/
@[ext]
structure Hom (X Y : P.CartesianArrow) where
  /-- The morphism of bases. -/
  base : X.base ⟶ Y.base
  /-- The morphism of total spaces. -/
  total : X.total ⟶ Y.total
  /-- The square formed by the two morphisms and the structure morphisms is cartesian. -/
  isPullback : IsPullback total X.hom Y.hom base

/-- The category of arrows with property `P`, whose morphisms are the cartesian squares. -/
instance category : Category.{v} P.CartesianArrow where
  Hom := Hom
  id X := ⟨𝟙 X.base, 𝟙 X.total, .of_horiz_isIso ⟨by simp⟩⟩
  comp f g := ⟨f.base ≫ g.base, f.total ≫ g.total, f.isPullback.paste_horiz g.isPullback⟩
  id_comp f := Hom.ext (Category.id_comp f.base) (Category.id_comp f.total)
  comp_id f := Hom.ext (Category.comp_id f.base) (Category.comp_id f.total)
  assoc f g h := Hom.ext (Category.assoc f.base g.base h.base)
    (Category.assoc f.total g.total h.total)

variable {X Y Z : P.CartesianArrow}

@[ext]
theorem hom_ext {φ ψ : X ⟶ Y} (hb : φ.base = ψ.base) (ht : φ.total = ψ.total) : φ = ψ :=
  Hom.ext hb ht

@[simp]
theorem id_base (X : P.CartesianArrow) : Hom.base (𝟙 X) = 𝟙 X.base :=
  (rfl)

@[simp]
theorem id_total (X : P.CartesianArrow) : Hom.total (𝟙 X) = 𝟙 X.total :=
  (rfl)

@[simp]
theorem comp_base (φ : X ⟶ Y) (ψ : Y ⟶ Z) : (φ ≫ ψ).base = φ.base ≫ ψ.base :=
  (rfl)

@[simp]
theorem comp_total (φ : X ⟶ Y) (ψ : Y ⟶ Z) : (φ ≫ ψ).total = φ.total ≫ ψ.total :=
  (rfl)

/-- The morphism of total spaces of a morphism of `P.CartesianArrow` lies over its morphism of
bases. -/
@[reassoc (attr := simp)]
theorem w (φ : X ⟶ Y) : φ.total ≫ Y.hom = X.hom ≫ φ.base :=
  φ.isPullback.w

/-- **The cartesian factorisation.** Given `ψ : Y ⟶ Z` and `φ : X ⟶ Z` and a morphism of bases `h`
with `h ≫ ψ.base = φ.base`, this is the unique morphism `X ⟶ Y` over `h` whose composite with `ψ`
is `φ`. -/
noncomputable def lift (ψ : Y ⟶ Z) (φ : X ⟶ Z) (h : X.base ⟶ Y.base)
    (hh : h ≫ ψ.base = φ.base) : X ⟶ Y where
  base := h
  total := ψ.isPullback.lift φ.total (X.hom ≫ h) (by simp [hh])
  isPullback := .of_right (by simpa [hh] using φ.isPullback) (by simp) ψ.isPullback

section Lift

variable (ψ : Y ⟶ Z) (φ : X ⟶ Z) (h : X.base ⟶ Y.base) (hh : h ≫ ψ.base = φ.base)

@[simp]
theorem lift_base : (lift ψ φ h hh).base = h :=
  (rfl)

@[reassoc (attr := simp)]
theorem lift_comp : lift ψ φ h hh ≫ ψ = φ :=
  hom_ext hh (ψ.isPullback.lift_fst _ _ _)

/-- Uniqueness of the cartesian factorisation: two morphisms with the same morphism of bases and
the same composite with a morphism `ψ` are equal. -/
theorem hom_ext_of_comp {χ χ' : X ⟶ Y} (hψ : χ ≫ ψ = χ' ≫ ψ) (hb : χ.base = χ'.base) : χ = χ' :=
  hom_ext hb (ψ.isPullback.hom_ext congr(Hom.total $hψ) (by simp [hb]))

end Lift

variable (P) in
/-- The **forgetful functor** `P.CartesianArrow ⥤ C` sends an arrow to its codomain, the base of the
family. -/
@[expose, simps]
def forget : P.CartesianArrow ⥤ C where
  obj X := X.base
  map φ := φ.base

/-- A morphism of `P.CartesianArrow` lies over a morphism of `C` exactly when that morphism is its
morphism of bases. -/
@[simp]
theorem isHomLift_forget_iff {φ : X ⟶ Y} {h : (forget P).obj X ⟶ (forget P).obj Y} :
    (forget P).IsHomLift h φ ↔ φ.base = h := by
  refine ⟨fun _ ↦ (IsHomLift.eq_of_isHomLift (forget P) h φ).symm, fun hφ ↦ ?_⟩
  obtain rfl : (forget P).map φ = h := (forget_map P φ).trans hφ
  infer_instance

/-- **Every morphism of `P.CartesianArrow` is strongly cartesian**: it exhibits its source as a base
change of its target. -/
instance isStronglyCartesian {R S : C} (h : R ⟶ S) (φ : X ⟶ Y) [(forget P).IsHomLift h φ] :
    (forget P).IsStronglyCartesian h φ := by
  subst_hom_lift (forget P) h φ
  refine { universal_property' := fun {W} k χ _ ↦ ?_ }
  have hb : k ≫ φ.base = χ.base :=
    IsHomLift.eq_of_isHomLift (forget P) (k ≫ (forget P).map φ) χ
  refine ⟨lift φ χ k hb, ⟨isHomLift_forget_iff.2 (lift_base _ _ _ _), lift_comp _ _ _ _⟩, ?_⟩
  rintro ω ⟨hω, hωφ⟩
  exact hom_ext_of_comp φ (hωφ.trans (lift_comp _ _ _ _).symm) (isHomLift_forget_iff.1 hω)

/-- A morphism of `P.CartesianArrow` is an isomorphism exactly when its morphism of bases is. In
particular a morphism over the identity of its base is an isomorphism. -/
theorem isIso_iff_isIso_base (φ : X ⟶ Y) : IsIso φ ↔ IsIso φ.base := by
  refine ⟨fun _ ↦ Functor.map_isIso (forget P) φ, fun _ ↦ ?_⟩
  -- `(forget P).map φ` is `φ.base` by `forget_map`
  have : IsIso ((forget P).map φ) := ‹IsIso φ.base›
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso (forget P) ((forget P).map φ) φ

/-! ### Base change -/

section BaseChange

variable [HasPullbacks C] [P.IsStableUnderBaseChange]

/-- The **base change** of `X : P.CartesianArrow` along a morphism `h : T ⟶ X.base`. -/
@[expose, simps]
noncomputable def baseChange (X : P.CartesianArrow) {T : C} (h : T ⟶ X.base) :
    P.CartesianArrow where
  base := T
  total := pullback X.hom h
  hom := pullback.snd X.hom h
  prop := P.pullback_snd _ _ X.prop

/-- The morphism from the base change of `X` along `h` to `X`, lying over `h`. -/
noncomputable def baseChangeHom (X : P.CartesianArrow) {T : C} (h : T ⟶ X.base) :
    X.baseChange h ⟶ X where
  base := h
  total := pullback.fst X.hom h
  isPullback := .of_hasPullback X.hom h

@[simp]
theorem baseChangeHom_base (X : P.CartesianArrow) {T : C} (h : T ⟶ X.base) :
    (X.baseChangeHom h).base = h :=
  (rfl)

@[simp]
theorem baseChangeHom_total (X : P.CartesianArrow) {T : C} (h : T ⟶ X.base) :
    (X.baseChangeHom h).total = pullback.fst X.hom h :=
  (rfl)

/-- The morphism from the base change of `X` along `h` lies over `h`. -/
instance isHomLift_baseChangeHom (X : P.CartesianArrow) {T : C} (h : T ⟶ (forget P).obj X) :
    (forget P).IsHomLift h (X.baseChangeHom h) :=
  isHomLift_forget_iff.2 (X.baseChangeHom_base h)

/-- The morphism from the base change of `X` along `h'` to the base change of `X` along `h` attached
to a morphism `q : T' ⟶ T` with `q ≫ h = h'`: it lies over `q` and is compatible with the morphisms
to `X` (`baseChangeMap_comp_baseChangeHom`). -/
noncomputable def baseChangeMap (X : P.CartesianArrow) {T T' : C} (h : T ⟶ X.base)
    (h' : T' ⟶ X.base) (q : T' ⟶ T) (hq : q ≫ h = h') : X.baseChange h' ⟶ X.baseChange h :=
  lift (X.baseChangeHom h) (X.baseChangeHom h') q <| by
    rw [baseChangeHom_base, baseChangeHom_base]
    -- The bases of `X.baseChange h` and `X.baseChange h'` are `T` and `T'` by `baseChange_base`.
    exact hq

section BaseChangeMap

variable (X : P.CartesianArrow) {T T' T'' : C} (h : T ⟶ X.base) (h' : T' ⟶ X.base)
  (h'' : T'' ⟶ X.base) (q : T' ⟶ T) (hq : q ≫ h = h') (q' : T'' ⟶ T') (hq' : q' ≫ h' = h'')

@[simp]
theorem baseChangeMap_base : (X.baseChangeMap h h' q hq).base = q :=
  lift_base _ _ _ _

@[reassoc (attr := simp)]
theorem baseChangeMap_comp_baseChangeHom :
    X.baseChangeMap h h' q hq ≫ X.baseChangeHom h = X.baseChangeHom h' :=
  lift_comp _ _ _ _

/-- On total spaces, `baseChangeMap` is the morphism of fibre products `X ×_S T' ⟶ X ×_S T` induced
by `q`. -/
@[simp]
theorem baseChangeMap_total :
    (X.baseChangeMap h h' q hq).total =
      pullback.lift (pullback.fst X.hom h') (pullback.snd X.hom h' ≫ q)
        (by rw [Category.assoc, hq, pullback.condition]) := by
  have h₁ : (X.baseChangeMap h h' q hq).total ≫ (X.baseChangeHom h).total =
      (X.baseChangeHom h').total := by
    rw [← comp_total, baseChangeMap_comp_baseChangeHom]
  have h₂ : (X.baseChangeMap h h' q hq).total ≫ (X.baseChange h).hom =
      (X.baseChange h').hom ≫ q := by
    rw [w, baseChangeMap_base]
    -- The two composites with `q` are formed at `(X.baseChange h).base` and at `T`, which are equal
    -- by `baseChange_base`.
    rfl
  -- By `baseChangeHom_total` and `baseChange_hom`, `h₁` and `h₂` compute the composites with the
  -- projections `pullback.fst X.hom h` and `pullback.snd X.hom h`.
  exact pullback.hom_ext (h₁.trans (pullback.lift_fst _ _ _).symm)
    (h₂.trans (pullback.lift_snd _ _ _).symm)

@[simp]
theorem baseChangeMap_id : X.baseChangeMap h h (𝟙 T) (Category.id_comp h) = 𝟙 _ :=
  hom_ext_of_comp (X.baseChangeHom h) (by simp) <| by
    rw [baseChangeMap_base, id_base]
    -- The two sides are `𝟙 T` and `𝟙 (X.baseChange h).base`, equal by `baseChange_base`.
    rfl

@[reassoc (attr := simp)]
theorem baseChangeMap_comp :
    X.baseChangeMap h' h'' q' hq' ≫ X.baseChangeMap h h' q hq =
      X.baseChangeMap h h'' (q' ≫ q) (by rw [Category.assoc, hq, hq']) :=
  hom_ext_of_comp (X.baseChangeHom h) (by simp) <| by
    rw [comp_base, baseChangeMap_base, baseChangeMap_base, baseChangeMap_base]
    -- The two sides are `q' ≫ q`, composed at `(X.baseChange h').base` and at `T'`, which are equal
    -- by `baseChange_base`.
    rfl

end BaseChangeMap

/-- **`P.CartesianArrow` is a category fibred in groupoids** if `P` is stable under base change:
every morphism `T ⟶ S` has a lift with target a given arrow over `S`, namely its base change, and
every morphism is cartesian. -/
instance isFiberedInGroupoids_forget : (forget P).IsFiberedInGroupoids where
  exists_isCartesian' {X _} h := ⟨X.baseChange h, X.baseChangeHom h, inferInstance⟩
  isStronglyCartesian _ _ := inferInstance

end BaseChange

/-! ### Morphisms over an identity -/

/-- **Morphisms over the identity are isomorphisms over the base.** For two arrows `f₁ : Y₁ ⟶ S` and
`f₂ : Y₂ ⟶ S` with property `P`, the morphisms between them in `P.CartesianArrow` lying over the
identity of `S` are the isomorphisms `Y₁ ≅ Y₂` over `S`. Hence the fibre of
`CartesianArrow.forget P` over `S` is the groupoid of arrows to `S` with property `P` and
isomorphisms over `S`. -/
noncomputable def homOverIdEquivIsoOver {S Y₁ Y₂ : C} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} (h₁ : P f₁)
    (h₂ : P f₂) :
    {φ : CartesianArrow.mk S Y₁ f₁ h₁ ⟶ CartesianArrow.mk S Y₂ f₂ h₂ // φ.base = 𝟙 S} ≃
      (Over.mk f₁ ≅ Over.mk f₂) where
  toFun φ :=
    have : IsIso φ.val.base := by
      rw [φ.property]
      infer_instance
    have : IsIso φ.val.total := φ.val.isPullback.isIso_fst_of_isIso
    Over.isoMk (asIso φ.val.total) (by simpa [φ.property] using w φ.val)
  invFun e := ⟨⟨𝟙 S, e.hom.left, .of_horiz_isIso ⟨by simpa using Over.w e.hom⟩⟩, rfl⟩
  left_inv φ := Subtype.ext (hom_ext φ.property.symm rfl)
  right_inv e := by ext; rfl

section HomOverId

variable {S Y₁ Y₂ : C} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} (h₁ : P f₁) (h₂ : P f₂)

@[simp]
theorem homOverIdEquivIsoOver_apply_hom_left
    (φ : {φ : CartesianArrow.mk S Y₁ f₁ h₁ ⟶ CartesianArrow.mk S Y₂ f₂ h₂ // φ.base = 𝟙 S}) :
    (homOverIdEquivIsoOver h₁ h₂ φ).hom.left = φ.val.total :=
  (rfl)

@[simp]
theorem homOverIdEquivIsoOver_symm_apply_coe_base (e : Over.mk f₁ ≅ Over.mk f₂) :
    ((homOverIdEquivIsoOver h₁ h₂).symm e).val.base = 𝟙 S :=
  (rfl)

@[simp]
theorem homOverIdEquivIsoOver_symm_apply_coe_total (e : Over.mk f₁ ≅ Over.mk f₂) :
    ((homOverIdEquivIsoOver h₁ h₂).symm e).val.total = e.hom.left :=
  (rfl)

end HomOverId

end CartesianArrow

end CategoryTheory.MorphismProperty
