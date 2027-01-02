/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Free.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.RetractHull
import TauCeti.CategoryTheory.Monoidal.Braided.TensorClosure
import TauCeti.CategoryTheory.Monoidal.Ext
import TauCeti.CategoryTheory.Monoidal.Free.ObjectProperty
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts.IdentityDecomposition
import TauCeti.CategoryTheory.Preadditive.IdentityDecomposition

/-!
# Braidings are determined on generators

Let `F` be a strong monoidal functor between braided monoidal categories, not assumed to be braided.
We say that `F` respects the braiding of `X` with `Y` if the tensorators `μ` of `F` intertwine the
braiding of `F.obj X` with `F.obj Y` and the image under `F` of the braiding of `X` with `Y`. For a
fixed object `X`, the objects `Y` with this property contain the unit and are closed under tensor
products and retracts, and, if the functor `F.obj X ⊗ F.obj -` is additive, under finite products.
The same holds in the first variable. So if `F` respects the braidings of the generating objects
with each other, then it respects the braiding of any two retracts of tensor words in the
generators, and, if these functors are additive, of any two retracts of finite biproducts of tensor
words.

For the identity functor and two braidings on the same category this says that a braiding is
determined by its values on pairs of generators.

## Main definitions

* `CategoryTheory.Functor.respectsBraidingRight` and
  `CategoryTheory.Functor.respectsBraidingLeft`: the objects whose braiding with a fixed object is
  respected by `F`.
* `CategoryTheory.Functor.Braided.ofGenerators` and
  `CategoryTheory.Functor.Braided.ofBiproductGenerators`: a strong monoidal functor is braided if it
  respects the braidings of generators. In the first one every object is a retract of a tensor word
  in the generators, in the second one of a finite biproduct of tensor words. Only these biproducts
  need to exist.

## Main results

* `CategoryTheory.Functor.Monoidal.μ_comp_map_braiding_hom_of_retract_projectObj`: the statement for
  retracts of tensor words.
* `CategoryTheory.Functor.Monoidal.μ_comp_map_braiding_hom_of_retract_biproduct_projectObj`: the
  statement for retracts of finite biproducts of tensor words, in the additive case.
* `CategoryTheory.Functor.Monoidal.μ_comp_map_braiding_hom_of_tensorPowRetractHull`: the statement
  for a retract of a finite biproduct of tensor powers of `V` and a retract of a finite biproduct of
  tensor powers of `W`.
* `CategoryTheory.BraidedCategory.braiding_eq_of_retract_projectObj`,
  `CategoryTheory.BraidedCategory.braiding_eq_of_retract_biproduct_projectObj` and
  `CategoryTheory.BraidedCategory.braiding_eq_of_tensorPowRetractHull`: the same for two braidings
  on one category.
* `CategoryTheory.BraidedCategory.ext_of_generators` and
  `CategoryTheory.BraidedCategory.ext_of_biproduct_generators`: two braidings are equal if they
  agree on generators.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal Limits

universe w w' v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D)

section LaxMonoidal

variable [F.LaxMonoidal]

/-- The objects `Y` for which `F` respects the braiding of `X` with `Y`: the tensorators `μ` of `F`
intertwine the braiding of `F.obj X` with `F.obj Y` and the image under `F` of the braiding of `X`
with `Y`. -/
def respectsBraidingRight (X : C) : ObjectProperty C :=
  fun Y ↦ μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X

/-- The objects `X` for which `F` respects the braiding of `X` with `Y`: the tensorators `μ` of `F`
intertwine the braiding of `F.obj X` with `F.obj Y` and the image under `F` of the braiding of `X`
with `Y`. -/
def respectsBraidingLeft (Y : C) : ObjectProperty C :=
  fun X ↦ F.respectsBraidingRight X Y

variable {F} {X Y Z : C}

theorem respectsBraidingRight_iff : F.respectsBraidingRight X Y ↔
    μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := Iff.rfl

theorem respectsBraidingLeft_iff_respectsBraidingRight :
    F.respectsBraidingLeft Y X ↔ F.respectsBraidingRight X Y := Iff.rfl

theorem respectsBraidingLeft_iff : F.respectsBraidingLeft Y X ↔
    μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := Iff.rfl

/-- If `F` respects the braiding of `X` with `Y`, then the two sides of the condition for `X` and
`Z` agree after composition with a morphism `Y ⟶ Z`. -/
private theorem respectsBraidingRight.whiskerLeft_comp (h : F.respectsBraidingRight X Y)
    (f : Y ⟶ Z) : F.obj X ◁ F.map f ≫ μ F X Z ≫ F.map (β_ X Z).hom =
      F.obj X ◁ F.map f ≫ (β_ (F.obj X) (F.obj Z)).hom ≫ μ F Z X := by
  rw [respectsBraidingRight_iff] at h
  rw [μ_natural_right_assoc, ← F.map_comp, braiding_naturality_right, F.map_comp, reassoc_of% h,
    ← μ_natural_left, braiding_naturality_right_assoc]

/-- If `F` respects the braiding of `X` with `Y`, then the two sides of the condition for `Z` and
`Y` agree after composition with a morphism `X ⟶ Z`. -/
private theorem respectsBraidingLeft.whiskerRight_comp (h : F.respectsBraidingLeft Y X)
    (f : X ⟶ Z) : F.map f ▷ F.obj Y ≫ μ F Z Y ≫ F.map (β_ Z Y).hom =
      F.map f ▷ F.obj Y ≫ (β_ (F.obj Z) (F.obj Y)).hom ≫ μ F Y Z := by
  rw [respectsBraidingLeft_iff] at h
  rw [μ_natural_left_assoc, ← F.map_comp, braiding_naturality_left, F.map_comp, reassoc_of% h,
    ← μ_natural_right, braiding_naturality_left_assoc]

variable (F X Y)

instance : (F.respectsBraidingRight X).IsStableUnderRetracts where
  of_retract r h := by
    have := congr(F.obj X ◁ F.map r.i ≫ $(h.whiskerLeft_comp r.r))
    simpa only [← MonoidalCategory.whiskerLeft_comp_assoc, ← F.map_comp, r.retract, F.map_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, ← respectsBraidingRight_iff] using this

instance : (F.respectsBraidingLeft Y).IsStableUnderRetracts where
  of_retract r h := by
    have := congr(F.map r.i ▷ F.obj Y ≫ $(h.whiskerRight_comp r.r))
    simpa only [← comp_whiskerRight_assoc, ← F.map_comp, r.retract, F.map_id, id_whiskerRight,
      Category.id_comp, ← respectsBraidingLeft_iff] using this

section Preadditive

variable [Preadditive C] [Preadditive D]

/-- Let the functor `F.obj X ⊗ F.obj -` be additive. If the identity of `Y` is a finite sum
`∑ j, p j ≫ i j` of morphisms factoring through objects `Z j` whose braidings with `X` are respected
by `F`, then so is the braiding of `X` with `Y`. -/
theorem respectsBraidingRight_of_sum_comp_eq_id [(F ⋙ tensorLeft (F.obj X)).Additive] {J : Type*}
    [Fintype J] {Z : J → C} (p : ∀ j, Y ⟶ Z j) (i : ∀ j, Z j ⟶ Y)
    (hpi : ∑ j, p j ≫ i j = 𝟙 Y) (h : ∀ j, F.respectsBraidingRight X (Z j)) :
    F.respectsBraidingRight X Y :=
  respectsBraidingRight_iff.mpr <| (F ⋙ tensorLeft (F.obj X)).hom_ext_of_sum_comp_eq_id hpi
    fun j ↦ by simpa only [Functor.comp_map, curriedTensor_obj_map] using
      (h j).whiskerLeft_comp (i j)

/-- Let the functor `F.obj - ⊗ F.obj Y` be additive. If the identity of `X` is a finite sum
`∑ j, p j ≫ i j` of morphisms factoring through objects `Z j` whose braidings with `Y` are respected
by `F`, then so is the braiding of `X` with `Y`. -/
theorem respectsBraidingLeft_of_sum_comp_eq_id [(F ⋙ tensorRight (F.obj Y)).Additive] {J : Type*}
    [Fintype J] {Z : J → C} (p : ∀ j, X ⟶ Z j) (i : ∀ j, Z j ⟶ X)
    (hpi : ∑ j, p j ≫ i j = 𝟙 X) (h : ∀ j, F.respectsBraidingLeft Y (Z j)) :
    F.respectsBraidingLeft Y X :=
  respectsBraidingLeft_iff.mpr <| (F ⋙ tensorRight (F.obj Y)).hom_ext_of_sum_comp_eq_id hpi
    fun j ↦ by simpa only [Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app] using
      (h j).whiskerRight_comp (i j)

instance [(F ⋙ tensorLeft (F.obj X)).Additive] :
    (F.respectsBraidingRight X).IsClosedUnderFiniteProducts :=
  ObjectProperty.isClosedUnderFiniteProducts_of_sum_comp_eq_id _ fun _ _ _ _ ↦
    respectsBraidingRight_of_sum_comp_eq_id F X _

instance [(F ⋙ tensorRight (F.obj Y)).Additive] :
    (F.respectsBraidingLeft Y).IsClosedUnderFiniteProducts :=
  ObjectProperty.isClosedUnderFiniteProducts_of_sum_comp_eq_id _ fun _ _ _ _ ↦
    respectsBraidingLeft_of_sum_comp_eq_id F _ Y

end Preadditive

end LaxMonoidal

section Monoidal

variable [F.Monoidal]

instance (X : C) : (F.respectsBraidingRight X).IsMonoidal where
  prop_unit := respectsBraidingRight_iff.mpr
    (Monoidal.μ_comp_map_braiding_tensorUnit_right_hom F X)
  prop_tensor _ _ hY hZ := respectsBraidingRight_iff.mpr <|
    Monoidal.μ_comp_map_braiding_tensor_right_hom (respectsBraidingRight_iff.mp hY)
      (respectsBraidingRight_iff.mp hZ)

instance (Y : C) : (F.respectsBraidingLeft Y).IsMonoidal where
  prop_unit := respectsBraidingLeft_iff.mpr
    (Monoidal.μ_comp_map_braiding_tensorUnit_left_hom F Y)
  prop_tensor _ _ hX hY := respectsBraidingLeft_iff.mpr <|
    Monoidal.μ_comp_map_braiding_tensor_left_hom (respectsBraidingLeft_iff.mp hX)
      (respectsBraidingLeft_iff.mp hY)

end Monoidal

namespace Monoidal

variable {F} [F.Monoidal] {A : Type w} {B : Type w'} {V : A → C} {W : B → C} {X Y : C}

/-- **A strong monoidal functor which respects the braidings of generators respects the braidings of
retracts of tensor words.** Let `F` respect the braidings of `V a` with `W b` for all `a` and `b`.
Then `F` respects the braiding of `X` with `Y` if `X` is a retract of a tensor word in the objects
`V a` and `Y` is a retract of a tensor word in the objects `W b`. Tensor words have any
parenthesization, and the empty word is the unit. -/
theorem μ_comp_map_braiding_hom_of_retract_projectObj
    (h : ∀ a b, μ F (V a) (W b) ≫ F.map (β_ (V a) (W b)).hom =
      (β_ (F.obj (V a)) (F.obj (W b))).hom ≫ μ F (W b) (V a))
    {S : FreeMonoidalCategory A} {T : FreeMonoidalCategory B}
    (r : Retract X (FreeMonoidalCategory.projectObj V S))
    (s : Retract Y (FreeMonoidalCategory.projectObj W T)) :
    μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
  refine respectsBraidingLeft_iff.mp <| ObjectProperty.prop_of_retract _ r <|
    ObjectProperty.prop_projectObj _ (fun a ↦ ?_) S
  refine respectsBraidingLeft_iff_respectsBraidingRight.mpr <| ObjectProperty.prop_of_retract _ s <|
    ObjectProperty.prop_projectObj _ (fun b ↦ ?_) T
  exact respectsBraidingRight_iff.mpr (h a b)

/-- **The version with finite biproducts.** Let the functors `F.obj (V a) ⊗ F.obj -` and
`F.obj - ⊗ F.obj Y` be additive, as they are if `F` and the tensor product of its target are. Let
`F` respect the braidings of `V a` with `W b` for all `a` and `b`. Then `F` respects the braiding of
`X` with `Y` if `X` is a retract of a finite biproduct of tensor words in the objects `V a` and `Y`
is a retract of a finite biproduct of tensor words in the objects `W b`.

`μ_comp_map_braiding_hom_of_retract_projectObj` is not a special case, since it needs no preadditive
structures. -/
theorem μ_comp_map_braiding_hom_of_retract_biproduct_projectObj [Preadditive C] [Preadditive D]
    [∀ a, (F ⋙ tensorLeft (F.obj (V a))).Additive] [(F ⋙ tensorRight (F.obj Y)).Additive]
    (h : ∀ a b, μ F (V a) (W b) ≫ F.map (β_ (V a) (W b)).hom =
      (β_ (F.obj (V a)) (F.obj (W b))).hom ≫ μ F (W b) (V a))
    {J K : Type*} [Finite J] [Finite K] {S : J → FreeMonoidalCategory A}
    {T : K → FreeMonoidalCategory B}
    [HasBiproduct fun j ↦ FreeMonoidalCategory.projectObj V (S j)]
    [HasBiproduct fun k ↦ FreeMonoidalCategory.projectObj W (T k)]
    (r : Retract X (⨁ fun j ↦ FreeMonoidalCategory.projectObj V (S j)))
    (s : Retract Y (⨁ fun k ↦ FreeMonoidalCategory.projectObj W (T k))) :
    μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
  refine respectsBraidingLeft_iff.mp <| ObjectProperty.prop_of_retract _ r <|
    ObjectProperty.prop_of_isLimit_fan _ (biproduct.isLimit _) fun j ↦
      ObjectProperty.prop_projectObj _ (fun a ↦ ?_) (S j)
  refine respectsBraidingLeft_iff_respectsBraidingRight.mpr <| ObjectProperty.prop_of_retract _ s <|
    ObjectProperty.prop_of_isLimit_fan _ (biproduct.isLimit _) fun k ↦
      ObjectProperty.prop_projectObj _ (fun b ↦ ?_) (T k)
  exact respectsBraidingRight_iff.mpr (h a b)

/-- Let the functors `F.obj V ⊗ F.obj -` and `F.obj - ⊗ F.obj Y` be additive. If `F` respects the
braiding of `V` with `W`, then it respects the braiding of `X` with `Y` for every retract `X` of a
finite biproduct of tensor powers of `V` and every retract `Y` of a finite biproduct of tensor
powers of `W`. For tensor words in several generators see
`μ_comp_map_braiding_hom_of_retract_biproduct_projectObj`. -/
theorem μ_comp_map_braiding_hom_of_tensorPowRetractHull [Preadditive C] [HasFiniteBiproducts C]
    [Preadditive D] {V W : C} [(F ⋙ tensorLeft (F.obj V)).Additive]
    [(F ⋙ tensorRight (F.obj Y)).Additive]
    (h : μ F V W ≫ F.map (β_ V W).hom = (β_ (F.obj V) (F.obj W)).hom ≫ μ F W V)
    (hX : TauCeti.tensorPowRetractHull V X) (hY : TauCeti.tensorPowRetractHull W Y) :
    μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
  have hVY : F.respectsBraidingRight V Y :=
    TauCeti.tensorPowRetractHull_le_iff.mpr (respectsBraidingRight_iff.mpr h) Y hY
  exact respectsBraidingLeft_iff.mp <| TauCeti.tensorPowRetractHull_le_iff.mpr
    (respectsBraidingLeft_iff_respectsBraidingRight.mpr hVY) X hX

end Monoidal

/-- A strong monoidal functor is braided if it respects the braidings of `V a` with `W b` for all
`a` and `b`, and every object is a retract of a tensor word in the objects `V a` and a retract of a
tensor word in the objects `W b`. -/
@[expose, instance_reducible]
def Braided.ofGenerators [F.Monoidal] {A : Type w} {B : Type w'} (V : A → C) (W : B → C)
    (hV : ∀ X, ∃ S, Nonempty (Retract X (FreeMonoidalCategory.projectObj V S)))
    (hW : ∀ Y, ∃ T, Nonempty (Retract Y (FreeMonoidalCategory.projectObj W T)))
    (h : ∀ a b, μ F (V a) (W b) ≫ F.map (β_ (V a) (W b)).hom =
      (β_ (F.obj (V a)) (F.obj (W b))).hom ≫ μ F (W b) (V a)) : F.Braided where
  toMonoidal := inferInstance
  braided X Y :=
    let ⟨_, ⟨r⟩⟩ := hV X
    let ⟨_, ⟨s⟩⟩ := hW Y
    Monoidal.μ_comp_map_braiding_hom_of_retract_projectObj h r s

/-- The monoidal structure of `ofGenerators` is the given one. -/
@[simp]
theorem Braided.ofGenerators_toMonoidal [F.Monoidal] {A : Type w} {B : Type w'} (V : A → C)
    (W : B → C) (hV hW h) : (Braided.ofGenerators F V W hV hW h).toMonoidal = ‹F.Monoidal› :=
  (rfl)

/-- Let the functors `F.obj X ⊗ F.obj -` be additive, as they are if `F` and the tensor product of
its target are. The strong monoidal functor `F` is braided if it respects the braidings of `V a`
with `W b` for all `a` and `b`, and every object is a retract of a finite biproduct of tensor words
in the objects `V a` and a retract of a finite biproduct of tensor words in the objects `W b`. Other
biproducts need not exist. -/
@[expose, instance_reducible]
def Braided.ofBiproductGenerators [F.Monoidal] [Preadditive C] [Preadditive D]
    [∀ X, (F ⋙ tensorLeft (F.obj X)).Additive] {A : Type w} {B : Type w'} (V : A → C) (W : B → C)
    (hV : ∀ X, ∃ (n : ℕ) (S : Fin n → FreeMonoidalCategory A)
      (_ : HasBiproduct fun j ↦ FreeMonoidalCategory.projectObj V (S j)),
      Nonempty (Retract X (⨁ fun j ↦ FreeMonoidalCategory.projectObj V (S j))))
    (hW : ∀ Y, ∃ (n : ℕ) (T : Fin n → FreeMonoidalCategory B)
      (_ : HasBiproduct fun k ↦ FreeMonoidalCategory.projectObj W (T k)),
      Nonempty (Retract Y (⨁ fun k ↦ FreeMonoidalCategory.projectObj W (T k))))
    (h : ∀ a b, μ F (V a) (W b) ≫ F.map (β_ (V a) (W b)).hom =
      (β_ (F.obj (V a)) (F.obj (W b))).hom ≫ μ F (W b) (V a)) : F.Braided where
  toMonoidal := inferInstance
  braided X Y :=
    have : (F ⋙ tensorRight (F.obj Y)).Additive :=
      Functor.additive_of_iso (isoWhiskerLeft F (tensorLeftIsoTensorRight (F.obj Y)))
    let ⟨_, _, _, ⟨r⟩⟩ := hV X
    let ⟨_, _, _, ⟨s⟩⟩ := hW Y
    Monoidal.μ_comp_map_braiding_hom_of_retract_biproduct_projectObj h r s

/-- The monoidal structure of `ofBiproductGenerators` is the given one. -/
@[simp]
theorem Braided.ofBiproductGenerators_toMonoidal [F.Monoidal] [Preadditive C] [Preadditive D]
    [∀ X, (F ⋙ tensorLeft (F.obj X)).Additive] {A : Type w} {B : Type w'} (V : A → C) (W : B → C)
    (hV hW h) : (Braided.ofBiproductGenerators F V W hV hW h).toMonoidal = ‹F.Monoidal› :=
  (rfl)

end CategoryTheory.Functor

namespace CategoryTheory.BraidedCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {β β' : BraidedCategory C}
  {A : Type w} {B : Type w'} {V : A → C} {W : B → C} {X Y : C}

/-- The identity functor from `C` with the braiding `β` to `C` with the braiding `β'` respects the
braiding of `X` with `Y` exactly when `β` and `β'` agree at `X` and `Y`. So for a fixed `X` the
objects `Y` at which `β` and `β'` agree contain the unit and are closed under tensor products and
retracts, and under finite products if `tensorLeft X` is additive. -/
@[simp]
theorem respectsBraidingRight_id_iff :
    @Functor.respectsBraidingRight C _ _ β C _ _ β' (𝟭 C) _ X Y ↔
      β.braiding X Y = β'.braiding X Y := by
  rw [@Functor.respectsBraidingRight_iff C _ _ β C _ _ β', Iso.ext_iff]
  simp

/-- The identity functor from `C` with the braiding `β` to `C` with the braiding `β'` respects the
braiding of `X` with `Y` exactly when `β` and `β'` agree at `X` and `Y`. This is the version of
`respectsBraidingRight_id_iff` for a fixed `Y`. -/
@[simp]
theorem respectsBraidingLeft_id_iff :
    @Functor.respectsBraidingLeft C _ _ β C _ _ β' (𝟭 C) _ Y X ↔
      β.braiding X Y = β'.braiding X Y :=
  (@Functor.respectsBraidingLeft_iff_respectsBraidingRight C _ _ β C _ _ β' (𝟭 C) _ X Y).trans
    respectsBraidingRight_id_iff

/-- **Braidings are determined on generators.** If two braidings agree at `V a` and `W b` for all
`a` and `b`, then they agree at `X` and `Y` for every retract `X` of a tensor word in the objects
`V a` and every retract `Y` of a tensor word in the objects `W b`. -/
theorem braiding_eq_of_retract_projectObj
    (h : ∀ a b, β.braiding (V a) (W b) = β'.braiding (V a) (W b))
    {S : FreeMonoidalCategory A} {T : FreeMonoidalCategory B}
    (r : Retract X (FreeMonoidalCategory.projectObj V S))
    (s : Retract Y (FreeMonoidalCategory.projectObj W T)) :
    β.braiding X Y = β'.braiding X Y :=
  respectsBraidingRight_id_iff.mp <|
    (@Functor.respectsBraidingRight_iff C _ _ β C _ _ β' (𝟭 C) _ _ _).mpr <|
    @Functor.Monoidal.μ_comp_map_braiding_hom_of_retract_projectObj C _ _ β C _ _ β' (𝟭 C) _
      A B V W X Y (fun a b ↦ (@Functor.respectsBraidingRight_iff C _ _ β C _ _ β' (𝟭 C) _ _ _).mp <|
        respectsBraidingRight_id_iff.mpr (h a b)) S T r s

/-- **The version with finite biproducts.** Let the functors `V a ⊗ -` and `- ⊗ Y` be additive, as
they are if the tensor product is. If two braidings agree at `V a` and `W b` for all `a` and `b`,
then they agree at `X` and `Y` for every retract `X` of a finite biproduct of tensor words in the
objects `V a` and every retract `Y` of a finite biproduct of tensor words in the objects `W b`. -/
theorem braiding_eq_of_retract_biproduct_projectObj [Preadditive C]
    [∀ a, (tensorLeft (V a)).Additive] [(tensorRight Y).Additive]
    (h : ∀ a b, β.braiding (V a) (W b) = β'.braiding (V a) (W b))
    {J K : Type*} [Finite J] [Finite K] {S : J → FreeMonoidalCategory A}
    {T : K → FreeMonoidalCategory B}
    [HasBiproduct fun j ↦ FreeMonoidalCategory.projectObj V (S j)]
    [HasBiproduct fun k ↦ FreeMonoidalCategory.projectObj W (T k)]
    (r : Retract X (⨁ fun j ↦ FreeMonoidalCategory.projectObj V (S j)))
    (s : Retract Y (⨁ fun k ↦ FreeMonoidalCategory.projectObj W (T k))) :
    β.braiding X Y = β'.braiding X Y :=
  have (a : A) : (𝟭 C ⋙ tensorLeft ((𝟭 C).obj (V a))).Additive :=
    inferInstanceAs (𝟭 C ⋙ tensorLeft (V a)).Additive
  have : (𝟭 C ⋙ tensorRight ((𝟭 C).obj Y)).Additive :=
    inferInstanceAs (𝟭 C ⋙ tensorRight Y).Additive
  respectsBraidingRight_id_iff.mp <|
    (@Functor.respectsBraidingRight_iff C _ _ β C _ _ β' (𝟭 C) _ _ _).mpr <|
    @Functor.Monoidal.μ_comp_map_braiding_hom_of_retract_biproduct_projectObj C _ _ β C _ _ β' (𝟭 C)
      _ A B V W X Y _ _ _ _
      (fun a b ↦ (@Functor.respectsBraidingRight_iff C _ _ β C _ _ β' (𝟭 C) _ _ _).mp <|
        respectsBraidingRight_id_iff.mpr (h a b)) J K _ _ S T _ _ r s

/-- Let the functors `V ⊗ -` and `- ⊗ Y` be additive. If two braidings agree at `V` and `W`, then
they agree at `X` and `Y` for every retract `X` of a finite biproduct of tensor powers of `V` and
every retract `Y` of a finite biproduct of tensor powers of `W`. -/
theorem braiding_eq_of_tensorPowRetractHull [Preadditive C] [HasFiniteBiproducts C]
    {V W : C} [(tensorLeft V).Additive] [(tensorRight Y).Additive]
    (h : β.braiding V W = β'.braiding V W)
    (hX : TauCeti.tensorPowRetractHull V X) (hY : TauCeti.tensorPowRetractHull W Y) :
    β.braiding X Y = β'.braiding X Y :=
  have : (𝟭 C ⋙ tensorLeft ((𝟭 C).obj V)).Additive :=
    inferInstanceAs (𝟭 C ⋙ tensorLeft V).Additive
  have : (𝟭 C ⋙ tensorRight ((𝟭 C).obj Y)).Additive :=
    inferInstanceAs (𝟭 C ⋙ tensorRight Y).Additive
  respectsBraidingRight_id_iff.mp <|
    (@Functor.respectsBraidingRight_iff C _ _ β C _ _ β' (𝟭 C) _ _ _).mpr <|
    @Functor.Monoidal.μ_comp_map_braiding_hom_of_tensorPowRetractHull C _ _ β C _ _ β' (𝟭 C) _
      X Y _ _ _ V W _ _ ((@Functor.respectsBraidingRight_iff C _ _ β C _ _ β' (𝟭 C) _ _ _).mp <|
        respectsBraidingRight_id_iff.mpr h) hX hY

/-- Two braidings are equal if they agree at `V a` and `W b` for all `a` and `b`, and every object
is a retract of a tensor word in the objects `V a` and a retract of a tensor word in the objects
`W b`. -/
theorem ext_of_generators
    (hV : ∀ X, ∃ S, Nonempty (Retract X (FreeMonoidalCategory.projectObj V S)))
    (hW : ∀ Y, ∃ T, Nonempty (Retract Y (FreeMonoidalCategory.projectObj W T)))
    (h : ∀ a b, β.braiding (V a) (W b) = β'.braiding (V a) (W b)) : β = β' :=
  BraidedCategory.ext fun X Y ↦
    let ⟨_, ⟨r⟩⟩ := hV X
    let ⟨_, ⟨s⟩⟩ := hW Y
    congrArg Iso.hom (braiding_eq_of_retract_projectObj h r s)

/-- Let the tensor product be additive. Two braidings are equal if they agree at `V a` and `W b` for
all `a` and `b`, and every object is a retract of a finite biproduct of tensor words in the objects
`V a` and a retract of a finite biproduct of tensor words in the objects `W b`. Other biproducts
need not exist. -/
theorem ext_of_biproduct_generators [Preadditive C] [MonoidalPreadditive C]
    (hV : ∀ X, ∃ (n : ℕ) (S : Fin n → FreeMonoidalCategory A)
      (_ : HasBiproduct fun j ↦ FreeMonoidalCategory.projectObj V (S j)),
      Nonempty (Retract X (⨁ fun j ↦ FreeMonoidalCategory.projectObj V (S j))))
    (hW : ∀ Y, ∃ (n : ℕ) (T : Fin n → FreeMonoidalCategory B)
      (_ : HasBiproduct fun k ↦ FreeMonoidalCategory.projectObj W (T k)),
      Nonempty (Retract Y (⨁ fun k ↦ FreeMonoidalCategory.projectObj W (T k))))
    (h : ∀ a b, β.braiding (V a) (W b) = β'.braiding (V a) (W b)) : β = β' :=
  BraidedCategory.ext fun X Y ↦
    let ⟨_, _, _, ⟨r⟩⟩ := hV X
    let ⟨_, _, _, ⟨s⟩⟩ := hW Y
    congrArg Iso.hom (braiding_eq_of_retract_biproduct_projectObj h r s)

end CategoryTheory.BraidedCategory
