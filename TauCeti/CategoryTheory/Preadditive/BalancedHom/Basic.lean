/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Opposite
public import Mathlib.CategoryTheory.CommSq
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Balanced maps from a right module into the morphisms out of an object with a ring action

Let `R` be a semiring acting on an object `X` of a preadditive category through a ring homomorphism
`ρ : R →+* End X`, and let `M` be a right `R`-module, that is, a module over `Rᵐᵒᵖ`. A *balanced
map* from `M` to `X ⟶ Y` is an additive map `β` with `β (m r) = ρ r ≫ β m`. Balanced maps are the
categorical form of maps `M × X → Y` which are additive in both variables and satisfy
`β (m r, x) = β (m, r x)`.

A balanced map `β : M →+ (X ⟶ B)` is *universal* if every balanced map to `X ⟶ Y` factors through
`β` by a unique morphism `B ⟶ Y`. The object `B` then plays the role of the tensor product
`M ⊗_R X`. It is unique up to a unique isomorphism, and it is functorial in the module and in the
object with its action. For abelian schemes this is the Serre tensor construction.

## Main definitions

* `TauCeti.balancedHom ρ M Y`: the additive group of balanced maps from `M` to
  `X ⟶ Y`, and `TauCeti.BalancedHom ρ M Y`, the type of its elements.
* `TauCeti.BalancedHom.postcomp` and
  `TauCeti.BalancedHom.precomp`: the action of morphisms out of `Y`, and of pairs
  of a linear map of modules and an equivariant morphism of objects.
* `TauCeti.BalancedHom.functorMap`: the image of a balanced map under an additive
  functor.
* `TauCeti.BalancedHom.IsUniversal`: universal balanced maps.
* `TauCeti.BalancedHom.IsUniversal.desc`,
  `TauCeti.BalancedHom.IsUniversal.uniqueUpToIso` and
  `TauCeti.BalancedHom.IsUniversal.map`: the morphism induced by a balanced map,
  the comparison of two universal balanced maps, and functoriality.
* `TauCeti.BalancedHom.IsUniversal.mapEnd`: the endomorphisms of the module act
  on the tensor.
-/

public section

open MulOpposite CategoryTheory CategoryTheory.Preadditive

namespace TauCeti

variable {D : Type*} [Category* D] [Preadditive D] {R : Type*} [Semiring R]
  {X X' X'' Y Z B B' B'' : D} (ρ : R →+* End X) {ρ' : R →+* End X'} {ρ'' : R →+* End X''}
  (M : Type*) [AddCommMonoid M] [Module Rᵐᵒᵖ M] {M' M'' : Type*} [AddCommMonoid M']
  [Module Rᵐᵒᵖ M'] [AddCommMonoid M''] [Module Rᵐᵒᵖ M'']

/-- The additive group of **balanced maps** from a right `R`-module `M` to `X ⟶ Y`, for an action
`ρ` of `R` on `X`: the additive maps `β` with `β (m r) = ρ r ≫ β m`. -/
def balancedHom (Y : D) : AddSubgroup (M →+ (X ⟶ Y)) where
  carrier := {β | ∀ (r : R) (m : M), β (op r • m) = (ρ r).asHom ≫ β m}
  add_mem' hβ hγ r m := by simp [hβ r m, hγ r m]
  zero_mem' r m := by simp
  neg_mem' hβ r m := by simp [hβ r m]

/-- The type of balanced maps from a right `R`-module `M` to `X ⟶ Y`: the elements of
`balancedHom ρ M Y`. -/
abbrev BalancedHom (Y : D) : Type _ := balancedHom ρ M Y

variable {ρ M}

/-- A map is balanced when right multiplication in the module is the action on the source. -/
theorem mem_balancedHom_iff {β : M →+ (X ⟶ Y)} :
    β ∈ balancedHom ρ M Y ↔ ∀ (r : R) (m : M), β (op r • m) = (ρ r).asHom ≫ β m :=
  (Iff.rfl)

namespace BalancedHom

/-- The defining property of a balanced map. -/
@[simp]
theorem apply_op_smul (β : BalancedHom ρ M Y) (r : R) (m : M) :
    β.val (op r • m) = (ρ r).asHom ≫ β.val m :=
  mem_balancedHom_iff.1 β.property r m

@[ext]
theorem ext {β γ : BalancedHom ρ M Y} (h : ∀ m, β.val m = γ.val m) : β = γ :=
  Subtype.ext (AddMonoidHom.ext h)

/-- Composing a balanced map with morphisms `Y ⟶ Z`, additively in the morphism. -/
def postcomp (β : BalancedHom ρ M Y) (Z : D) : (Y ⟶ Z) →+ BalancedHom ρ M Z where
  toFun g := ⟨(rightComp X g).comp β.val, mem_balancedHom_iff.2 fun r m ↦ by simp [rightComp]⟩
  map_zero' := by ext m; simp [rightComp]
  map_add' g h := by ext m; simp [rightComp]

@[simp]
theorem postcomp_apply_val_apply (β : BalancedHom ρ M Y) (g : Y ⟶ Z) (m : M) :
    (β.postcomp Z g).val m = β.val m ≫ g := (rfl)

@[simp]
theorem postcomp_id (β : BalancedHom ρ M Y) : β.postcomp Y (𝟙 Y) = β := by
  ext m; simp

theorem postcomp_comp {W : D} (β : BalancedHom ρ M Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    β.postcomp W (g ≫ h) = (β.postcomp Z g).postcomp W h := by
  ext m; simp

/-- Morphisms with the same composite with a balanced map agree after each of its values. -/
theorem comp_eq_comp_of_postcomp_eq {β : BalancedHom ρ M Y} {g g' : Y ⟶ Z}
    (h : β.postcomp Z g = β.postcomp Z g') (m : M) : β.val m ≫ g = β.val m ≫ g' :=
  congrArg (fun γ ↦ γ.val m) h

/-- Restricting a balanced map along a linear map `f : M → M'` of right modules and a morphism
`u : X ⟶ X'` which commutes with the actions of `R`. -/
def precomp (f : M →ₗ[Rᵐᵒᵖ] M') (u : X ⟶ X') (hu : ∀ r, (ρ r).asHom ≫ u = u ≫ (ρ' r).asHom) :
    BalancedHom ρ' M' Y →+ BalancedHom ρ M Y where
  toFun β := ⟨((leftComp Y u).comp β.val).comp f.toAddMonoidHom,
    mem_balancedHom_iff.2 fun r m ↦ by simp [leftComp, reassoc_of% hu r]⟩
  map_zero' := by ext m; simp
  map_add' β γ := by ext m; simp

@[simp]
theorem precomp_apply_val_apply (f : M →ₗ[Rᵐᵒᵖ] M') (u : X ⟶ X')
    (hu : ∀ r, (ρ r).asHom ≫ u = u ≫ (ρ' r).asHom) (β : BalancedHom ρ' M' Y) (m : M) :
    (precomp f u hu β).val m = u ≫ β.val (f m) := (rfl)

variable (ρ) in
/-- The balanced map `m ↦ ρ (φ m)` given by a linear form `φ : M → R` on the right module `M`. -/
def ofLinearForm (φ : M →ₗ[Rᵐᵒᵖ] R) : BalancedHom ρ M X :=
  ⟨((End.addEquiv (X := X)).toAddMonoidHom.comp ρ.toAddMonoidHom).comp φ.toAddMonoidHom,
    mem_balancedHom_iff.2 fun r m ↦ by simp [End.addEquiv]⟩

@[simp]
theorem ofLinearForm_val_apply (φ : M →ₗ[Rᵐᵒᵖ] R) (m : M) :
    (ofLinearForm ρ φ).val m = (ρ (φ m)).asHom := (rfl)

section Functor

variable {E : Type*} [Category* E] [Preadditive E] (F : D ⥤ E) [F.Additive]
  {τ : R →+* End (F.obj X)} (hτ : ∀ r, (τ r).asHom = F.map (ρ r).asHom)

/-- The image of a balanced map under an additive functor `F`, balanced for the action of `R` on
`F.obj X` induced by `F`. The induced action is given as a ring homomorphism `τ` with
`τ r = F.map (ρ r)`; it is `(F.mapEndRingHom X).comp ρ`. -/
def functorMap : BalancedHom ρ M Y →+ BalancedHom τ M (F.obj Y) where
  toFun β := ⟨F.mapAddHom.comp β.val, mem_balancedHom_iff.2 fun r m ↦ by simp [hτ]⟩
  map_zero' := by ext m; simp
  map_add' β γ := by ext m; simp

@[simp]
theorem functorMap_apply_val_apply (β : BalancedHom ρ M Y) (m : M) :
    (functorMap F hτ β).val m = F.map (β.val m) := (rfl)

end Functor

/-! ### Universal balanced maps -/

/-- A balanced map `β : M →+ (X ⟶ B)` is **universal** if every balanced map from `M` to `X ⟶ Y`
is `β` followed by a unique morphism `B ⟶ Y`. The object `B` is then the tensor product
`M ⊗_R X`. -/
structure IsUniversal (β : BalancedHom ρ M B) : Prop where
  /-- Balanced maps to `X ⟶ Y` correspond to morphisms `B ⟶ Y`. -/
  bijective_postcomp (Y : D) : Function.Bijective (β.postcomp Y)

namespace IsUniversal

variable {β : BalancedHom ρ M B} {β' : BalancedHom ρ' M' B'} {β'' : BalancedHom ρ'' M'' B''}

/-- The morphisms out of `M ⊗_R X` are the balanced maps. -/
noncomputable def homEquiv (h : β.IsUniversal) (Y : D) : (B ⟶ Y) ≃+ BalancedHom ρ M Y :=
  .ofBijective (β.postcomp Y) (h.bijective_postcomp Y)

@[simp]
theorem homEquiv_apply (h : β.IsUniversal) (g : B ⟶ Y) : h.homEquiv Y g = β.postcomp Y g := (rfl)

/-- The morphism out of `M ⊗_R X` induced by a balanced map. -/
noncomputable def desc (h : β.IsUniversal) (γ : BalancedHom ρ M Y) : B ⟶ Y :=
  (h.homEquiv Y).symm γ

@[simp]
theorem homEquiv_symm_apply (h : β.IsUniversal) (γ : BalancedHom ρ M Y) :
    (h.homEquiv Y).symm γ = h.desc γ := (rfl)

@[simp]
theorem postcomp_desc (h : β.IsUniversal) (γ : BalancedHom ρ M Y) :
    β.postcomp Y (h.desc γ) = γ :=
  (h.homEquiv Y).apply_symm_apply γ

@[reassoc, simp]
theorem fac (h : β.IsUniversal) (γ : BalancedHom ρ M Y) (m : M) :
    β.val m ≫ h.desc γ = γ.val m := by
  rw [← postcomp_apply_val_apply, h.postcomp_desc]

/-- A morphism out of `M ⊗_R X` is induced by its composite with the universal balanced map. -/
@[simp]
theorem desc_postcomp (h : β.IsUniversal) (g : B ⟶ Y) : h.desc (β.postcomp Y g) = g :=
  (h.homEquiv Y).symm_apply_apply g

@[simp]
theorem desc_zero (h : β.IsUniversal) : h.desc (0 : BalancedHom ρ M Y) = 0 :=
  map_zero (h.homEquiv Y).symm

@[simp]
theorem desc_add (h : β.IsUniversal) (γ δ : BalancedHom ρ M Y) :
    h.desc (γ + δ) = h.desc γ + h.desc δ :=
  map_add (h.homEquiv Y).symm γ δ

/-- Morphisms out of `M ⊗_R X` agree if they agree after composition with the universal balanced
map. -/
theorem hom_ext (h : β.IsUniversal) {g g' : B ⟶ Y} (hg : ∀ m, β.val m ≫ g = β.val m ≫ g') :
    g = g' :=
  (h.bijective_postcomp Y).injective (by ext m; exact hg m)

@[simp]
theorem desc_self (h : β.IsUniversal) : h.desc β = 𝟙 B :=
  h.hom_ext fun m ↦ by simp

@[reassoc, simp]
theorem desc_comp (h : β.IsUniversal) (γ : BalancedHom ρ M Y) (g : Y ⟶ Z) :
    h.desc γ ≫ g = h.desc (γ.postcomp Z g) :=
  h.hom_ext fun m ↦ by simp [h.fac_assoc]

/-- The composite of a universal balanced map with an isomorphism is universal. -/
theorem postcomp_iso (h : β.IsUniversal) (e : B ≅ Y) : (β.postcomp Y e.hom).IsUniversal where
  bijective_postcomp Z := by
    have : ⇑((β.postcomp Y e.hom).postcomp Z) = β.postcomp Z ∘ fun g ↦ e.hom ≫ g :=
      funext fun g ↦ (postcomp_comp β e.hom g).symm
    rw [this]
    exact (h.bijective_postcomp Z).comp
      ⟨fun _ _ ↦ (cancel_epi e.hom).1, fun g ↦ ⟨e.inv ≫ g, by simp⟩⟩

/-- **The tensor product is unique up to a unique isomorphism**: the comparison of two universal
balanced maps for the same action and the same module. -/
noncomputable def uniqueUpToIso (h : β.IsUniversal) {γ : BalancedHom ρ M B'} (h' : γ.IsUniversal) :
    B ≅ B' where
  hom := h.desc γ
  inv := h'.desc β
  hom_inv_id := h.hom_ext fun m ↦ by simp
  inv_hom_id := h'.hom_ext fun m ↦ by simp

@[simp] theorem uniqueUpToIso_hom (h : β.IsUniversal) {γ : BalancedHom ρ M B'}
    (h' : γ.IsUniversal) : (h.uniqueUpToIso h').hom = h.desc γ := (rfl)

@[simp] theorem uniqueUpToIso_inv (h : β.IsUniversal) {γ : BalancedHom ρ M B'}
    (h' : γ.IsUniversal) : (h.uniqueUpToIso h').inv = h'.desc β := (rfl)

/-- There is a unique isomorphism `B ≅ B'` compatible with two universal balanced maps for the same
action and the same module. It is `uniqueUpToIso`. -/
theorem existsUnique_iso (h : β.IsUniversal) {γ : BalancedHom ρ M B'} (h' : γ.IsUniversal) :
    ∃! e : B ≅ B', ∀ m, β.val m ≫ e.hom = γ.val m :=
  ⟨h.uniqueUpToIso h', fun m ↦ by simp, fun e he ↦ Iso.ext (h.hom_ext fun m ↦ by simp [he m])⟩

@[simp]
theorem uniqueUpToIso_self (h : β.IsUniversal) : h.uniqueUpToIso h = Iso.refl B :=
  Iso.ext h.desc_self

/-- The comparisons of three universal balanced maps satisfy the cocycle identity. -/
@[simp]
theorem uniqueUpToIso_trans (h : β.IsUniversal) {γ : BalancedHom ρ M B'} (h' : γ.IsUniversal)
    {δ : BalancedHom ρ M B''} (h'' : δ.IsUniversal) :
    h.uniqueUpToIso h' ≪≫ h'.uniqueUpToIso h'' = h.uniqueUpToIso h'' :=
  Iso.ext (h.hom_ext fun m ↦ by simp)

/-! ### Functoriality -/

/-- **The tensor product is functorial**: a linear map `f : M → M'` of right modules and an
equivariant morphism `u : X ⟶ X'` induce `f ⊗ u : M ⊗_R X ⟶ M' ⊗_R X'`. The target needs no
universal property. -/
noncomputable def map (h : β.IsUniversal) (β' : BalancedHom ρ' M' B') (f : M →ₗ[Rᵐᵒᵖ] M')
    (u : X ⟶ X') (hu : ∀ r, (ρ r).asHom ≫ u = u ≫ (ρ' r).asHom) : B ⟶ B' :=
  h.desc (BalancedHom.precomp f u hu β')

@[reassoc (attr := simp)]
theorem fac_map (h : β.IsUniversal) (f : M →ₗ[Rᵐᵒᵖ] M') (u : X ⟶ X')
    (hu : ∀ r, (ρ r).asHom ≫ u = u ≫ (ρ' r).asHom) (m : M) :
    β.val m ≫ h.map β' f u hu = u ≫ β'.val (f m) := by
  simp [map]

@[simp]
theorem map_id (h : β.IsUniversal) : h.map β .id (𝟙 X) (by simp) = 𝟙 B :=
  h.hom_ext fun m ↦ by simp

theorem map_comp (h : β.IsUniversal) (h' : β'.IsUniversal) (f : M →ₗ[Rᵐᵒᵖ] M')
    (f' : M' →ₗ[Rᵐᵒᵖ] M'') (u : X ⟶ X') (u' : X' ⟶ X'')
    (hu : ∀ r, (ρ r).asHom ≫ u = u ≫ (ρ' r).asHom)
    (hu' : ∀ r, (ρ' r).asHom ≫ u' = u' ≫ (ρ'' r).asHom) :
    h.map β'' (f' ∘ₗ f) (u ≫ u') (fun r ↦ by rw [reassoc_of% hu r, hu' r, Category.assoc]) =
      h.map β' f u hu ≫ h'.map β'' f' u' hu' :=
  h.hom_ext fun m ↦ by simp

/-- `f ⊗ u` is additive in the linear map `f`. -/
theorem map_add_left (h : β.IsUniversal) (f f' : M →ₗ[Rᵐᵒᵖ] M') (u : X ⟶ X')
    (hu : ∀ r, (ρ r).asHom ≫ u = u ≫ (ρ' r).asHom) :
    h.map β' (f + f') u hu = h.map β' f u hu + h.map β' f' u hu :=
  h.hom_ext fun m ↦ by simp

/-- `f ⊗ u` is additive in the equivariant morphism `u`. -/
theorem map_add_right (h : β.IsUniversal) (f : M →ₗ[Rᵐᵒᵖ] M') (u u' : X ⟶ X')
    (hu : ∀ r, (ρ r).asHom ≫ u = u ≫ (ρ' r).asHom)
    (hu' : ∀ r, (ρ r).asHom ≫ u' = u' ≫ (ρ' r).asHom) :
    h.map β' f (u + u') (fun r ↦ by simp [hu r, hu' r]) = h.map β' f u hu + h.map β' f u' hu' :=
  h.hom_ext fun m ↦ by simp

/-- The comparison isomorphisms are natural in the module and in the object with its action. -/
theorem uniqueUpToIso_hom_comp_map (h : β.IsUniversal) {γ : BalancedHom ρ M B''}
    (hγ : γ.IsUniversal) (h' : β'.IsUniversal) {γ' : BalancedHom ρ' M' Y} (hγ' : γ'.IsUniversal)
    (f : M →ₗ[Rᵐᵒᵖ] M') (u : X ⟶ X') (hu : ∀ r, (ρ r).asHom ≫ u = u ≫ (ρ' r).asHom) :
    (h.uniqueUpToIso hγ).hom ≫ hγ.map γ' f u hu =
      h.map β' f u hu ≫ (h'.uniqueUpToIso hγ').hom :=
  h.hom_ext fun m ↦ by simp

/-- An isomorphism of right modules and an equivariant isomorphism of objects induce an isomorphism
of the tensor products. -/
noncomputable def mapIso (h : β.IsUniversal) (h' : β'.IsUniversal) (f : M ≃ₗ[Rᵐᵒᵖ] M')
    (u : X ≅ X') (hu : ∀ r, (ρ r).asHom ≫ u.hom = u.hom ≫ (ρ' r).asHom) : B ≅ B' where
  hom := h.map β' f.toLinearMap u.hom hu
  inv := h'.map β f.symm.toLinearMap u.inv (fun r ↦ (CommSq.vert_inv ⟨hu r⟩).w)
  hom_inv_id := h.hom_ext fun m ↦ by simp
  inv_hom_id := h'.hom_ext fun m ↦ by simp

@[simp] theorem mapIso_hom (h : β.IsUniversal) (h' : β'.IsUniversal) (f : M ≃ₗ[Rᵐᵒᵖ] M')
    (u : X ≅ X') (hu : ∀ r, (ρ r).asHom ≫ u.hom = u.hom ≫ (ρ' r).asHom) :
    (h.mapIso h' f u hu).hom = h.map β' f.toLinearMap u.hom hu := (rfl)

@[simp] theorem mapIso_inv (h : β.IsUniversal) (h' : β'.IsUniversal) (f : M ≃ₗ[Rᵐᵒᵖ] M')
    (u : X ≅ X') (hu : ∀ r, (ρ r).asHom ≫ u.hom = u.hom ≫ (ρ' r).asHom) :
    (h.mapIso h' f u hu).inv =
      h'.map β f.symm.toLinearMap u.inv (fun r ↦ (CommSq.vert_inv ⟨hu r⟩).w) := (rfl)

/-- **The endomorphisms of the module act on the tensor product**: `f ↦ f ⊗ 1` is a ring
homomorphism from the `R`-linear endomorphisms of `M` to the endomorphisms of `M ⊗_R X`. -/
noncomputable def mapEnd (h : β.IsUniversal) : Module.End Rᵐᵒᵖ M →+* End B where
  toFun f := .of (h.map β f (𝟙 X) (by simp))
  map_one' := End.ext h.map_id
  map_mul' f g := End.ext (h.hom_ext fun m ↦ by simp)
  map_zero' := End.ext (h.hom_ext fun m ↦ by simp)
  map_add' f g := End.ext (h.hom_ext fun m ↦ by simp)

@[simp]
theorem mapEnd_apply_asHom (h : β.IsUniversal) (f : Module.End Rᵐᵒᵖ M) :
    (h.mapEnd f).asHom = h.map β f (𝟙 X) (by simp) := (rfl)

end IsUniversal

end BalancedHom

end TauCeti
