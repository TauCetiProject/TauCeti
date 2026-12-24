/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Center.Basic
public import TauCeti.CategoryTheory.Preadditive.OrthogonalDecomposition.Basic
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The components of an object in an orthogonal decomposition

Let `F t : A t ⥤ C` be an orthogonal decomposition of a preadditive category `C`
(`TauCeti.IsOrthogonalDecomposition`). Sending an object of `C` to its component in `A t` is a
functor `C ⥤ A t`, which is both right adjoint and left adjoint to `F t`. The composite
`X ⟶ F t (component t X) ⟶ X` is an element of the centre of `C`: it is the identity on the
objects from `A t` and zero on the objects from the other factors, and on every object finitely many
of these elements add up to the identity. No finite biproducts are assumed in `C`.

## Main definitions

* `TauCeti.IsOrthogonalDecomposition.component`: the functor `C ⥤ A t`.
* `TauCeti.IsOrthogonalDecomposition.adjunctionComponent` and
  `TauCeti.IsOrthogonalDecomposition.componentAdjunction`: the adjunctions `F t ⊣ component t` and
  `component t ⊣ F t`.
* `TauCeti.IsOrthogonalDecomposition.compComponentIso`: the component in `A t` of an object from
  `A t` is isomorphic to that object.
* `TauCeti.IsOrthogonalDecomposition.projection`: the element of the centre of `C` that projects
  every object to its component in `A t`.

## Main results

* `TauCeti.IsOrthogonalDecomposition.isZero_component_obj`: the component in `A t` of an object from
  another factor is zero.
* `TauCeti.IsOrthogonalDecomposition.exists_sum_projection_app_eq_id`: on every object, a finite sum
  of the projections is the identity.
* `TauCeti.IsOrthogonalDecomposition.isLeftAdjoint_of_iso` and
  `TauCeti.IsOrthogonalDecomposition.isRightAdjoint_of_iso`: a functor `B ⥤ C` that identifies `B`
  with one of the factors has a right adjoint and a left adjoint, so it preserves limits and
  colimits.
-/

public section

universe w v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

namespace TauCeti.IsOrthogonalDecomposition

variable {T : Type w} {C : Type u₁} [Category.{v₁} C] [Preadditive C] {A : T → Type u₂}
  [∀ t, Category.{v₂} (A t)] {F : ∀ t, A t ⥤ C} (h : IsOrthogonalDecomposition F)

/-- The component of an object in `A t`. -/
private noncomputable def componentObj (X : C) (t : T) : A t := (h.exists_sum_eq_id X).choose t

/-- The inclusion of a component. -/
private noncomputable def ι (X : C) (t : T) : (F t).obj (h.componentObj X t) ⟶ X :=
  (h.exists_sum_eq_id X).choose_spec.choose t

/-- The projection to a component. -/
private noncomputable def π (X : C) (t : T) : X ⟶ (F t).obj (h.componentObj X t) :=
  (h.exists_sum_eq_id X).choose_spec.choose_spec.choose t

@[reassoc (attr := simp)]
private theorem ι_π (X : C) (t : T) : h.ι X t ≫ h.π X t = 𝟙 _ :=
  (h.exists_sum_eq_id X).choose_spec.choose_spec.choose_spec.choose_spec.1 t

private theorem exists_sum_π_ι (X : C) : ∃ S : Finset T, ∑ t ∈ S, h.π X t ≫ h.ι X t = 𝟙 X :=
  ⟨_, (h.exists_sum_eq_id X).choose_spec.choose_spec.choose_spec.choose_spec.2⟩

/-- A morphism from an object of `A t` factors through the component in `A t`. -/
@[reassoc (attr := simp)]
private theorem comp_π_ι {t : T} {X : A t} {Y : C} (g : (F t).obj X ⟶ Y) :
    g ≫ h.π Y t ≫ h.ι Y t = g := by
  obtain ⟨S, hS⟩ := h.exists_sum_π_ι Y
  have hg : g = ∑ s ∈ S, g ≫ h.π Y s ≫ h.ι Y s := by
    rw [← Preadditive.comp_sum, hS, Category.comp_id]
  have h0 {s : T} (hs : s ≠ t) : g ≫ h.π Y s ≫ h.ι Y s = 0 := by
    rw [← Category.assoc, h.hom_eq_zero hs.symm (g ≫ h.π Y s), zero_comp]
  by_cases ht : t ∈ S
  · exact (hg.trans (Finset.sum_eq_single_of_mem t ht fun s _ hs ↦ h0 hs)).symm
  · have hg0 : g = 0 := hg.trans (Finset.sum_eq_zero fun s hs ↦ h0 (ne_of_mem_of_not_mem hs ht))
    rw [hg0, zero_comp]

/-- A morphism to an object of `A t` factors through the component in `A t`. -/
@[simp]
private theorem π_ι_comp {t : T} {X : C} {Y : A t} (g : X ⟶ (F t).obj Y) :
    h.π X t ≫ h.ι X t ≫ g = g := by
  obtain ⟨S, hS⟩ := h.exists_sum_π_ι X
  have hg : g = ∑ s ∈ S, h.π X s ≫ h.ι X s ≫ g := by
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, hS, Category.id_comp]
  have h0 {s : T} (hs : s ≠ t) : h.π X s ≫ h.ι X s ≫ g = 0 := by
    rw [h.hom_eq_zero hs (h.ι X s ≫ g), comp_zero]
  by_cases ht : t ∈ S
  · exact (hg.trans (Finset.sum_eq_single_of_mem t ht fun s _ hs ↦ h0 hs)).symm
  · have hg0 : g = 0 := hg.trans (Finset.sum_eq_zero fun s hs ↦ h0 (ne_of_mem_of_not_mem hs ht))
    rw [hg0, comp_zero, comp_zero]

/-- The morphisms from an object of `A t` to `Y` are those to the component of `Y` in `A t`. -/
private noncomputable def homEquivRight (t : T) (X : A t) (Y : C) :
    ((F t).obj X ⟶ Y) ≃ (X ⟶ h.componentObj Y t) :=
  have := h.full t
  have := h.faithful t
  { toFun g := (F t).preimage (g ≫ h.π Y t)
    invFun f := (F t).map f ≫ h.ι Y t
    left_inv g := by simp
    right_inv f := (F t).map_injective (by simp) }

private theorem map_homEquivRight (t : T) {X : A t} {Y : C} (g : (F t).obj X ⟶ Y) :
    (F t).map (h.homEquivRight t X Y g) = g ≫ h.π Y t :=
  have := h.full t
  (F t).map_preimage _

private theorem homEquivRight_symm_apply (t : T) {X : A t} {Y : C} (f : X ⟶ h.componentObj Y t) :
    (h.homEquivRight t X Y).symm f = (F t).map f ≫ h.ι Y t := rfl

private theorem homEquivRight_symm_id (t : T) (Y : C) :
    (h.homEquivRight t (h.componentObj Y t) Y).symm (𝟙 _) = h.ι Y t := by
  simp [homEquivRight_symm_apply]

private theorem homEquivRight_naturality (t : T) (X' X : A t) (Y : C) (f : X' ⟶ X)
    (g : (F t).obj X ⟶ Y) :
    h.homEquivRight t X' Y ((F t).map f ≫ g) = f ≫ h.homEquivRight t X Y g :=
  have := h.faithful t
  (F t).map_injective (by simp [map_homEquivRight])

/-- **The component functor** `C ⥤ A t` of an orthogonal decomposition. -/
noncomputable def component (t : T) : C ⥤ A t :=
  Adjunction.rightAdjointOfEquiv (h.homEquivRight t) (h.homEquivRight_naturality t)

/-- The component functor is right adjoint to the inclusion of the factor. -/
noncomputable def adjunctionComponent (t : T) : F t ⊣ h.component t :=
  Adjunction.adjunctionOfEquivRight (h.homEquivRight t) (h.homEquivRight_naturality t)

private theorem adjunctionComponent_counit_app (t : T) (X : C) :
    (h.adjunctionComponent t).counit.app X = h.ι X t := by
  rw [adjunctionComponent, Adjunction.adjunctionOfEquivRight_counit_app]
  exact h.homEquivRight_symm_id t X

/-- The projection of an object to its component, as a morphism to the value of the functor
`component t`. -/
private noncomputable def toComponent (t : T) (X : C) : X ⟶ (F t).obj ((h.component t).obj X) :=
  h.π X t

private theorem toComponent_eq (t : T) (X : C) : h.toComponent t X = h.π X t := rfl

@[reassoc (attr := simp)]
private theorem counit_toComponent (t : T) (X : C) :
    (h.adjunctionComponent t).counit.app X ≫ h.toComponent t X = 𝟙 _ := by
  rw [adjunctionComponent_counit_app]
  exact h.ι_π X t

@[simp]
private theorem toComponent_counit_comp (t : T) {X : C} {Y : A t} (g : X ⟶ (F t).obj Y) :
    h.toComponent t X ≫ (h.adjunctionComponent t).counit.app X ≫ g = g := by
  rw [adjunctionComponent_counit_app]
  exact h.π_ι_comp g

/-- The morphisms from `X` to an object of `A t` are those from the component of `X` in `A t`. -/
private noncomputable def homEquivLeft (t : T) (X : C) (Y : A t) :
    ((h.component t).obj X ⟶ Y) ≃ (X ⟶ (F t).obj Y) :=
  have := h.full t
  have := h.faithful t
  { toFun f := h.toComponent t X ≫ (F t).map f
    invFun g := (F t).preimage ((h.adjunctionComponent t).counit.app X ≫ g)
    left_inv f := (F t).map_injective (by simp)
    right_inv g := by simp }

private theorem homEquivLeft_apply (t : T) {X : C} {Y : A t} (f : (h.component t).obj X ⟶ Y) :
    h.homEquivLeft t X Y f = h.toComponent t X ≫ (F t).map f := rfl

private theorem map_homEquivLeft_symm (t : T) {X : C} {Y : A t} (g : X ⟶ (F t).obj Y) :
    (F t).map ((h.homEquivLeft t X Y).symm g) = (h.adjunctionComponent t).counit.app X ≫ g :=
  have := h.full t
  (F t).map_preimage _

/-- The component functor is left adjoint to the inclusion of the factor. -/
noncomputable def componentAdjunction (t : T) : h.component t ⊣ F t :=
  .mkOfHomEquiv
    { homEquiv := h.homEquivLeft t
      homEquiv_naturality_left_symm f g :=
        have := h.faithful t
        (F t).map_injective (by simp [map_homEquivLeft_symm])
      homEquiv_naturality_right f g := by simp [homEquivLeft_apply] }

private theorem componentAdjunction_unit_app (t : T) (X : C) :
    (h.componentAdjunction t).unit.app X = h.toComponent t X := by
  simp [componentAdjunction, homEquivLeft_apply]

private theorem unit_comp_counit (t : T) (X : C) :
    (h.componentAdjunction t).unit.app X ≫ (h.adjunctionComponent t).counit.app X =
      h.π X t ≫ h.ι X t := by
  rw [componentAdjunction_unit_app, adjunctionComponent_counit_app, toComponent_eq]
  -- the value of `component t` at `X` is by definition the chosen component `componentObj X t`
  rfl

/-- The component in `A t` of an object from `A t` is isomorphic to that object. -/
noncomputable def compComponentIso (t : T) : F t ⋙ h.component t ≅ 𝟭 (A t) :=
  have := h.full t
  have := h.faithful t
  asIso (h.componentAdjunction t).counit

@[simp]
theorem compComponentIso_hom (t : T) :
    (h.compComponentIso t).hom = (h.componentAdjunction t).counit := (rfl)

/-- The component in `A t` of an object from another factor is zero. -/
theorem isZero_component_obj {s t : T} (hst : s ≠ t) (X : A s) :
    IsZero ((h.component t).obj ((F s).obj X)) where
  unique_to Y := ⟨⟨⟨((h.componentAdjunction t).homEquiv _ Y).symm 0⟩, fun _ ↦
    ((h.componentAdjunction t).homEquiv _ Y).injective
      ((h.hom_eq_zero hst _).trans (h.hom_eq_zero hst _).symm)⟩⟩
  unique_from Y := ⟨⟨⟨(h.adjunctionComponent t).homEquiv Y _ 0⟩, fun _ ↦
    ((h.adjunctionComponent t).homEquiv Y _).symm.injective
      ((h.hom_eq_zero hst.symm _).trans (h.hom_eq_zero hst.symm _).symm)⟩⟩

/-- **The projection to the components in `A t`**, as an element of the centre of `C`. -/
noncomputable def projection (t : T) : CatCenter C :=
  End.of ((h.componentAdjunction t).unit ≫ (h.adjunctionComponent t).counit)

theorem projection_app (t : T) (X : C) : (h.projection t).app X =
    (h.componentAdjunction t).unit.app X ≫ (h.adjunctionComponent t).counit.app X := (rfl)

/-- The projection to the components in `A t` is the identity on the objects from `A t`. -/
@[simp]
theorem projection_app_self (t : T) (X : A t) : (h.projection t).app ((F t).obj X) = 𝟙 _ := by
  rw [projection_app, unit_comp_counit]
  simpa only [Category.id_comp] using h.comp_π_ι (𝟙 ((F t).obj X))

/-- The projection to the components in `A t` is zero on the objects from the other factors. -/
theorem projection_app_of_ne {s t : T} (hst : s ≠ t) (X : A s) :
    (h.projection t).app ((F s).obj X) = 0 := by
  rw [projection_app, h.hom_eq_zero hst ((h.componentAdjunction t).unit.app _), zero_comp]

/-- **On every object, a finite sum of the projections to the components is the identity.** -/
theorem exists_sum_projection_app_eq_id (X : C) :
    ∃ S : Finset T, ∑ t ∈ S, (h.projection t).app X = 𝟙 X := by
  simpa only [projection_app, unit_comp_counit] using h.exists_sum_π_ι X

section Iso

variable {B : Type u₃} [Category.{v₃} B] {t : T} {E : B ⥤ A t} [E.IsEquivalence] {G : B ⥤ C}
include h

/-- A functor `G : B ⥤ C` that identifies `B` with a factor of an orthogonal decomposition has a
right adjoint. So it preserves colimits. -/
theorem isLeftAdjoint_of_iso (e : E ⋙ F t ≅ G) : G.IsLeftAdjoint :=
  have := (h.adjunctionComponent t).isLeftAdjoint
  Functor.isLeftAdjoint_of_iso e

/-- A functor `G : B ⥤ C` that identifies `B` with a factor of an orthogonal decomposition has a
left adjoint. So it preserves limits. -/
theorem isRightAdjoint_of_iso (e : E ⋙ F t ≅ G) : G.IsRightAdjoint :=
  have := (h.componentAdjunction t).isRightAdjoint
  Functor.isRightAdjoint_of_iso e

end Iso

end TauCeti.IsOrthogonalDecomposition
