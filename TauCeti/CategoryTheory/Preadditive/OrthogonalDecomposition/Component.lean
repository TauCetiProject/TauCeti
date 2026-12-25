/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Center.Preadditive
public import Mathlib.RingTheory.Idempotents
public import TauCeti.CategoryTheory.Preadditive.OrthogonalDecomposition.Basic
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The components of an object in an orthogonal decomposition

Let `F t : A t ⥤ C` be an orthogonal decomposition of a preadditive category `C`
(`TauCeti.IsOrthogonalDecomposition`). Sending an object of `C` to its component in `A t` is a
functor `C ⥤ A t`, which is both right adjoint and left adjoint to `F t`. The composite
`X ⟶ F t (component t X) ⟶ X` is an element of the centre of `C`: it is the identity on the
objects from `A t` and zero on the objects from the other factors. These elements are orthogonal
idempotents, and on every object finitely many of them add up to the identity. No finite biproducts
are assumed in `C`.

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

* `TauCeti.IsOrthogonalDecomposition.counit_app_comp_unit_app`: the composite
  `F t (component t X) ⟶ X ⟶ F t (component t X)` is the identity.
* `TauCeti.IsOrthogonalDecomposition.isZero_component_obj`: the component in `A t` of an object from
  another factor is zero.
* `TauCeti.IsOrthogonalDecomposition.orthogonalIdempotents_projection`: the projections are
  orthogonal idempotents.
* `TauCeti.IsOrthogonalDecomposition.exists_sum_projection_app_eq_id`: on every object, a finite sum
  of the projections is the identity.
* `TauCeti.IsOrthogonalDecomposition.isLeftAdjoint_of_iso` and
  `TauCeti.IsOrthogonalDecomposition.isRightAdjoint_of_iso`: if `E : B ⥤ A t` has a right (left)
  adjoint, then so has every functor `B ⥤ C` isomorphic to `E ⋙ F t`. If `E` is an equivalence, such
  a functor has both adjoints, so it preserves limits and colimits.
-/

public section

universe w v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

namespace TauCeti.IsOrthogonalDecomposition

variable {T : Type w} {C : Type u₁} [Category.{v₁} C] [Preadditive C] {A : T → Type u₂}
  [∀ t, Category.{v₂} (A t)] {F : ∀ t, A t ⥤ C} (h : IsOrthogonalDecomposition F)

/-- If a finite sum `g` has at most one nonzero term `f t`, and `f t = 0` when `g = 0`, then
`f t = g`. The index `t` need not be in the range of the sum. -/
private theorem eq_of_eq_sum {M : Type*} [AddCommMonoid M] {S : Finset T} {f : T → M} {g : M}
    (hg : g = ∑ s ∈ S, f s) (t : T) (h0 : ∀ s, s ≠ t → f s = 0) (ht : g = 0 → f t = 0) :
    f t = g := by
  rw [hg]
  refine (Finset.sum_eq_single t (fun s _ ↦ h0 s) fun hts ↦ ht ?_).symm
  exact hg.trans (Finset.sum_eq_zero fun s hs ↦ h0 s (ne_of_mem_of_not_mem hs hts))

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
  refine eq_of_eq_sum hg t (fun s hs ↦ ?_) fun hg0 ↦ by rw [hg0, zero_comp]
  rw [← Category.assoc, h.hom_eq_zero hs.symm (g ≫ h.π Y s), zero_comp]

/-- A morphism to an object of `A t` factors through the component in `A t`. -/
@[simp]
private theorem π_ι_comp {t : T} {X : C} {Y : A t} (g : X ⟶ (F t).obj Y) :
    h.π X t ≫ h.ι X t ≫ g = g := by
  obtain ⟨S, hS⟩ := h.exists_sum_π_ι X
  have hg : g = ∑ s ∈ S, h.π X s ≫ h.ι X s ≫ g := by
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, hS, Category.id_comp]
  refine eq_of_eq_sum hg t (fun s hs ↦ ?_) fun hg0 ↦ by rw [hg0, comp_zero, comp_zero]
  rw [h.hom_eq_zero hs (h.ι X s ≫ g), comp_zero]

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

/-- The value of `component t` at `X` is by definition the chosen component `componentObj X t`. The
morphisms `ι X t` and `π X t` are typed with `componentObj`, and `toComponent` and the units and
counits below with `component`. The proofs that go from one to the other unfold this equality; they
are marked with `component_obj`. -/
private theorem component_obj (t : T) (X : C) : (h.component t).obj X = h.componentObj X t := rfl

/-- The component functor is right adjoint to the inclusion of the factor. -/
noncomputable def adjunctionComponent (t : T) : F t ⊣ h.component t :=
  Adjunction.adjunctionOfEquivRight (h.homEquivRight t) (h.homEquivRight_naturality t)

private theorem adjunctionComponent_counit_app (t : T) (X : C) :
    (h.adjunctionComponent t).counit.app X = h.ι X t := by
  rw [adjunctionComponent, Adjunction.adjunctionOfEquivRight_counit_app]
  exact h.homEquivRight_symm_id t X -- typed through `component_obj`

/-- The projection of an object to its component, as a morphism to the value of the functor
`component t`. -/
private noncomputable def toComponent (t : T) (X : C) : X ⟶ (F t).obj ((h.component t).obj X) :=
  h.π X t

private theorem toComponent_eq (t : T) (X : C) : h.toComponent t X = h.π X t := rfl

@[reassoc (attr := simp)]
private theorem counit_toComponent (t : T) (X : C) :
    (h.adjunctionComponent t).counit.app X ≫ h.toComponent t X = 𝟙 _ := by
  rw [adjunctionComponent_counit_app, toComponent_eq]
  exact h.ι_π X t -- typed through `component_obj`

@[simp]
private theorem toComponent_counit_comp (t : T) {X : C} {Y : A t} (g : X ⟶ (F t).obj Y) :
    h.toComponent t X ≫ (h.adjunctionComponent t).counit.app X ≫ g = g := by
  rw [adjunctionComponent_counit_app, toComponent_eq]
  exact h.π_ι_comp g -- typed through `component_obj`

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

/-- **The component `F t (component t X)` is a direct summand of `X`**: the inclusion followed by
the projection is the identity. The other composite is `projection`. -/
@[reassoc (attr := simp)]
theorem counit_app_comp_unit_app (t : T) (X : C) :
    (h.adjunctionComponent t).counit.app X ≫ (h.componentAdjunction t).unit.app X = 𝟙 _ := by
  rw [componentAdjunction_unit_app]
  exact h.counit_toComponent t X

private theorem unit_comp_counit (t : T) (X : C) :
    (h.componentAdjunction t).unit.app X ≫ (h.adjunctionComponent t).counit.app X =
      h.π X t ≫ h.ι X t := by
  rw [componentAdjunction_unit_app, adjunctionComponent_counit_app, toComponent_eq]
  rfl -- typed through `component_obj`

/-- The component in `A t` of an object from `A t` is isomorphic to that object. -/
noncomputable def compComponentIso (t : T) : F t ⋙ h.component t ≅ 𝟭 (A t) :=
  have := h.full t
  have := h.faithful t
  asIso (h.componentAdjunction t).counit

@[simp]
theorem compComponentIso_hom (t : T) :
    (h.compComponentIso t).hom = (h.componentAdjunction t).counit := (rfl)

@[simp]
theorem compComponentIso_inv (t : T) :
    (h.compComponentIso t).inv = (h.adjunctionComponent t).unit := by
  have := h.faithful t
  rw [← cancel_mono (h.compComponentIso t).hom, Iso.inv_hom_id, compComponentIso_hom]
  ext X
  refine (F t).map_injective ?_
  -- by the triangle identity, `F t` maps the unit to the unit of the other adjunction
  have hu : (F t).map ((h.adjunctionComponent t).unit.app X) =
      (h.componentAdjunction t).unit.app ((F t).obj X) := by
    simpa only [Functor.comp_obj, Functor.id_obj, Category.assoc, counit_app_comp_unit_app,
      Category.comp_id, Category.id_comp] using
      congrArg (· ≫ (h.componentAdjunction t).unit.app ((F t).obj X))
        ((h.adjunctionComponent t).left_triangle_components X)
  simp [hu]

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
@[simp]
theorem projection_app_of_ne {s t : T} (hst : s ≠ t) (X : A s) :
    (h.projection t).app ((F s).obj X) = 0 := by
  rw [projection_app, h.hom_eq_zero hst ((h.componentAdjunction t).unit.app _), zero_comp]

/-- **The projections to the components are orthogonal idempotents** in the centre of `C`. -/
theorem orthogonalIdempotents_projection : OrthogonalIdempotents h.projection where
  idem t := CatCenter.ext _ _ fun X ↦ by
    rw [CatCenter.mul_app, projection_app, Category.assoc, counit_app_comp_unit_app_assoc]
  ortho s t hst := CatCenter.ext _ _ fun X ↦ by
    have h0 : (h.adjunctionComponent s).counit.app X ≫ (h.componentAdjunction t).unit.app X = 0 :=
      h.hom_eq_zero hst _
    rw [CatCenter.mul_app, projection_app, projection_app, Category.assoc, reassoc_of% h0,
      zero_comp, comp_zero, CatCenter.app_zero]

/-- **On every object, a finite sum of the projections to the components is the identity.** -/
theorem exists_sum_projection_app_eq_id (X : C) :
    ∃ S : Finset T, ∑ t ∈ S, (h.projection t).app X = 𝟙 X := by
  simpa only [projection_app, unit_comp_counit] using h.exists_sum_π_ι X

section Iso

variable {B : Type u₃} [Category.{v₃} B] {t : T} {E : B ⥤ A t} {G : B ⥤ C}
include h

/-- If `E : B ⥤ A t` has a right adjoint, for a factor `A t` of an orthogonal decomposition, then so
has every functor `G` isomorphic to `E ⋙ F t`. So `G` preserves colimits. This applies if `G`
identifies `B` with the factor, that is, if `E` is an equivalence. -/
theorem isLeftAdjoint_of_iso [E.IsLeftAdjoint] (e : E ⋙ F t ≅ G) : G.IsLeftAdjoint :=
  have := (h.adjunctionComponent t).isLeftAdjoint
  Functor.isLeftAdjoint_of_iso e

/-- If `E : B ⥤ A t` has a left adjoint, for a factor `A t` of an orthogonal decomposition, then so
has every functor `G` isomorphic to `E ⋙ F t`. So `G` preserves limits. This applies if `G`
identifies `B` with the factor, that is, if `E` is an equivalence. -/
theorem isRightAdjoint_of_iso [E.IsRightAdjoint] (e : E ⋙ F t ≅ G) : G.IsRightAdjoint :=
  have := (h.componentAdjunction t).isRightAdjoint
  Functor.isRightAdjoint_of_iso e

end Iso

end TauCeti.IsOrthogonalDecomposition
