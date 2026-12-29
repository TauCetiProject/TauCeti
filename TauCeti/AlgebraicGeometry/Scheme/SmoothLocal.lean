/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent

/-!
# Properties of schemes local in the smooth topology

A property `P` of schemes is *local in the smooth topology* if, for every family of smooth morphisms
`Uᵢ ⟶ X` that is jointly surjective, `X` has `P` exactly when every `Uᵢ` has `P`. Equivalently, `P`
passes from `X` to every scheme smooth over `X`, and `X` has `P` as soon as each of its points is in
the image of a smooth morphism from a scheme with `P`. The class `IsSmoothLocal` records these two
conditions, which do not mention families; `IsSmoothLocal.iff_forall` is the statement for families.

Being reduced, being locally Noetherian and being regular are local in the smooth topology. They
ascend along smooth morphisms and descend along flat ones, using for local Noetherianity that smooth
morphisms are open.

## Main declarations

* `TauCeti.AlgebraicGeometry.IsSmoothLocal`: properties of schemes local in the smooth topology.
* `TauCeti.AlgebraicGeometry.IsSmoothLocal.iff_forall`: the characterization by jointly surjective
  families of smooth morphisms.
* `TauCeti.AlgebraicGeometry.IsSmoothLocal.iff_of_smooth_of_surjective`: invariance along a smooth
  surjective morphism.
* `TauCeti.AlgebraicGeometry.IsSmoothLocal.isReduced`,
  `TauCeti.AlgebraicGeometry.IsSmoothLocal.isLocallyNoetherian`,
  `TauCeti.AlgebraicGeometry.IsSmoothLocal.isRegular`: the three examples.

## References

* [Stacks Project, Remark 100.7.3](https://stacks.math.columbia.edu/tag/04YH)
* [Stacks Project, Lemma 35.18.4](https://stacks.math.columbia.edu/tag/036D)
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u v

/-- A property `P` of schemes is *local in the smooth topology* if it passes to schemes smooth over
a scheme with `P`, and a scheme has `P` as soon as each of its points is in the image of a smooth
morphism from a scheme with `P`. See `IsSmoothLocal.iff_forall` for the formulation with coverings.
-/
class IsSmoothLocal (P : ObjectProperty Scheme.{u}) : Prop where
  /-- A scheme smooth over a scheme with `P` has `P`. -/
  of_smooth {U X : Scheme.{u}} (f : U ⟶ X) [Smooth f] (hX : P X) : P U
  /-- A scheme covered by the images of smooth morphisms from schemes with `P` has `P`. -/
  of_forall_exists {X : Scheme.{u}}
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (f : U ⟶ X), Smooth f ∧ x ∈ Set.range f ∧ P U) : P X

namespace IsSmoothLocal

variable {P Q : ObjectProperty Scheme.{u}}

/-- A smooth-local property descends along a smooth surjective morphism. -/
theorem of_smooth_of_surjective [IsSmoothLocal P] {U X : Scheme.{u}} (f : U ⟶ X) [Smooth f]
    [Surjective f] (hU : P U) : P X :=
  of_forall_exists fun x ↦ ⟨U, f, inferInstance, f.surjective x, hU⟩

/-- The source of a smooth surjective morphism has a smooth-local property exactly when the target
does. -/
theorem iff_of_smooth_of_surjective [IsSmoothLocal P] {U X : Scheme.{u}} (f : U ⟶ X) [Smooth f]
    [Surjective f] : P U ↔ P X :=
  ⟨of_smooth_of_surjective f, of_smooth f⟩

/-- **Locality for smooth coverings.** For a smooth-local property `P` and a jointly surjective
family of smooth morphisms `Uᵢ ⟶ X`, the scheme `X` has `P` exactly when every `Uᵢ` does. -/
theorem iff_forall [IsSmoothLocal P] {X : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ X) [∀ i, Smooth (f i)] (hf : ∀ x : X, ∃ i, x ∈ Set.range (f i)) :
    P X ↔ ∀ i, P (U i) := by
  refine ⟨fun hX i ↦ of_smooth (f i) hX, fun hU ↦ of_forall_exists fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hf x
  exact ⟨U i, f i, inferInstance, hi, hU i⟩

/-- A property that can be checked on every jointly surjective family of smooth morphisms, indexed
by a type in the universe of the schemes, is smooth-local. -/
theorem of_iff_forall
    (h : ∀ ⦃X : Scheme.{u}⦄ ⦃ι : Type u⦄ (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X),
      (∀ i, Smooth (f i)) → (∀ x : X, ∃ i, x ∈ Set.range (f i)) → (P X ↔ ∀ i, P (U i))) :
    IsSmoothLocal P where
  of_smooth {U X} f _ hX := by
    -- Cover `X` by `f : U ⟶ X` and the identity.
    let V : ULift.{u} Bool → Scheme.{u} := fun b ↦ bif b.down then U else X
    let g : ∀ b, V b ⟶ X := fun
      | ⟨true⟩ => f
      | ⟨false⟩ => 𝟙 X
    have hg : ∀ b, Smooth (g b) := by
      rintro ⟨_ | _⟩
      exacts [inferInstanceAs (Smooth (𝟙 X)), inferInstanceAs (Smooth f)]
    exact (h V g hg fun x ↦ ⟨⟨false⟩, (𝟙 X : X ⟶ X).surjective x⟩).1 hX ⟨true⟩
  of_forall_exists {X} hX := by
    choose U f hf hmem hU using hX
    exact (h U f hf fun x ↦ ⟨x, hmem x⟩).2 hU

/-- A smooth-local property is invariant under isomorphism. -/
instance (priority := low) isClosedUnderIsomorphisms [IsSmoothLocal P] :
    P.IsClosedUnderIsomorphisms where
  of_iso e hX := of_smooth e.inv hX

/-- The conjunction of two smooth-local properties is smooth-local. -/
instance inf [IsSmoothLocal P] [IsSmoothLocal Q] : IsSmoothLocal (P ⊓ Q) where
  of_smooth f _ hX := ⟨of_smooth f hX.1, of_smooth f hX.2⟩
  of_forall_exists h := by
    choose U f hf hmem hU using h
    exact ⟨of_forall_exists fun x ↦ ⟨U x, f x, hf x, hmem x, (hU x).1⟩,
      of_forall_exists fun x ↦ ⟨U x, f x, hf x, hmem x, (hU x).2⟩⟩

/-- Being reduced is local in the smooth topology. -/
instance isReduced : IsSmoothLocal.{u} _root_.AlgebraicGeometry.IsReduced where
  of_smooth f _ _ := f.isReduced_of_smooth
  of_forall_exists h := by
    refine isReduced_of_forall_exists_flat fun x ↦ ?_
    obtain ⟨U, f, _, hx, hU⟩ := h x
    exact ⟨U, f, inferInstance, hx, hU⟩

/-- Being locally Noetherian is local in the smooth topology. -/
instance isLocallyNoetherian : IsSmoothLocal.{u} IsLocallyNoetherian where
  of_smooth f _ _ := LocallyOfFiniteType.isLocallyNoetherian f
  of_forall_exists h := by
    refine isLocallyNoetherian_of_forall_exists_flat fun x ↦ ?_
    obtain ⟨U, f, _, hx, hU⟩ := h x
    exact ⟨U, f, inferInstance, f.isOpenMap, hx, hU⟩

/-- Being regular is local in the smooth topology (Stacks, Lemma 35.18.4 (036D)). -/
@[stacks 036D]
instance isRegular : IsSmoothLocal.{u} IsRegular where
  of_smooth f _ _ := .of_smooth f
  of_forall_exists {X} h := by
    have : IsLocallyNoetherian X := of_forall_exists fun x ↦ by
      obtain ⟨U, f, hf, hx, hU⟩ := h x
      exact ⟨U, f, hf, hx, hU.toIsLocallyNoetherian⟩
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨U, f, _, ⟨y, rfl⟩, _⟩ := h x
    exact f.isRegularLocalRing_stalk_of_flat y

end IsSmoothLocal

end TauCeti.AlgebraicGeometry
