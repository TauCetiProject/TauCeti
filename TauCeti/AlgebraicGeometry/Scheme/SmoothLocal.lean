/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent

/-!
# Properties of schemes local in the smooth topology

A property `P` of schemes is *local in the smooth topology* if, for every family of smooth morphisms
`Uᵢ ⟶ X` that is jointly surjective, `X` has `P` exactly when every `Uᵢ` has `P`. This is Mathlib's
`ObjectProperty.IsLocal` for the precoverage `Scheme.precoverage @Smooth`, abbreviated here to
`IsSmoothLocal`. Equivalently, `P` passes from `X` to every scheme smooth over `X`, and `X` has `P`
as soon as each of its points is in the image of a smooth morphism from a scheme with `P`.

Being reduced, being locally Noetherian and being regular are local in the smooth topology. They
ascend along smooth morphisms and descend along flat ones, using for local Noetherianity that smooth
morphisms are open.

## Main declarations

* `TauCeti.AlgebraicGeometry.IsSmoothLocal`: properties of schemes local in the smooth topology.
* `TauCeti.AlgebraicGeometry.IsSmoothLocal.iff_forall`: the characterization by jointly surjective
  families of smooth morphisms.
* `TauCeti.AlgebraicGeometry.IsSmoothLocal.of_smooth`,
  `TauCeti.AlgebraicGeometry.IsSmoothLocal.of_forall_exists`,
  `TauCeti.AlgebraicGeometry.IsSmoothLocal.of_smooth_of_forall_exists`: the characterization by
  single smooth morphisms.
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

/-- A property `P` of schemes is *local in the smooth topology* if, for every jointly surjective
family of smooth morphisms `Uᵢ ⟶ X`, the scheme `X` has `P` exactly when every `Uᵢ` has `P`. This is
Mathlib's `ObjectProperty.IsLocal` for the precoverage of such families. -/
abbrev IsSmoothLocal (P : ObjectProperty Scheme.{u}) : Prop :=
  P.IsLocal (Scheme.precoverage @Smooth)

namespace IsSmoothLocal

variable {P : ObjectProperty Scheme.{u}}

/-- **Locality for smooth coverings.** For a smooth-local property `P` and a jointly surjective
family of smooth morphisms `Uᵢ ⟶ X`, the scheme `X` has `P` exactly when every `Uᵢ` does. -/
theorem iff_forall [IsSmoothLocal P] {X : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ X) [∀ i, Smooth (f i)] (hf : ∀ x : X, ∃ i, x ∈ Set.range (f i)) :
    P X ↔ ∀ i, P (U i) :=
  (P.iff_of_presieve ((Scheme.ofArrows_mem_precoverage_iff @Smooth).2 ⟨hf, ‹_›⟩)).trans
    ⟨fun h i ↦ h (.mk i), fun h _ _ ⟨i⟩ ↦ h i⟩

/-- A scheme has a smooth-local property `P` as soon as each of its points is in the image of a
smooth morphism from a scheme with `P`. -/
theorem of_forall_exists [IsSmoothLocal P] {X : Scheme.{u}}
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (f : U ⟶ X), Smooth f ∧ x ∈ Set.range f ∧ P U) : P X := by
  choose U f hf hmem hU using h
  exact (iff_forall f fun x ↦ ⟨x, hmem x⟩).2 hU

/-- A scheme smooth over a scheme with a smooth-local property `P` has `P`. -/
theorem of_smooth [IsSmoothLocal P] {U X : Scheme.{u}} (f : U ⟶ X) [Smooth f] (hX : P X) :
    P U :=
  -- Cover `X` by the identity and `f`; the latter is the component `none`.
  (P.iff_of_zeroHypercover
    ((Scheme.Hom.cover.{u, 0} (P := @Smooth) (𝟙 X) inferInstance).add f)).1 hX none

/-- A property of schemes is smooth-local if it passes to schemes smooth over a scheme with the
property, and a scheme has it as soon as each of its points is in the image of a smooth morphism
from a scheme with the property. -/
theorem of_smooth_of_forall_exists
    (hsmooth : ∀ ⦃U X : Scheme.{u}⦄ (f : U ⟶ X) [Smooth f], P X → P U)
    (hexists : ∀ ⦃X : Scheme.{u}⦄,
      (∀ x : X, ∃ (U : Scheme.{u}) (f : U ⟶ X), Smooth f ∧ x ∈ Set.range f ∧ P U) → P X) :
    IsSmoothLocal P := by
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hX ↦ hsmooth e.inv hX⟩
  refine .mk_of_zeroHypercover fun X 𝒰 ↦ ?_
  obtain ⟨hsurj, hf⟩ := (Scheme.ofArrows_mem_precoverage_iff _).1 𝒰.mem₀
  refine ⟨fun hX i ↦ have := hf i; hsmooth (𝒰.f i) hX, fun hU ↦ hexists fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hsurj x
  exact ⟨𝒰.X i, 𝒰.f i, hf i, hi, hU i⟩

/-- The source of a smooth surjective morphism has a smooth-local property exactly when the target
does. -/
theorem iff_of_smooth_of_surjective [IsSmoothLocal P] {U X : Scheme.{u}} (f : U ⟶ X) [Smooth f]
    [Surjective f] : P U ↔ P X :=
  ⟨fun hU ↦ of_forall_exists fun x ↦ ⟨U, f, inferInstance, f.surjective x, hU⟩, of_smooth f⟩

/-- A smooth-local property descends along a smooth surjective morphism. -/
theorem of_smooth_of_surjective [IsSmoothLocal P] {U X : Scheme.{u}} (f : U ⟶ X) [Smooth f]
    [Surjective f] (hU : P U) : P X :=
  (iff_of_smooth_of_surjective f).1 hU

/-- Being reduced is local in the smooth topology. -/
instance isReduced : IsSmoothLocal.{u} _root_.AlgebraicGeometry.IsReduced :=
  of_smooth_of_forall_exists (fun _ _ f _ _ ↦ f.isReduced_of_smooth) fun X h ↦ by
    refine isReduced_of_forall_exists_flat fun x ↦ ?_
    obtain ⟨U, f, _, hx, hU⟩ := h x
    exact ⟨U, f, inferInstance, hx, hU⟩

/-- Being locally Noetherian is local in the smooth topology. -/
instance isLocallyNoetherian : IsSmoothLocal.{u} IsLocallyNoetherian :=
  of_smooth_of_forall_exists (fun _ _ f _ _ ↦ LocallyOfFiniteType.isLocallyNoetherian f)
    fun X h ↦ by
      refine isLocallyNoetherian_of_forall_exists_flat fun x ↦ ?_
      obtain ⟨U, f, _, hx, hU⟩ := h x
      exact ⟨U, f, inferInstance, f.isOpenMap, hx, hU⟩

/-- Being regular is local in the smooth topology (Stacks, Lemma 35.18.4 (036D)). -/
@[stacks 036D]
instance isRegular : IsSmoothLocal.{u} IsRegular :=
  of_smooth_of_forall_exists (fun _ _ f _ _ ↦ .of_smooth f) fun X h ↦ by
    refine isRegular_of_forall_exists_flat fun x ↦ ?_
    obtain ⟨U, f, _, hx, hU⟩ := h x
    exact ⟨U, f, inferInstance, f.isOpenMap, hx, hU⟩

end IsSmoothLocal

end TauCeti.AlgebraicGeometry
