/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.FieldTheory.IsSepClosed
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Connected schemes over a separably closed field

Over a separably closed field `k`, connectedness is geometric: a connected `k`-scheme `T` is
geometrically connected. Indeed the spectrum of a field `M` over `k` is geometrically irreducible
over `k`, so the projection `T ×_k Spec M ⟶ T` is open with connected fibres, and `T ×_k Spec M`
is connected because `T` is.

Consequently, for a scheme `X` over `k` and a connected `k`-scheme `T`, for instance the spectrum
of a field extension of `k`, the product `X ×_k T` is connected if and only if `X` is. More
generally, Mathlib's `AlgebraicGeometry.Scheme.Hom.connectedComponentsHomeomorph` identifies the
connected components of `X ×_k T` with those of `X`. No finiteness hypothesis is needed.

## Main results

* `TauCeti.geometricallyConnected_of_isSepClosed`: a connected scheme over a separably closed
  field is geometrically connected.
* `CategoryTheory.IsPullback.connectedSpace_iff_of_isSepClosed`: a scheme `X` over a separably
  closed field `k` is connected if and only if its product with a connected `k`-scheme is.

## References

* [The Stacks Project, Lemma 33.7.6](https://stacks.math.columbia.edu/tag/0363).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti

variable {k : Type u} [Field k] [IsSepClosed k] {T : Scheme.{u}} [ConnectedSpace T]

/-- A connected scheme over a separably closed field is geometrically connected. -/
theorem geometricallyConnected_of_isSepClosed (t : T ⟶ Spec (.of k)) :
    GeometricallyConnected t where
  geometrically_connectedSpace _ _ _ _ fst _ H :=
    have : GeometricallyConnected fst := MorphismProperty.of_isPullback H.flip inferInstance
    have : UniversallyOpen fst := MorphismProperty.of_isPullback H.flip inferInstance
    GeometricallyConnected.connectedSpace fst fst.isOpenMap

/-- **Connectedness does not change under extension of a separably closed field.** Let `X` be a
scheme over a separably closed field `k` and `X'` its product with a connected `k`-scheme `T`, for
instance its base change to a field extension of `k`. Then `X'` is connected if and only if `X`
is. -/
theorem _root_.CategoryTheory.IsPullback.connectedSpace_iff_of_isSepClosed
    {X X' : Scheme.{u}} {t : T ⟶ Spec (.of k)} {p : X ⟶ Spec (.of k)} {p' : X' ⟶ T} {g : X' ⟶ X}
    (H : IsPullback g p' p t) :
    ConnectedSpace X' ↔ ConnectedSpace X := by
  have : GeometricallyConnected g :=
    MorphismProperty.of_isPullback H.flip (geometricallyConnected_of_isSepClosed t)
  have : UniversallyOpen g := MorphismProperty.of_isPullback H.flip inferInstance
  exact ⟨fun _ ↦ g.surjective.connectedSpace g.continuous,
    fun _ ↦ GeometricallyConnected.connectedSpace g g.isOpenMap⟩

end TauCeti
