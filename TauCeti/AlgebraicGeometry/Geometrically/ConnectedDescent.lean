/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Descent of geometric connectedness

Geometric connectedness of the fibres of a morphism `f : X ⟶ S` can be checked after a surjective
base change `T ⟶ S`
(`AlgebraicGeometry.GeometricallyConnected.of_isPullback_of_surjective`). In particular, for an
arbitrary base change `g : T ⟶ S`, the fibre of `X ×_S T` at a point `t` is geometrically connected
exactly when the fibre of `X` at `g t` is
(`AlgebraicGeometry.geometricallyConnected_fiberToSpecResidueField_iff_of_isPullback`): the locus of
geometrically connected fibres is compatible with base change.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X S X' T : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {g' : X' ⟶ X} {f' : X' ⟶ T}

/-- **Geometric connectedness descends along surjective base change.** A field-valued point
`Spec K ⟶ S` lifts to `T` after a field extension `M / K`, and `X ×_S Spec M` surjects onto
`X ×_S Spec K`. -/
theorem GeometricallyConnected.of_isPullback_of_surjective (h : IsPullback g' f' f g)
    [Surjective g] [hf' : GeometricallyConnected f'] : GeometricallyConnected f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  -- A field `M` over `K` with a point of `T` above `y`: a residue field of `Spec K ×_S T`.
  obtain ⟨z⟩ : Nonempty (pullback y g : Scheme.{u}) := (pullback.fst y g).surjective.nonempty
  let M : Type u := (pullback y g).residueField z
  let m : Spec (.of M) ⟶ pullback y g := (pullback y g).fromSpecResidueField z
  let a : Spec (.of M) ⟶ Spec (.of K) := m ≫ pullback.fst y g
  let b : Spec (.of M) ⟶ T := m ≫ pullback.snd y g
  have hab : b ≫ g = a ≫ y := by simp [a, b, pullback.condition]
  have hM : ConnectedSpace (pullback f' b : Scheme.{u}) :=
    pullback_of_geometrically GeometricallyConnected.geometrically_connectedSpace _ _
  -- `X' ×_T Spec M = X ×_S Spec M = X_K ×_K Spec M`.
  have H : IsPullback (pullback.fst f' b ≫ g') (pullback.snd f' b) f (a ≫ y) :=
    hab ▸ (IsPullback.of_hasPullback f' b).paste_horiz h
  have H' := IsPullback.of_right' H (IsPullback.of_hasPullback f y)
  have : Surjective a := ⟨fun x ↦ ⟨IsLocalRing.closedPoint M, Subsingleton.elim _ _⟩⟩
  have hs := MorphismProperty.of_isPullback (P := @Surjective) H'.flip ‹_›
  exact hs.surj.connectedSpace (Scheme.Hom.continuous _)

/-- The fibre of a base change `f' : X ×_S T ⟶ T` at `t` is geometrically connected exactly when
the fibre of `f : X ⟶ S` at the image of `t` is. -/
theorem geometricallyConnected_fiberToSpecResidueField_iff_of_isPullback
    (h : IsPullback g' f' f g) (t : T) :
    GeometricallyConnected (f'.fiberToSpecResidueField t) ↔
      GeometricallyConnected (f.fiberToSpecResidueField (g t)) := by
  have H := isPullback_fiberToSpecResidueField_of_isPullback h t
  refine ⟨fun hc ↦ ?_, fun hc ↦ MorphismProperty.of_isPullback H hc⟩
  have : Surjective (Spec.map (g.residueFieldMap t)) :=
    ⟨fun x ↦ ⟨IsLocalRing.closedPoint (T.residueField t), Subsingleton.elim _ _⟩⟩
  exact GeometricallyConnected.of_isPullback_of_surjective (hf' := hc) H

end AlgebraicGeometry
