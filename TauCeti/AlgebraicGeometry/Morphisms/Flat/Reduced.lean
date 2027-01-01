/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-!
# Descent of reducedness along flat morphisms

A flat morphism induces faithfully flat local homomorphisms on stalks. Consequently,
reducedness of a source stalk implies reducedness of the corresponding target stalk.
This permits checking reducedness using flat neighbourhoods, in particular étale charts: a scheme
is reduced if each of its points is in the image of a flat morphism from a reduced scheme
(`TauCeti.AlgebraicGeometry.isReduced_of_forall_exists_flat`).

The faithful-flatness argument on stalks follows Mathlib's `epi_of_flat_of_surjective` in
`Mathlib.AlgebraicGeometry.Morphisms.Flat`.
-/

public section

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Reducedness descends along the local homomorphism on stalks of a flat morphism. -/
theorem isReduced_stalk_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    (x : X) [_root_.IsReduced (X.presheaf.stalk x)] :
    _root_.IsReduced (Y.presheaf.stalk (f x)) := by
  algebraize [(f.stalkMap x).hom]
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    f.faithfullyFlat_stalkMap x (Flat.stalkMap f x)
  exact isReduced_of_injective (algebraMap _ (X.presheaf.stalk x))
    (FaithfulSMul.algebraMap_injective _ _)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- **Descent of reducedness.** A scheme is reduced if each of its points is in the image of a flat
morphism from a reduced scheme. -/
theorem isReduced_of_forall_exists_flat {Y : Scheme.{u}}
    (h : ∀ y : Y, ∃ (X : Scheme.{u}) (f : X ⟶ Y), Flat f ∧ y ∈ Set.range f ∧
      _root_.AlgebraicGeometry.IsReduced X) :
    _root_.AlgebraicGeometry.IsReduced Y := by
  have (y : Y) : _root_.IsReduced (Y.presheaf.stalk y) := by
    obtain ⟨X, f, _, ⟨x, rfl⟩, _⟩ := h y
    exact f.isReduced_stalk_of_flat x
  exact isReduced_of_isReduced_stalk Y

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

/-- Reducedness descends along a flat surjective morphism. -/
theorem Scheme.Hom.isReduced_of_flat_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [Surjective f] [IsReduced X] : IsReduced Y :=
  TauCeti.AlgebraicGeometry.isReduced_of_forall_exists_flat fun y ↦
    ⟨X, f, inferInstance, f.surjective y, inferInstance⟩

end AlgebraicGeometry
