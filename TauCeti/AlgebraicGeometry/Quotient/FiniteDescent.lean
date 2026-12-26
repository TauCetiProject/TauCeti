/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Quotient.Affine
public import TauCeti.RingTheory.Finiteness.Comp

/-!
# Finiteness of morphisms out of an affine invariant quotient

A map from the invariant spectrum to a Noetherian affine scheme is finite when its
composite with the invariant projection is finite. The invariant coordinate ring embeds
as a submodule of the finite module of functions on the original affine scheme.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace TauCeti.AffineInvariantQuotient

variable (A : Type u) (G : Type v) [CommRing A] [Monoid G] [MulSemiringAction G A]

/-- A morphism from an invariant spectrum to a Noetherian affine target is finite if its
composition with the quotient projection is finite. -/
theorem isFinite_of_projection_comp {R : Type u} [CommRing R] [IsNoetherianRing R]
    (f : quotient A G ⟶ Spec (.of R)) (h : IsFinite (projection A G ≫ f)) : IsFinite f := by
  let φ := Spec.preimage f
  let ι := CommRingCat.ofHom (algebraMap (FixedPoints.subring A G) A)
  have hf : IsFinite (Spec.map (φ ≫ ι)) := by
    rw [Spec.map_comp, Spec.map_preimage]
    simpa only [projection_def] using h
  rw [← Spec.map_preimage f, IsFinite.SpecMap_iff]
  exact RingHom.Finite.of_comp_finite_of_injective (g := ι.hom) Subtype.val_injective
    ((IsFinite.SpecMap_iff _).mp hf)

end TauCeti.AffineInvariantQuotient
