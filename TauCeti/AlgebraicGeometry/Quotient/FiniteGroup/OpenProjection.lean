/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Affine
import TauCeti.RingTheory.Spectrum.Prime.Action
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Openness of the affine finite-group quotient

The saturation of an open subset of the spectrum under the quotient map is the union of
its translates by the group.
-/

public section

namespace TauCeti.AffineInvariantQuotient

/-- A finite-group quotient of an affine scheme is an open map of topological spaces. -/
theorem isOpenMap_projection (A G : Type*) [CommRing A] [Group G] [Finite G]
    [MulSemiringAction G A] : IsOpenMap (projection A G) := by
  -- View the carrier of Spec A as PrimeSpectrum A to use its continuous group action.
  have h (x y : PrimeSpectrum A) : projection A G x = projection A G y ↔
      x ∈ MulAction.orbit G y := by
    rw [eq_comm, projection_eq_iff_exists_smul, MulAction.mem_orbit_iff]
    exact exists_congr fun _ ↦ eq_comm
  have hq : Topology.IsQuotientMap (fun x : PrimeSpectrum A ↦ projection A G x) :=
    isQuotientMap_projection A G
  let e := hq.orbitRelQuotientHomeomorph h
  have he : (fun x : PrimeSpectrum A ↦ projection A G x) = e ∘ Quotient.mk _ :=
    funext fun x ↦ (hq.orbitRelQuotientHomeomorph_mk h x).symm
  change IsOpenMap (fun x : PrimeSpectrum A ↦ projection A G x)
  rw [he]
  exact (e.isOpenQuotientMap.comp MulAction.isOpenQuotientMap_quotientMk).isOpenMap

end TauCeti.AffineInvariantQuotient
