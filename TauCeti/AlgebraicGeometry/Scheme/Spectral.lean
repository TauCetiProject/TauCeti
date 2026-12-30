/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.Topology.Spectral.LocallySpectral

/-!
# Spectral topology of schemes

The underlying space of every scheme is locally spectral. Its affine opens give spectral open
neighbourhoods, so results about locally spectral spaces apply directly to schemes.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme

/-- The underlying topological space of a scheme is locally spectral. -/
theorem isLocallySpectralSpace (X : Scheme.{u}) : TauCeti.IsLocallySpectralSpace X :=
  TauCeti.isLocallySpectralSpace_iff.mpr fun x ↦ by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let e : U ≃ₜ PrimeSpectrum Γ(X, U) := hU.isoSpec.hom.homeomorph
    have : CompactSpace U := e.symm.compactSpace
    exact ⟨U, U.isOpen, hxU, e.isOpenEmbedding.spectralSpace⟩

end AlgebraicGeometry.Scheme
