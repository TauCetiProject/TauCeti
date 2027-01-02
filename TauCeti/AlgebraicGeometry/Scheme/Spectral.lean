/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.Topology.Spectral.LocallyProConstructible

/-!
# Spectral topology of schemes

The underlying space of every scheme is locally spectral. Its affine opens give spectral open
neighbourhoods, and every morphism is locally spectral. In particular, a quasi-compact
morphism that lifts specialization pairs is a quotient map.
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

/-- Every scheme morphism is locally spectral on underlying spaces. -/
theorem Hom.isLocallySpectralMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    TauCeti.IsLocallySpectralMap f := by
  refine TauCeti.IsLocallySpectralMap.of_forall_exists fun x ↦ ?_
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f x) trivial
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V) (x := x) hxV
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  refine ⟨U, V, hUV, U.isOpen, V.isOpen, hxU, inferInstanceAs (QuasiSeparatedSpace U.toScheme), ?_⟩
  have heq : Set.MapsTo.restrict f U V hUV = ⇑(f.resLE V U hUV) :=
    funext fun z ↦ Subtype.ext (f.coe_resLE_apply hUV z).symm
  rw [heq]
  exact (f.resLE V U hUV).isSpectralMap

/-- A quasi-compact scheme morphism lifting specialization pairs is a quotient map for
the Zariski topology. No quasi-separatedness is required. -/
theorem Hom.isQuotientMap_of_liftsSpecializationPairs
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (hf : TauCeti.LiftsSpecializationPairs f) :
    Topology.IsQuotientMap f :=
  hf.isQuotientMap X.isLocallySpectralSpace Y.isLocallySpectralSpace f.isLocallySpectralMap
    f.isSpectralMap

end AlgebraicGeometry.Scheme
