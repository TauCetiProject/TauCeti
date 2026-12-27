/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.Prufer
public import Mathlib.RingTheory.DedekindDomain.Basic
import TauCeti.RingTheory.PruferDomain.Dedekind
public import TauCeti.Algebra.Module.Lattice.Family
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Affine vector bundles from local lattices

On a Dedekind domain, the lattice reconstructed from a family of local
lattices is projective of the generic rank. Its associated sheaf gives the bundle on
this affine chart.
-/

public section

open AlgebraicGeometry Submodule

namespace TauCeti.AlgebraicGeometry

universe u

/-- The sheaf associated to a lattice over a Prüfer domain is finite locally free. -/
theorem isFiniteLocallyFree_tilde_of_isLattice {R : CommRingCat.{u}}
    [IsDomain R] [TauCeti.IsPruferDomain R]
    (K : Type*) [Field K] [Algebra R K] [FaithfulSMul R K]
    {V : Type u} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (B : Submodule R V) [IsLattice K B] :
    Scheme.Modules.isFiniteLocallyFree (Spec R) (tilde (ModuleCat.of R B)) := by
  have := IsLattice.finite K B
  have := IsLattice.projective K B
  exact isFiniteLocallyFree_tilde (ModuleCat.of R B)

/-- Construct a finite locally free sheaf on the spectrum of a Dedekind domain from prescribed
local lattices with one common rational presentation outside a finite set. -/
theorem exists_isFullLattice_saturation_primeCompl_eq_and_isFiniteLocallyFree_tilde
    {R : CommRingCat.{u}}
    [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] {V : Type u} [AddCommGroup V] [Module R V] [Module K V]
    [IsScalarTower R K V] (M : Submodule R V) [IsFullLattice K M]
    (L : MaximalSpectrum R → Submodule R V)
    (hL : ∀ p, ∃ B : Submodule R V, IsFullLattice K B ∧
      saturation p.asIdeal.primeCompl B = L p)
    (hfin : {p | saturation p.asIdeal.primeCompl M ≠ L p}.Finite) :
    ∃ B : Submodule R V, IsFullLattice K B ∧
      (∀ p, saturation p.asIdeal.primeCompl B = L p) ∧
      Module.finrank R B = Module.finrank K V ∧
      Scheme.Modules.isFiniteLocallyFree (Spec R) (tilde (ModuleCat.of R B)) := by
  obtain ⟨B, ⟨hB, he⟩, _⟩ := existsUnique_isFullLattice_saturation_primeCompl_eq K M L hL hfin
  exact ⟨B, hB, he, IsFullLattice.finrank_eq K B,
    isFiniteLocallyFree_tilde_of_isLattice K B⟩

end TauCeti.AlgebraicGeometry
