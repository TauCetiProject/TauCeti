/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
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

/-- Construct a finite locally free sheaf on the spectrum of a Dedekind domain from prescribed
local lattices with one common rational presentation outside a finite set. -/
theorem exists_isFiniteLocallyFree_tilde_of_local_lattices {R : CommRingCat.{u}}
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
  obtain ⟨B, ⟨hB, he⟩, _⟩ := existsUnique_isFullLattice_of_finite_modifications K M L hL hfin
  have := Module.IsTorsionFree.trans_faithfulSMul R K V
  have := IsLattice.finite K B
  have := Module.finitePresentation_of_finite R B
  have : Module.Projective R B := Module.Flat.projective_of_finitePresentation
  exact ⟨B, hB, he, IsFullLattice.finrank_eq K B,
    isFiniteLocallyFree_tilde (ModuleCat.of R B)⟩

end TauCeti.AlgebraicGeometry
