/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PruferDomain.Projective
public import Mathlib.Algebra.Module.Lattice.Basic

/-!
# Projectivity of lattices over Prüfer domains
-/

public section

/-- A lattice over a Prüfer domain is projective by finite generation and torsion freeness. -/
theorem Submodule.IsLattice.projective {R : Type*} [CommRing R]
    [IsDomain R] [TauCeti.IsPruferDomain R]
    (K : Type*) [Field K] [Algebra R K] [FaithfulSMul R K]
    {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (B : Submodule R V) [Submodule.IsLattice K B] : Module.Projective R B := by
  have := Module.IsTorsionFree.trans_faithfulSMul R K V
  have := Submodule.IsLattice.finite K B
  infer_instance
