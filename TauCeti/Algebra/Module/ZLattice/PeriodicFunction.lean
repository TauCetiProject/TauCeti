/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Ring.Periodic
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Continuous functions periodic under a lattice

A continuous function on a finite-dimensional real vector space which is periodic under the lattice
spanned by a basis is bounded (`ZSpan.exists_norm_le_of_periodic`), because the closure of the
fundamental domain is compact and its translates by the lattice cover the space.
-/

public section

open Function Module Set Submodule

/-- A continuous function on `V`, periodic under the lattice spanned by a basis, is bounded. -/
theorem ZSpan.exists_norm_le_of_periodic {ι V W : Type*} [Finite ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] (b : Basis ι ℝ V) {p : V → W} (hp : Continuous p)
    (hper : ∀ a ∈ span ℤ (range b), Periodic p a) : ∃ C, ∀ x, ‖p x‖ ≤ C := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨C, -, hC⟩ := (fundamentalDomain_isBounded b).isCompact_closure.exists_norm_le_of_periodic
    (Λ := (span ℤ (range b)).toAddSubgroup) hp.continuousOn hper fun x _ ↦ by
      obtain ⟨a, ha, -⟩ := exist_unique_vadd_mem_fundamentalDomain b x
      exact mem_add.2 ⟨-a, neg_mem a.property, a + x, subset_closure ha, neg_add_cancel_left _ _⟩
  exact ⟨C, hC⟩
