/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients

/-!
# Examples of representations with compactly supported matrix coefficients

Every representation of a finite discrete group is compact, and so is the zero representation. The
trivial line is compact exactly when the group is compact. Every smooth representation of a
commutative group is compact modulo the centre, so for the noncompact torus `ℚ_pˣ` the trivial
line is compact modulo the centre but not compact.
-/

public section

open Representation

namespace TauCeti

/-- Every representation of a finite discrete group is compact. -/
example {A G V : Type*} [CommSemiring A] [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [AddCommMonoid V] [Module A V] (ρ : Representation A G V) :
    HasCompactMatrixCoefficients ρ :=
  have : IsSmooth ρ := ⟨fun _ ↦ isOpen_discrete _⟩
  inferInstance

/-- The zero representation is compact. -/
example {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    (ρ : Representation A G PUnit) : HasCompactMatrixCoefficients ρ :=
  inferInstance

/-- The trivial line is compact exactly when the group is compact. -/
example {k G : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    HasCompactMatrixCoefficients (trivial k G k) ↔ CompactSpace G :=
  hasCompactMatrixCoefficients_iff_compactSpace_of_isTrivial

/-- **The two compactness conditions differ**: the trivial line of `ℚ_pˣ` is compact modulo the
centre, but not compact. -/
example (p : ℕ) [Fact p.Prime] :
    HasCompactMatrixCoefficientsModCenter (trivial ℂ ℚ_[p]ˣ ℂ) ∧
      ¬HasCompactMatrixCoefficients (trivial ℂ ℚ_[p]ˣ ℂ) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have := hasCompactMatrixCoefficients_iff_compactSpace_of_isTrivial.1 h
  -- The norm of `ℚ_pˣ` is unbounded.
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_norm.comp
    (Units.continuous_val (M := ℚ_[p])))).bddAbove
  obtain ⟨x, hx⟩ := NormedField.exists_lt_norm ℚ_[p] (max C 0)
  have hx0 : x ≠ 0 := norm_pos_iff.1 ((le_max_right C 0).trans_lt hx)
  exact ((le_max_left C 0).trans_lt hx).not_ge (hC ⟨Units.mk0 x hx0, rfl⟩)

end TauCeti
