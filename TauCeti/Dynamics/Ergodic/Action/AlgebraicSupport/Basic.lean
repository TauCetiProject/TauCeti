/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicSet.Return
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Minimal algebraic sets with positive projected measure

The stabilizer of the base point acts by right translation on the fibers.
On almost every fiber, a translation that sends one point of a minimal
set back into the set sends the whole set into itself.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3, pp. 356–358.
-/

@[expose] public section

open TauCeti MeasureTheory Set MulAction

namespace TauCeti

variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- Minimality among algebraic sets whose images in the orbit have
positive measure. -/
structure IsMinimalAlgebraicSupport (c : G → ι → ℝ) (x : X) (ν : Measure X) (M : Set G) : Prop where
  algebraic : IsAlgebraicSet c M
  positive : ν ((fun g : G ↦ g • x) '' M) ≠ 0
  minimal : ∀ S ⊆ M, IsAlgebraicSet c S → ν ((fun g : G ↦ g • x) '' S) ≠ 0 → S = M

namespace IsMinimalAlgebraicSupport

variable {c : G → ι → ℝ} {x : X} {ν : Measure X} {M : Set G}

/-- Find a minimal support inside a given positive algebraic set. -/
theorem exists_subset [Finite ι] (ha : IsAlgebraicSet c M)
    (hp : ν ((fun g : G ↦ g • x) '' M) ≠ 0) :
    ∃ S ⊆ M, IsMinimalAlgebraicSupport c x ν S := by
  obtain ⟨S, hs, ha, hp, hmin⟩ :=
    ha.exists_minimal (P := fun S ↦ ν ((fun g : G ↦ g • x) '' S) ≠ 0) hp
  exact ⟨S, hs, ha, hp, hmin⟩

variable (hM : IsMinimalAlgebraicSupport c x ν M) (ha : HasAlgebraicTranslates c)

include hM ha

/-- A two-sided translation that returns a set of positive projected measure
preserves the minimal set. -/
theorem mapsTo_of_positive (a b : G)
    (hp : ν ((fun g : G ↦ g • x) '' (M ∩ (fun y ↦ a * y * b) ⁻¹' M)) ≠ 0) :
    MapsTo (fun y ↦ a * y * b) M M := by
  have hpre := TauCeti.hasAlgebraicTranslates_iff.mp ha _ hM.algebraic a b
  have he := hM.minimal _ inter_subset_left (hM.algebraic.inter hpre) hp
  exact fun _ hy ↦ (show _ ∈ M ∩ (fun y ↦ a * y * b) ⁻¹' M by rwa [he]).2

/-- Almost every fiber avoids all exceptional intersections with translates
by the countable stabilizer. -/
theorem ae_mul_right [Countable (stabilizer G x)] :
    ∀ᵐ z ∂ν, ∀ a ∈ M, a • x = z → ∀ b ∈ M, b • x = z →
      ∀ y ∈ M, y * (a⁻¹ * b) ∈ M := by
  have he : ∀ᵐ z ∂ν, ∀ γ : stabilizer G x,
      ∀ a ∈ M, a • x = z → a * γ.val ∈ M → ∀ y ∈ M, y * γ.val ∈ M := by
    rw [ae_all_iff]
    intro γ
    let S := M ∩ (fun y ↦ 1 * y * γ.val) ⁻¹' M
    by_cases hp : ν ((fun g : G ↦ g • x) '' S) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hp] with z hz a ha he hm
      exact (hz ⟨a, ⟨ha, by simpa using hm⟩, he⟩).elim
    exact Filter.Eventually.of_forall fun _ _ _ _ _ y hy ↦ by
      simpa using hM.mapsTo_of_positive ha 1 γ hp hy
  filter_upwards [he] with z hz a hma haz b hmb hbz
  have hg : a⁻¹ * b ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, hbz, ← haz, inv_smul_smul]
  exact hz ⟨_, hg⟩ a hma haz (by simpa using hmb)

end IsMinimalAlgebraicSupport

end TauCeti
