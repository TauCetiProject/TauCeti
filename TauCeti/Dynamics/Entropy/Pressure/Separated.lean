/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure
import TauCeti.Dynamics.TopologicalEntropy.Separated

/-!
# Pressure sums and separated sets

The pressure sums `TauCeti.pressureNetSum` are suprema over dynamical nets, the finite sets of
points with pairwise disjoint closed Bowen balls of radius `ε`. The points of a net are
`(n, ε)`-separated, and `(n, 2 ε)`-separated points form a net. So bounds for the pressure sums give
bounds for the sums of `exp (S_n φ)` over the separated sets in the sense of Bowen. The statements
are in terms of real sums.

## Main results

* `TauCeti.sum_exp_birkhoffSum_le_of_isSeparated`: an upper bound for the pressure sum bounds the
  sums over separated sets at twice the scale.
* `TauCeti.exists_isSeparated_of_lt_pressureNetSum`: a lower bound for the pressure sum gives a
  separated set with a large sum.
-/

public section

open Dynamics Set
open scoped ENNReal

namespace TauCeti

/-- A number below the pressure sum is below the sum over some net. -/
theorem exists_isDynNetIn_of_lt_pressureNetSum {X : Type*} {T : X → X} {φ : X → ℝ} {U : SetRel X X}
    {n : ℕ} {a : ℝ≥0∞} (h : a < pressureNetSum T φ U n) :
    ∃ s : Finset X, IsDynNetIn T univ U n s ∧
      a < ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) := by
  simpa only [pressureNetSum_def, lt_iSup_iff, exists_prop] using h

variable {X : Type*} [PseudoMetricSpace X] {T : X → X} {φ : X → ℝ}

/-- An upper bound for the pressure sum at the scale `ε` bounds the sums over the
`(n, 2 ε)`-separated sets. -/
theorem sum_exp_birkhoffSum_le_of_isSeparated {ε a : ℝ} (ha : 0 ≤ a) {n : ℕ}
    (h : pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n ≤ ENNReal.ofReal a) {s : Finset X}
    (hs : SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ 2 * ε} n) (s : Set X)) :
    ∑ x ∈ s, Real.exp (birkhoffSum T φ n x) ≤ a := by
  have : SetRel.IsSymm {p : X × X | dist p.1 p.2 ≤ ε} :=
    ⟨fun x y h ↦ by simpa [dist_comm] using h⟩
  have hnet : IsDynNetIn T univ {p | dist p.1 p.2 ≤ ε} n s := by
    refine isDynNetIn_of_isSeparated (subset_univ _) (hs.mono_left (dynEntourage_monotone T n ?_))
    rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    simp only [mem_ofPred_eq] at hxy hyz ⊢
    linarith [dist_triangle x y z]
  have := hnet.sum_le_pressureNetSum.trans h
  rwa [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _,
    ENNReal.ofReal_le_ofReal_iff ha] at this

/-- If the pressure sum at the scale `ε` exceeds `a`, some `(n, ε)`-separated set has a sum
exceeding `a`. -/
theorem exists_isSeparated_of_lt_pressureNetSum {ε a : ℝ} {n : ℕ}
    (h : ENNReal.ofReal a < pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n) :
    ∃ s : Finset X, SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ ε} n) (s : Set X) ∧
      a < ∑ x ∈ s, Real.exp (birkhoffSum T φ n x) := by
  obtain ⟨s, hs, hlt⟩ := exists_isDynNetIn_of_lt_pressureNetSum h
  refine ⟨s, fun x hx y hy hne hxy ↦ ?_, ?_⟩
  · have hxy' := mem_dynEntourage.1 hxy
    refine Set.disjoint_left.1 (hs.2 hx hy hne) hxy (mem_dynEntourage.2 fun k hk ↦ ?_)
    simpa using dist_nonneg.trans (hxy' k hk)
  · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1

end TauCeti
