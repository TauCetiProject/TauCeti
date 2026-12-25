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
* `TauCeti.sum_exp_birkhoffSum_le_mul_sum_of_isDynCoverOf`: for a potential of bounded distortion,
  the sum over a separated set is at most a constant times the sum over a spanning set at half the
  scale.
-/

public section

open Dynamics Set
open scoped ENNReal

namespace TauCeti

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
    refine Set.disjoint_left.1 (hs.2 hx hy hne) (SetRel.mem_ball.2 (SetRel.mem_inv.2 hxy))
      (SetRel.mem_ball.2 (SetRel.mem_inv.2 (mem_dynEntourage.2 fun k hk ↦ ?_)))
    simpa using dist_nonneg.trans (hxy' k hk)
  · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1

/-- Suppose that `S_n φ` varies by at most `K` between points whose orbits stay `ρ`-close for `n`
steps. Then the sum of `exp (S_n φ)` over a `(n, 2 ρ)`-separated subset of `F` is at most `exp K`
times the sum over a set that `(n, ρ)`-spans `F`. -/
theorem sum_exp_birkhoffSum_le_mul_sum_of_isDynCoverOf {ρ K : ℝ} {n : ℕ} {F : Set X}
    (hK : ∀ x y : X, (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ ρ) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K)
    {E s : Finset X} (hEF : (E : Set X) ⊆ F)
    (hE : SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ 2 * ρ} n) (E : Set X))
    (hs : IsDynCoverOf T F {p | dist p.1 p.2 ≤ ρ} n (s : Set X)) :
    ∑ y ∈ E, Real.exp (birkhoffSum T φ n y) ≤
      Real.exp K * ∑ y ∈ s, Real.exp (birkhoffSum T φ n y) := by
  classical
  choose! e he hd using fun y (hy : y ∈ E) ↦ hs (hEF hy)
  simp only [mem_dynEntourage, mem_ofPred_eq] at hd
  -- Points of `E` followed by the same point of `s` are `2 ρ`-close, hence equal.
  have hinj : (E : Set X).InjOn e := fun y hy y' hy' h ↦ by_contra fun hne ↦
    hE hy hy' hne <| mem_dynEntourage.2 fun i hi ↦ by
      have h₁ := hd y hy i hi
      have h₂ := hd y' hy' i hi
      rw [← h] at h₂
      exact (dist_triangle_right _ _ _).trans (by linarith)
  calc ∑ y ∈ E, Real.exp (birkhoffSum T φ n y)
      ≤ ∑ y ∈ E, Real.exp K * Real.exp (birkhoffSum T φ n (e y)) :=
        Finset.sum_le_sum fun y hy ↦ by
          rw [← Real.exp_add, add_comm]
          exact Real.exp_le_exp.2 (hK _ _ (hd y hy))
    _ ≤ _ := by
        rw [← Finset.mul_sum, ← Finset.sum_image
          (f := fun y ↦ Real.exp (birkhoffSum T φ n y)) hinj]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.2 he) fun _ _ _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le

end TauCeti
