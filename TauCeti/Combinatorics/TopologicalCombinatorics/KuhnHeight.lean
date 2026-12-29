/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Geometry.Convex.Polytope.LowerFace
import Mathlib.Tactic.Linarith

/-!
# Quadratic heights inducing the Kuhn triangulation

For a tuple `x` with partial sums `zⱼ = x₀ + ⋯ + xⱼ`, let `kuhnHeight x` be
`∑ j, zⱼ ^ 2 + ∑ i, ∑ j, (zᵢ - zⱼ) ^ 2`. On integer tuples with nonnegative coordinates and a given
sum these heights induce the Kuhn triangulation: two integer points lie in a common staircase cell
exactly when all partial sums of one exceed those of the other by `0` or `1`.

This file proves that the points of a lower face have this property, in a form that applies to every
translate of the integer points, to subsets such as the integer points of a face of the simplex,
and to all small perturbations of the heights. So one height function induces canonical
triangulations on several translated dilates of a simplex at once, and still does so after a
perturbation that makes the lower faces affinely independent.

The reason is discrete midpoint convexity. If `x` and `x + d` violate the property, rounding the
partial sums of their midpoint down and up gives `x + e` and `x + (d - e)`, whose total height is
smaller by at least `2` (`TauCeti.TopologicalCombinatorics.exists_kuhnHeight_add_add_two_le`).

## Main definitions

* `TauCeti.TopologicalCombinatorics.kuhnHeight`: the sum of the squares of the partial sums and of
  their differences.

## Main statements

* `TauCeti.TopologicalCombinatorics.exists_kuhnHeight_add_add_two_le`: discrete midpoint convexity.
* `Set.IsLowerFace.prefixSum_eq_zero_or_of_abs_sub_kuhnHeight_lt`: the partial sums of the
  difference of two points of a lower face are all `0` or `1`, or all `0` or `-1`.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Theorem 2.4
  for the heights.
* K. Murota, *Discrete Convex Analysis*, SIAM (2003), Chapter 7, for discrete midpoint convexity.
-/

public section

open Finset

namespace TauCeti.TopologicalCombinatorics

variable {R : Type*} {n : ℕ}

/-- The sum of the squares of the partial sums `x₀ + ⋯ + xⱼ` of a tuple and of the squares of their
differences. -/
def kuhnHeight [Ring R] (x : Fin n → R) : R :=
  ∑ j : Fin n, prefixSum (j.val + 1) x ^ 2 +
    ∑ i : Fin n, ∑ j : Fin n, (prefixSum (i.val + 1) x - prefixSum (j.val + 1) x) ^ 2

/-- The defining formula of `kuhnHeight`. -/
theorem kuhnHeight_def [Ring R] (x : Fin n → R) :
    kuhnHeight x = ∑ j : Fin n, prefixSum (j.val + 1) x ^ 2 +
      ∑ i : Fin n, ∑ j : Fin n, (prefixSum (i.val + 1) x - prefixSum (j.val + 1) x) ^ 2 := (rfl)

/-- Moving `x` and `x + d` towards each other by `e` lowers their total height by a sum of integers
that does not depend on `x`. -/
private theorem kuhnHeight_add_kuhnHeight [CommRing R] (x : Fin n → R) (d e : Fin n → ℤ) :
    kuhnHeight x + kuhnHeight (x + Int.cast ∘ d) =
      kuhnHeight (x + Int.cast ∘ e) + kuhnHeight (x + Int.cast ∘ (d - e)) +
        ((∑ j : Fin n, 2 * (prefixSum (j.val + 1) e *
              (prefixSum (j.val + 1) d - prefixSum (j.val + 1) e)) +
          ∑ i : Fin n, ∑ j : Fin n, 2 * ((prefixSum (i.val + 1) e - prefixSum (j.val + 1) e) *
              ((prefixSum (i.val + 1) d - prefixSum (i.val + 1) e) -
                (prefixSum (j.val + 1) d - prefixSum (j.val + 1) e))) : ℤ) : R) := by
  have hcast (k : ℕ) (f : Fin n → ℤ) :
      prefixSum k (x + Int.cast ∘ f) = prefixSum k x + (prefixSum k f : ℤ) := by
    rw [prefixSum_add, Int.cast_prefixSum]
    rfl
  have h₁ : ∑ j : Fin n, prefixSum (j.val + 1) x ^ 2 +
      ∑ j : Fin n, prefixSum (j.val + 1) (x + Int.cast ∘ d) ^ 2 =
      ∑ j : Fin n, prefixSum (j.val + 1) (x + Int.cast ∘ e) ^ 2 +
      ∑ j : Fin n, prefixSum (j.val + 1) (x + Int.cast ∘ (d - e)) ^ 2 +
      ∑ j : Fin n, 2 * (((prefixSum (j.val + 1) e : ℤ) : R) *
        ((prefixSum (j.val + 1) d : ℤ) - (prefixSum (j.val + 1) e : ℤ))) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [hcast, prefixSum_sub, Int.cast_sub]
    ring
  have h₂ : ∑ i : Fin n, ∑ j : Fin n, (prefixSum (i.val + 1) x - prefixSum (j.val + 1) x) ^ 2 +
      ∑ i : Fin n, ∑ j : Fin n, (prefixSum (i.val + 1) (x + Int.cast ∘ d) -
        prefixSum (j.val + 1) (x + Int.cast ∘ d)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (prefixSum (i.val + 1) (x + Int.cast ∘ e) -
        prefixSum (j.val + 1) (x + Int.cast ∘ e)) ^ 2 +
      ∑ i : Fin n, ∑ j : Fin n, (prefixSum (i.val + 1) (x + Int.cast ∘ (d - e)) -
        prefixSum (j.val + 1) (x + Int.cast ∘ (d - e))) ^ 2 +
      ∑ i : Fin n, ∑ j : Fin n, 2 *
        ((((prefixSum (i.val + 1) e : ℤ) : R) - (prefixSum (j.val + 1) e : ℤ)) *
          (((prefixSum (i.val + 1) d : ℤ) - (prefixSum (i.val + 1) e : ℤ)) -
            ((prefixSum (j.val + 1) d : ℤ) - (prefixSum (j.val + 1) e : ℤ)))) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [hcast, prefixSum_sub, Int.cast_sub]
    ring
  simp only [kuhnHeight_def, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  linear_combination h₁ + h₂

/-- The gain in `kuhnHeight_add_kuhnHeight` when the partial sums of `e` are the halves of those of
`d`, rounded down: every summand is nonnegative, and one of them is at least `2`. -/
private theorem two_le_sum_add_sum_of_not {d : Fin n → ℤ} (hd : ∑ i, d i = 0)
    (hne : ¬((∀ k, prefixSum k d = 0 ∨ prefixSum k d = 1) ∨
      ∀ k, prefixSum k d = 0 ∨ prefixSum k d = -1)) :
    2 ≤ ∑ j : Fin n, 2 * (prefixSum (j.val + 1) d / 2 *
          (prefixSum (j.val + 1) d - prefixSum (j.val + 1) d / 2)) +
        ∑ i : Fin n, ∑ j : Fin n, 2 *
          ((prefixSum (i.val + 1) d / 2 - prefixSum (j.val + 1) d / 2) *
            ((prefixSum (i.val + 1) d - prefixSum (i.val + 1) d / 2) -
              (prefixSum (j.val + 1) d - prefixSum (j.val + 1) d / 2))) := by
  have h₁ (a : ℤ) : 0 ≤ 2 * (a / 2 * (a - a / 2)) := by
    have := mul_nonneg_iff.2 (show 0 ≤ a / 2 ∧ 0 ≤ a - a / 2 ∨ a / 2 ≤ 0 ∧ a - a / 2 ≤ 0 by omega)
    omega
  have h₂ (a b : ℤ) : 0 ≤ 2 * ((a / 2 - b / 2) * ((a - a / 2) - (b - b / 2))) := by
    have := mul_nonneg_iff.2 (show 0 ≤ a / 2 - b / 2 ∧ 0 ≤ (a - a / 2) - (b - b / 2) ∨
      a / 2 - b / 2 ≤ 0 ∧ (a - a / 2) - (b - b / 2) ≤ 0 by omega)
    omega
  have hsum₁ := sum_nonneg fun (j : Fin n) (_ : j ∈ univ) ↦ h₁ (prefixSum (j.val + 1) d)
  have hsum₂ := sum_nonneg fun (i : Fin n) (_ : i ∈ univ) ↦ sum_nonneg fun (j : Fin n)
    (_ : j ∈ univ) ↦ h₂ (prefixSum (i.val + 1) d) (prefixSum (j.val + 1) d)
  -- Partial sums that differ from `0` have length between `1` and `n`.
  have hidx {k : ℕ} (hk : prefixSum k d ≠ 0) : ∃ j : Fin n, j.val + 1 = k := by
    have h0 : k ≠ 0 := by rintro rfl; simp at hk
    have hn : k < n := not_le.1 fun h ↦ hk ((prefixSum_of_le h d).trans hd)
    exact ⟨⟨k - 1, by omega⟩, by simp only; omega⟩
  have hbig (j : Fin n) (hj : 2 ≤ prefixSum (j.val + 1) d ∨ prefixSum (j.val + 1) d ≤ -2) :
      2 ≤ 2 * (prefixSum (j.val + 1) d / 2 *
        (prefixSum (j.val + 1) d - prefixSum (j.val + 1) d / 2)) := by
    obtain hj | hj := hj
    · nlinarith [show 1 ≤ prefixSum (j.val + 1) d / 2 by omega,
        show 1 ≤ prefixSum (j.val + 1) d - prefixSum (j.val + 1) d / 2 by omega]
    · nlinarith [show prefixSum (j.val + 1) d / 2 ≤ -1 by omega,
        show prefixSum (j.val + 1) d - prefixSum (j.val + 1) d / 2 ≤ -1 by omega]
  have hle (j : Fin n) := single_le_sum
    (fun (j : Fin n) (_ : j ∈ univ) ↦ h₁ (prefixSum (j.val + 1) d)) (mem_univ j)
  push Not at hne
  obtain ⟨⟨k, hk0, hk1⟩, l, hl0, hl1⟩ := hne
  obtain ⟨i, rfl⟩ := hidx hk0
  obtain ⟨j, rfl⟩ := hidx hl0
  by_cases hi : prefixSum (i.val + 1) d = -1
  · by_cases hj : prefixSum (j.val + 1) d = 1
    · have h := (single_le_sum (fun (j : Fin n) (_ : j ∈ univ) ↦
          h₂ (prefixSum (i.val + 1) d) (prefixSum (j.val + 1) d)) (mem_univ j)).trans
        (single_le_sum (fun (i : Fin n) (_ : i ∈ univ) ↦ sum_nonneg fun (j : Fin n)
          (_ : j ∈ univ) ↦ h₂ (prefixSum (i.val + 1) d) (prefixSum (j.val + 1) d)) (mem_univ i))
      simp only [hi, hj] at h
      norm_num at h
      linarith
    · linarith [hbig j (by omega), hle j]
  · linarith [hbig i (by omega), hle i]

/-- **Discrete midpoint convexity of the Kuhn heights.** Let `d` be an integer vector with sum `0`
whose partial sums are neither all `0` or `1` nor all `0` or `-1`. Then `d` is a sum `e + (d - e)`
of integer vectors with sum `0` and coordinates between `0` and those of `d`, such that replacing
the points `x` and `x + d` by `x + e` and `x + (d - e)` lowers the total height by at least `2`, for
every `x`. -/
theorem exists_kuhnHeight_add_add_two_le [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {d : Fin n → ℤ} (hd : ∑ i, d i = 0)
    (hne : ¬((∀ k, prefixSum k d = 0 ∨ prefixSum k d = 1) ∨
      ∀ k, prefixSum k d = 0 ∨ prefixSum k d = -1)) :
    ∃ e : Fin n → ℤ, ∑ i, e i = 0 ∧ (∀ i, 0 ≤ e i ∧ e i ≤ d i ∨ d i ≤ e i ∧ e i ≤ 0) ∧
      ∀ x : Fin n → R, kuhnHeight (x + Int.cast ∘ e) + kuhnHeight (x + Int.cast ∘ (d - e)) + 2 ≤
        kuhnHeight x + kuhnHeight (x + Int.cast ∘ d) := by
  -- The partial sums of `e` are the halves of those of `d`, rounded down.
  let e : Fin n → ℤ := fun i ↦ prefixSum (i.val + 1) d / 2 - prefixSum i.val d / 2
  have he (k : ℕ) : prefixSum k e = prefixSum k d / 2 := by
    rw [prefixSum_def, sum_sub_prefixSum (· / 2) k d, Int.zero_ediv, sub_zero]
  refine ⟨e, ?_, fun i ↦ ?_, fun x ↦ ?_⟩
  · rw [← prefixSum_of_le le_rfl, he, prefixSum_of_le le_rfl, hd, Int.zero_ediv]
  · have := prefixSum_succ i.isLt d
    simp only [Fin.eta] at this
    simp only [e]
    omega
  · rw [kuhnHeight_add_kuhnHeight x d e]
    gcongr
    simp only [he]
    exact_mod_cast two_le_sum_add_sum_of_not hd hne

end TauCeti.TopologicalCombinatorics

open TauCeti TauCeti.TopologicalCombinatorics

/-- **Lower faces for the Kuhn heights are staircase chains.** Let `x` and `x + d` be points of a
lower face, where `d` is an integer vector with sum `0`. Suppose that the points `x + e`, for the
integer vectors `e` with sum `0` and coordinates between `0` and those of `d`, belong to `A`, and
that the heights of these points differ from `a + ε * kuhnHeight` by less than `ε / 2`. Then the
partial sums of `d` are all `0` or `1`, or all `0` or `-1`. -/
theorem Set.IsLowerFace.prefixSum_eq_zero_or_of_abs_sub_kuhnHeight_lt {𝕜 : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {n : ℕ} {A : Set (Fin n → 𝕜)} {ω : (Fin n → 𝕜) → 𝕜}
    {s : Finset (Fin n → 𝕜)} (hs : A.IsLowerFace ω s) {x : Fin n → 𝕜} {d : Fin n → ℤ}
    (hx : x ∈ s) (hxd : x + Int.cast ∘ d ∈ s) (hd : ∑ i, d i = 0) {a ε : 𝕜}
    (h : ∀ e : Fin n → ℤ, ∑ i, e i = 0 → (∀ i, 0 ≤ e i ∧ e i ≤ d i ∨ d i ≤ e i ∧ e i ≤ 0) →
      x + Int.cast ∘ e ∈ A ∧ |ω (x + Int.cast ∘ e) - (a + ε * kuhnHeight (x + Int.cast ∘ e))| <
        ε / 2) :
    (∀ k, prefixSum k d = 0 ∨ prefixSum k d = 1) ∨
      ∀ k, prefixSum k d = 0 ∨ prefixSum k d = -1 := by
  by_contra hne
  obtain ⟨e, he, hed, hle⟩ := exists_kuhnHeight_add_add_two_le (R := 𝕜) hd hne
  obtain ⟨-, g, hg⟩ := isLowerFace_iff_le.1 hs
  have h0 := h 0 (by simp) fun i ↦ by simp only [Pi.zero_apply]; omega
  have hd' := h d hd fun i ↦ by omega
  have he' := h e he hed
  have hde := h (d - e) (by simp [hd, he]) fun i ↦ by
    have := hed i
    simp only [Pi.sub_apply]
    omega
  have hx0 : x + Int.cast ∘ (0 : Fin n → ℤ) = x := by ext; simp
  rw [hx0] at h0
  -- The supporting affine function has the same total at the old and at the new pair of points.
  have hsum : g (x + Int.cast ∘ e) + g (x + Int.cast ∘ (d - e)) = g x + g (x + Int.cast ∘ d) := by
    have hcast : (Int.cast ∘ (d - e) : Fin n → 𝕜) = Int.cast ∘ d - Int.cast ∘ e := by ext; simp
    have hadd (y : Fin n → 𝕜) : g (x + y) = g.linear y + g x := by
      simpa [add_comm] using g.map_vadd x y
    rw [hcast, hadd, hadd, hadd, map_sub]
    ring
  have hgx := (hg x h0.1).2.2 hx
  have hgd := (hg _ hd'.1).2.2 hxd
  have hge := (hg _ he'.1).1
  have hgde := (hg _ hde.1).1
  have h1 := (abs_lt.1 h0.2).1
  have h2 := (abs_lt.1 hd'.2).1
  have h3 := (abs_lt.1 he'.2).2
  have h4 := (abs_lt.1 hde.2).2
  have hε : 0 < ε := by linarith [(abs_nonneg _).trans_lt h0.2]
  have hle := mul_le_mul_of_nonneg_left (hle x) hε.le
  simp only [mul_add] at hle
  linarith
