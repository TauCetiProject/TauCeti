/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
public import TauCeti.Geometry.Convex.Polytope.LowerFace
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Finset.PartialSum.Comparison
import TauCeti.Logic.Function.Extend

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

Conversely, for the exact heights the points of a maximal chain with this property form a lower
face, because they are cut out by slabs of width `1` in the partial sums and their differences. This
holds for any positive weights of the squares. The affine functions
`TauCeti.TopologicalCombinatorics.prefixSumAffineMap` and the proof by slabs are adapted from
`TauCeti/Combinatorics/TopologicalCombinatorics/Regular.lean`, which applies the weighted statement
to the vertices of the Kuhn triangulation
(`TauCeti.TopologicalCombinatorics.isLowerFace_of_mem_faces_kuhnComplex`).

## Main definitions

* `TauCeti.TopologicalCombinatorics.kuhnHeight`: the sum of the squares of the partial sums and of
  their differences.
* `TauCeti.TopologicalCombinatorics.prefixSumAffineMap`: the partial sums and their differences, as
  affine functions.

## Main statements

* `TauCeti.TopologicalCombinatorics.exists_kuhnHeight_add_add_two_le`: discrete midpoint convexity.
* `Set.IsLowerFace.prefixSum_eq_zero_or_of_abs_sub_kuhnHeight_lt`: the partial sums of the
  difference of two points of a lower face are all `0` or `1`, or all `0` or `-1`.
* `Set.isLowerFace_sum_mul_sq_prefixSumAffineMap_of_forall_mem_iff`: maximal chains of points with
  this property are lower faces for every combination of the squares with positive weights.
* `Set.isLowerFace_kuhnHeight_of_forall_mem_iff`: in particular, they are lower faces for the Kuhn
  heights.
* `OrderEmbedding.isLowerFace_kuhnHeight_image_extend_kuhnCellVertices`: so the staircase cells of a
  face of the simplex are lower faces of the integer points of that face.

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

variable (R) in
/-- The partial sums `zⱼ = prefixSum (j + 1) x` for `j < m` and their differences `zᵢ - zⱼ`, as
affine functions of the tuple `x : Fin n → R`. Here `zⱼ` is the sum of the first `j + 1` entries of
`x`, and the sum of all entries if `n ≤ j`. -/
def prefixSumAffineMap [Ring R] {m : ℕ} : Fin m ⊕ Fin m × Fin m → (Fin n → R) →ᵃ[R] R :=
  let z (j : Fin m) : (Fin n → R) →ₗ[R] R :=
    IsLinearMap.mk' (prefixSum (j.val + 1)) ⟨prefixSum_add _, prefixSum_smul _⟩
  Sum.elim (fun j ↦ (z j).toAffineMap) fun p ↦ (z p.1 - z p.2).toAffineMap

@[simp]
theorem prefixSumAffineMap_inl_apply [Ring R] {m : ℕ} (j : Fin m) (x : Fin n → R) :
    prefixSumAffineMap R (.inl j) x = prefixSum (j.val + 1) x := (rfl)

@[simp]
theorem prefixSumAffineMap_inr_apply [Ring R] {m : ℕ} (i j : Fin m) (x : Fin n → R) :
    prefixSumAffineMap R (.inr (i, j)) x =
      prefixSum (i.val + 1) x - prefixSum (j.val + 1) x := (rfl)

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
  have h₁ : ∑ j : Fin n, prefixSum (j.val + 1) x ^ 2 +
      ∑ j : Fin n, prefixSum (j.val + 1) (x + Int.cast ∘ d) ^ 2 =
      ∑ j : Fin n, prefixSum (j.val + 1) (x + Int.cast ∘ e) ^ 2 +
      ∑ j : Fin n, prefixSum (j.val + 1) (x + Int.cast ∘ (d - e)) ^ 2 +
      ∑ j : Fin n, 2 * (((prefixSum (j.val + 1) e : ℤ) : R) *
        ((prefixSum (j.val + 1) d : ℤ) - (prefixSum (j.val + 1) e : ℤ))) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [prefixSum_add_intCast, prefixSum_sub, Int.cast_sub]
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
    simp only [prefixSum_add_intCast, prefixSum_sub, Int.cast_sub]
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

/-- Integers between `-1` and `1` whose differences are at most `1` are all `0` or `1`, or all `0`
or `-1`. -/
private theorem forall_eq_zero_or_of_forall_sub_le_one {ι : Type*} {z : ι → ℤ}
    (h₁ : ∀ j, -1 ≤ z j ∧ z j ≤ 1) (h₂ : ∀ i j, z i - z j ≤ 1) :
    (∀ j, z j = 0 ∨ z j = 1) ∨ ∀ j, z j = 0 ∨ z j = -1 := by
  refine or_iff_not_imp_left.2 fun h j ↦ ?_
  push Not at h
  obtain ⟨i, hi⟩ := h
  have := h₁ i
  have := h₁ j
  have := h₂ j i
  omega

/-- **Maximal staircase chains are lower faces for weighted heights.** Let the points of `A` differ
by integer vectors, and write `zⱼ` for the sum of the first `j + 1` coordinates of a point, where
`j < m`. Let `s` consist of the points `x` of `A` such that, for every `y` in `s`, all sums `zⱼ` of
one of `x` and `y` exceed those of the other by `0` or `1`. Then `s` is a lower face of `A` for
every combination with positive weights of the squares `zⱼ ^ 2` and `(zᵢ - zⱼ) ^ 2`. -/
theorem Set.isLowerFace_sum_mul_sq_prefixSumAffineMap_of_forall_mem_iff {𝕜 : Type*} [CommRing 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {m n : ℕ} {A : Set (Fin n → 𝕜)}
    {s : Finset (Fin n → 𝕜)} {w : Fin m ⊕ Fin m × Fin m → 𝕜} (hw : ∀ a, 0 < w a) (hsA : ↑s ⊆ A)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∃ d : Fin n → ℤ, x = y + Int.cast ∘ d)
    (hs : ∀ x ∈ A, x ∈ s ↔ ∀ y ∈ s,
      (∀ j : Fin m, prefixSum (j.val + 1) x = prefixSum (j.val + 1) y ∨
        prefixSum (j.val + 1) x = prefixSum (j.val + 1) y + 1) ∨
      ∀ j : Fin m, prefixSum (j.val + 1) y = prefixSum (j.val + 1) x ∨
        prefixSum (j.val + 1) y = prefixSum (j.val + 1) x + 1) :
    A.IsLowerFace (fun x ↦ ∑ a, w a * prefixSumAffineMap 𝕜 a x ^ 2) s := by
  obtain rfl | hne := s.eq_empty_or_nonempty
  · exact isLowerFace_iff.2
      ⟨hsA, 0, by simp, fun x hx _ ↦ absurd ((hs x hx).2 (by simp)) (by simp)⟩
  let f : Fin m ⊕ Fin m × Fin m → (Fin n → 𝕜) →ᵃ[𝕜] 𝕜 := prefixSumAffineMap 𝕜
  have hinl (j x) : f (.inl j) x = _ := prefixSumAffineMap_inl_apply j x
  have hinr (i j x) : f (.inr (i, j)) x = _ := prefixSumAffineMap_inr_apply i j x
  -- On `s` each of these functions stays between its minimum on `s` and the minimum plus `1`.
  have hle {x y} (hx : x ∈ s) (hy : y ∈ s) (a) : f a x ≤ f a y + 1 := by
    obtain j | ⟨i, j⟩ := a
    · rw [hinl, hinl]
      obtain h | h := (hs x (hsA hx)).1 hx y hy <;> obtain h | h := h j <;> linarith
    · rw [hinr, hinr]
      obtain h | h := (hs x (hsA hx)).1 hx y hy <;> obtain h₁ | h₁ := h i <;>
        obtain h₂ | h₂ := h j <;> linarith
  have hslab (x) (hx : x ∈ s) (a) : f a x ∈ Set.Icc (s.inf' hne (f a)) (s.inf' hne (f a) + 1) := by
    obtain ⟨y, hy, hya⟩ := s.exists_mem_eq_inf' hne (f a)
    exact ⟨s.inf'_le _ hx, hya ▸ hle hx hy a⟩
  refine isLowerFace_sum_mul_sq (f := f) (l := fun a ↦ s.inf' hne (f a))
    (u := fun a ↦ s.inf' hne (f a) + 1) hw (fun a ↦ le_add_of_nonneg_right zero_le_one) hsA
    (fun x hx a ↦ ?_) fun x hx ↦ ⟨hslab x, fun h ↦ (hs x hx).2 fun y hy ↦ ?_⟩
  · -- The values on `A` differ from the minimum by integers.
    obtain ⟨y, hy, hya⟩ := s.exists_mem_eq_inf' hne (f a)
    obtain ⟨d, rfl⟩ := hA x hx y (hsA hy)
    obtain ⟨q, hq⟩ : ∃ q : ℤ, f a (y + Int.cast ∘ d) = f a y + q := by
      obtain j | ⟨i, j⟩ := a
      · exact ⟨_, by rw [hinl, hinl, prefixSum_add_intCast]⟩
      · refine ⟨prefixSum (i.val + 1) d - prefixSum (j.val + 1) d, ?_⟩
        rw [hinr, hinr, prefixSum_add_intCast, prefixSum_add_intCast, Int.cast_sub]
        ring
    rw [hya, hq, add_le_iff_nonpos_right, add_le_add_iff_left, Int.cast_nonpos,
      ← Int.cast_one (R := 𝕜), Int.cast_le]
    omega
  · obtain ⟨d, rfl⟩ := hA x hx y (hsA hy)
    have h' (a) := hslab y hy a
    simp only [Set.mem_Icc, Sum.forall, Prod.forall, hinl, hinr, prefixSum_add_intCast] at h h'
    -- The partial sums of `d` and their differences lie between `-1` and `1`.
    have h₁ (j : Fin m) : -1 ≤ prefixSum (j.val + 1) d ∧ prefixSum (j.val + 1) d ≤ 1 := by
      rw [← Int.cast_le (R := 𝕜), ← Int.cast_le (R := 𝕜), Int.cast_neg, Int.cast_one]
      constructor <;> linarith [(h.1 j).1, (h.1 j).2, (h'.1 j).1, (h'.1 j).2]
    have h₂ (i j : Fin m) : prefixSum (i.val + 1) d - prefixSum (j.val + 1) d ≤ 1 := by
      rw [← Int.cast_le (R := 𝕜), Int.cast_sub, Int.cast_one]
      linarith [(h.2 i j).2, (h'.2 i j).1]
    simp only [prefixSum_add_intCast]
    exact (forall_eq_zero_or_of_forall_sub_le_one h₁ h₂).imp
      (fun hd j ↦ (hd j).imp (fun h ↦ by simp [h]) fun h ↦ by simp [h])
      fun hd j ↦ (hd j).imp (fun h ↦ by simp [h]) fun h ↦ by simp [h]

/-- **Maximal staircase chains are lower faces for the Kuhn heights.** Let the points of `A` differ
by integer vectors, and let `s` consist of the points `x` of `A` such that, for every `y` in `s`,
all partial sums of one of `x` and `y` exceed those of the other by `0` or `1`. Then `s` is a lower
face of `A`. -/
theorem Set.isLowerFace_kuhnHeight_of_forall_mem_iff {𝕜 : Type*} [CommRing 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n : ℕ} {A : Set (Fin n → 𝕜)} {s : Finset (Fin n → 𝕜)}
    (hsA : ↑s ⊆ A) (hA : ∀ x ∈ A, ∀ y ∈ A, ∃ d : Fin n → ℤ, x = y + Int.cast ∘ d)
    (hs : ∀ x ∈ A, x ∈ s ↔ ∀ y ∈ s,
      (∀ k, prefixSum k x = prefixSum k y ∨ prefixSum k x = prefixSum k y + 1) ∨
        ∀ k, prefixSum k y = prefixSum k x ∨ prefixSum k y = prefixSum k x + 1) :
    A.IsLowerFace kuhnHeight s := by
  have hr : (0 : 𝕜) = 0 ∨ (0 : 𝕜) = 0 + 1 := .inl rfl
  have key := isLowerFace_sum_mul_sq_prefixSumAffineMap_of_forall_mem_iff
    (w := fun _ : Fin n ⊕ Fin n × Fin n ↦ (1 : 𝕜)) (fun _ ↦ one_pos) hsA hA fun x hx ↦
      (hs x hx).trans <| forall₂_congr fun y _ ↦ or_congr
        (forall_prefixSum_iff (r := fun a b ↦ a = b ∨ a = b + 1) hr)
        (forall_prefixSum_iff (r := fun a b ↦ a = b ∨ a = b + 1) hr)
  simpa only [one_mul, Fintype.sum_sum_type, Fintype.sum_prod_type, prefixSumAffineMap_inl_apply,
    prefixSumAffineMap_inr_apply, ← kuhnHeight_def] using key

/-- **Staircase cells of a face are lower faces for the Kuhn heights.** Let `e` be an increasing map
of the coordinates. The vertices of the staircase cell `c`, extended by zero along `e`, form a lower
face of the integer points that vanish off the range of `e` and have the coordinate sum of `c`. The
heights are those of all `n` coordinates, so one height function serves for all faces of a
simplex. -/
theorem OrderEmbedding.isLowerFace_kuhnHeight_image_extend_kuhnCellVertices {𝕜 : Type*} [CommRing 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {k n : ℕ} [DecidableEq (Fin n → 𝕜)]
    (e : Fin (k + 1) ↪o Fin n) (c : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)) :
    {x : Fin n → 𝕜 | (∃ z : Fin n → ℤ, x = Int.cast ∘ z) ∧ ∑ i, x i = ∑ i, (c.1 i : 𝕜) ∧
      ∀ i ∉ Set.range e, x i = 0}.IsLowerFace kuhnHeight
        ((kuhnCellVertices c).image fun y ↦ Function.extend e (Int.cast ∘ y) 0) := by
  have hcomp (y : Fin (k + 1) → ℤ) : (Function.extend e (Int.cast ∘ y) 0 : Fin n → 𝕜) =
      Int.cast ∘ Function.extend e y 0 := (Function.comp_extend_zero _ Int.cast_zero e y).symm
  have hext (y : Fin (k + 1) → ℤ) : (Function.extend e (Int.cast ∘ y) 0 : Fin n → 𝕜) ∘ e =
      Int.cast ∘ y := Function.extend_comp e.injective _ _
  have hext₀ (y : Fin (k + 1) → ℤ) (i) (hi : i ∉ Set.range e) :
      (Function.extend e (Int.cast ∘ y) 0 : Fin n → 𝕜) i = 0 := Function.extend_apply' _ _ _ hi
  have hcast (j : ℕ) (y : Fin (k + 1) → ℤ) :
      prefixSum j (Int.cast ∘ y : Fin (k + 1) → 𝕜) = (prefixSum j y : ℤ) :=
    (Int.cast_prefixSum j y).symm
  refine Set.isLowerFace_kuhnHeight_of_forall_mem_iff ?_ ?_ ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨t, rfl⟩ := mem_kuhnCellVertices.1 hy
    refine ⟨⟨_, hcomp _⟩, ?_, hext₀ _⟩
    rw [sum_extend_zero_of_injective _ e.injective fun _ ↦ mem_univ _]
    simp only [Function.comp_apply]
    exact_mod_cast sum_kuhnVertex c.1 c.2 t
  · rintro _ ⟨⟨z, rfl⟩, -⟩ _ ⟨⟨z', rfl⟩, -⟩
    exact ⟨z - z', by ext; simp⟩
  · rintro _ ⟨⟨z, rfl⟩, hz, hz₀⟩
    have hzext : Function.extend e (Int.cast ∘ (z ∘ e)) 0 = (Int.cast ∘ z : Fin n → 𝕜) :=
      Function.extend_comp_eq_of_forall_notMem_range hz₀
    have hmem : (Int.cast ∘ z : Fin n → 𝕜) ∈
        (kuhnCellVertices c).image (fun y ↦ Function.extend e (Int.cast ∘ y) 0) ↔
          z ∘ e ∈ kuhnCellVertices c := by
      refine mem_image.trans ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun h ↦ ⟨_, h, hzext⟩⟩
      have : (Int.cast ∘ y : Fin (k + 1) → 𝕜) = Int.cast ∘ (z ∘ e) :=
        (hext y).symm.trans (congrArg (· ∘ e) hyz)
      rwa [← Int.cast_injective.comp_left this]
    -- Compare the partial sums in the coordinates of the face.
    have hchain (y : Fin (k + 1) → ℤ) := or_congr
      (e.forall_prefixSum_comp_iff (fun a b ↦ a = b ∨ a = b + 1) hz₀ (hext₀ y))
      (e.forall_prefixSum_comp_iff (fun a b ↦ a = b ∨ a = b + 1) (hext₀ y) hz₀)
    simp only [hext, Function.comp_assoc, hcast, ← Int.cast_one (R := 𝕜), ← Int.cast_add,
      Int.cast_inj] at hchain
    simp only [forall_mem_image, hmem, ← Int.cast_one (R := 𝕜), ← hchain]
    refine mem_kuhnCellVertices_iff_forall_prefixSum (Int.cast_injective (α := 𝕜) ?_)
    rw [← hzext, sum_extend_zero_of_injective _ e.injective fun _ ↦ mem_univ _] at hz
    simpa using hz
