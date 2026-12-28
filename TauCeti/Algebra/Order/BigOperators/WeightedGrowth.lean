/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Ring

/-!
# Linear growth of weighted sums under a second-order inequality

Let `d_m(j) ≥ 0` be a family of vectors indexed by `m : ℕ`, and `c` a square matrix, with

```text
d_1(j) ≥ ∑_i c_{ij} d_0(i),        d_{m+2}(j) + d_m(j) ≥ ∑_i c_{ij} d_{m+1}(i).
```

If a nonnegative weight `δ` satisfies `2 δ_i ≤ ∑_j c_{ij} δ_j`, the weighted sums
`s_m = ∑_j δ_j d_m(j)` satisfy `s_1 ≥ 2 s_0` and `s_{m+2} + s_m ≥ 2 s_{m+1}`, so their successive
differences never decrease and never fall below `s_0`, whence `s_m ≥ (m + 1) s_0`.

These are the inequalities satisfied by the graded pieces of an algebra with quadratic relations
in the Golod--Shafarevich/Anick bound, where `c` counts the generators and `δ` witnesses that the
matrix `2I - c` is not positive definite; see
`TauCeti.PathAlgebra.not_module_finite_quotient_span_range_of_two_mul_le_sum`.

The inequality `2 s_{m+1} ≤ s_{m+2} + s_m` says that the sequence `s` is convex. A convex sequence
that does not decrease in its first step is monotone, and one that does not increase in its last
step is antitone.

## Main results

* `TauCeti.monotoneOn_Iic_of_two_mul_le_add` and `TauCeti.antitoneOn_Iic_of_two_mul_le_add`: a
  convex sequence on `0, …, n` is monotone if `s_0 ≤ s_1`, and antitone if `s_n ≤ s_{n-1}`.
* `TauCeti.add_one_mul_le_of_two_mul_le_add`: a sequence with `2 s_0 ≤ s_1` and
  `2 s_{j+1} ≤ s_{j+2} + s_j` up to `n` satisfies `(n + 1) s_0 ≤ s_n`.
* `TauCeti.two_mul_sum_mul_le_sum_mul_sum_mul`: a weight `δ` with `2 δ_i ≤ ∑_j c_{ij} δ_j` doubles
  the weighted sum of a nonnegative vector `e` at most up to the weighted sum of `c^T e`.
* `TauCeti.add_one_mul_sum_mul_le_sum_mul`: under these hypotheses,
  `(m + 1) ∑_j δ_j d_0(j) ≤ ∑_j δ_j d_m(j)`.
-/

public section

namespace TauCeti

/-- **A convex sequence that does not decrease in its first step is monotone.** If `s_0 ≤ s_1` and
`2 s_{j+1} ≤ s_{j+2} + s_j` whenever `j + 2 ≤ n`, then `s` is monotone on `0, …, n`. -/
theorem monotoneOn_Iic_of_two_mul_le_add {S : Type*} [NonAssocSemiring S] [Preorder S]
    [IsOrderedCancelAddMonoid S] {s : ℕ → S} {n : ℕ} (h1 : 1 ≤ n → s 0 ≤ s 1)
    (h : ∀ j, j + 2 ≤ n → 2 * s (j + 1) ≤ s (j + 2) + s j) : MonotoneOn s (Set.Iic n) := by
  refine monotoneOn_of_le_add_one Set.ordConnected_Iic fun j _ _ hj ↦ ?_
  rw [Set.mem_Iic] at hj
  induction j with
  | zero => exact h1 hj
  | succ j ih =>
    refine le_of_add_le_add_right (a := s (j + 1)) ?_
    calc s (j + 1) + s (j + 1) = 2 * s (j + 1) := (two_mul _).symm
      _ ≤ s (j + 2) + s j := h j hj
      _ ≤ s (j + 2) + s (j + 1) := by gcongr; exact ih (by simp) (by simp; omega) (by omega)

/-- **A convex sequence that does not increase in its last step is antitone.** If `s_n ≤ s_{n-1}`
and `2 s_{j+1} ≤ s_{j+2} + s_j` whenever `j + 2 ≤ n`, then `s` is antitone on `0, …, n`. -/
theorem antitoneOn_Iic_of_two_mul_le_add {S : Type*} [NonAssocSemiring S] [Preorder S]
    [IsOrderedCancelAddMonoid S] {s : ℕ → S} {n : ℕ} (h1 : ∀ j, j + 1 = n → s (j + 1) ≤ s j)
    (h : ∀ j, j + 2 ≤ n → 2 * s (j + 1) ≤ s (j + 2) + s j) : AntitoneOn s (Set.Iic n) := by
  have key : MonotoneOn (fun j ↦ s (n - j)) (Set.Iic n) := by
    refine monotoneOn_Iic_of_two_mul_le_add (fun hn ↦ ?_) fun j hj ↦ ?_
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact h1 m rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
      simpa only [Nat.add_sub_cancel, show m + (j + 2) - (j + 1) = m + 1 by omega,
        show m + (j + 2) - j = m + 2 by omega, add_comm (s m)] using h m (by omega)
  intro a ha b hb hab
  simpa [Nat.sub_sub_self ha, Nat.sub_sub_self hb] using
    key (Nat.sub_le n b) (Nat.sub_le n a) (Nat.sub_le_sub_left hab n)

/-- **Linear growth under a second-order inequality.** A sequence with `2 s_0 ≤ s_1` and
`2 s_{j+1} ≤ s_{j+2} + s_j` whenever `j + 2 ≤ n` has increments at least `s_0` up to `n`, so
`(n + 1) s_0 ≤ s_n`. -/
theorem add_one_mul_le_of_two_mul_le_add {S : Type*} [NonAssocSemiring S] [PartialOrder S]
    [IsOrderedCancelAddMonoid S] {s : ℕ → S} {n : ℕ} (h1 : 2 * s 0 ≤ s 1)
    (h : ∀ j, j + 2 ≤ n → 2 * s (j + 1) ≤ s (j + 2) + s j) : ((n : S) + 1) * s 0 ≤ s n := by
  -- Each step up to `n` adds at least `s 0`.
  have hstep (j : ℕ) (hj : j + 1 ≤ n) : s j + s 0 ≤ s (j + 1) := by
    induction j with
    | zero => rwa [← two_mul]
    | succ j ih =>
      refine le_of_add_le_add_right (a := s j) ?_
      calc s (j + 1) + s 0 + s j = s (j + 1) + (s j + s 0) := by rw [add_assoc, add_comm (s 0)]
        _ ≤ 2 * s (j + 1) := by rw [two_mul]; gcongr; exact ih (by omega)
        _ ≤ s (j + 1 + 1) + s j := h j (by omega)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul]
    grw [ih (fun j hj => h j (by omega)) fun j hj => hstep j (by omega)]
    exact hstep n le_rfl

/-- **Weighting by `δ` doubles at most to the weighted transposed sum.** If `2 δ_i ≤ ∑_j c_{ij} δ_j`
and `e ≥ 0`, then `2 ∑_i δ_i e_i ≤ ∑_j δ_j ∑_i c_{ij} e_i`. -/
theorem two_mul_sum_mul_le_sum_mul_sum_mul {ι : Type*} [Fintype ι] {S : Type*} [CommSemiring S]
    [PartialOrder S] [IsOrderedRing S] (c : ι → ι → S) {δ : ι → S}
    (hδ : ∀ i, 2 * δ i ≤ ∑ j, c i j * δ j) {e : ι → S} (he : 0 ≤ e) :
    2 * ∑ i, δ i * e i ≤ ∑ j, δ j * ∑ i, c i j * e i :=
  calc 2 * ∑ i, δ i * e i = ∑ i, (2 * δ i) * e i := by simp only [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i, (∑ j, c i j * δ j) * e i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hδ i) (he i)
    _ = ∑ j, δ j * ∑ i, c i j * e i := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- **Linear growth of weighted sums under a second-order inequality.** If `d_m(j) ≥ 0` satisfy
`∑_i c_{ij} d_0(i) ≤ d_1(j)` and `∑_i c_{ij} d_{m+1}(i) ≤ d_{m+2}(j) + d_m(j)`, and a
nonnegative weight `δ` satisfies `2 δ_i ≤ ∑_j c_{ij} δ_j`, then the weighted sums
`s_m = ∑_j δ_j d_m(j)` grow at least linearly: `(m + 1) s_0 ≤ s_m`. -/
theorem add_one_mul_sum_mul_le_sum_mul {ι : Type*} [Fintype ι] {S : Type*} [CommSemiring S]
    [PartialOrder S] [IsOrderedRing S] [IsOrderedCancelAddMonoid S] (c : ι → ι → S) {δ : ι → S}
    (hδ0 : 0 ≤ δ) (hδ : ∀ i, 2 * δ i ≤ ∑ j, c i j * δ j) {d : ℕ → ι → S}
    (hd0 : ∀ m j, 0 ≤ d m j) (h1 : ∀ j, ∑ i, c i j * d 0 i ≤ d 1 j)
    (h2 : ∀ m j, ∑ i, c i j * d (m + 1) i ≤ d (m + 2) j + d m j) (m : ℕ) :
    ((m : S) + 1) * ∑ j, δ j * d 0 j ≤ ∑ j, δ j * d m j := by
  set s : ℕ → S := fun m => ∑ j, δ j * d m j with hs
  -- Weighting a lower bound `∑_i c_{ij} e_i ≤ f_j` by `δ` doubles the weighted sum of `e`.
  have key : ∀ e f : ι → S, 0 ≤ e → (∀ j, ∑ i, c i j * e i ≤ f j) →
      2 * ∑ i, δ i * e i ≤ ∑ j, δ j * f j := by
    intro e f he hef
    exact (two_mul_sum_mul_le_sum_mul_sum_mul c hδ he).trans
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hef j) (hδ0 j))
  have hs1 : 2 * s 0 ≤ s 1 := key _ _ (hd0 0) h1
  have hs2 : ∀ m, 2 * s (m + 1) ≤ s (m + 2) + s m := by
    intro m
    simpa only [hs, mul_add, Finset.sum_add_distrib] using key _ _ (hd0 (m + 1)) (h2 m)
  exact add_one_mul_le_of_two_mul_le_add hs1 fun j _ => hs2 j

end TauCeti
