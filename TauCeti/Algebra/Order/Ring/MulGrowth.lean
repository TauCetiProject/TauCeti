/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Atoms.Finite
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# Sequences with multiplicative growth

A sequence `h` in an ordered semiring with `L ≤ h 0` for some `L > 0`, and
`M h k ≤ h (k + 1)` for some `M ≥ 1`, is positive and monotone
(`TauCeti.forall_pos_and_monotone_of_mul_le`). This is how a sequence of heights growing by a
fixed factor is seen to be positive and monotone.

A finite sequence `f` indexed by `Fin n` with `f i ≤ r * f j` for successive `i` and `j`, where
`0 ≤ r`, satisfies `f i ≤ r ^ (j - i) * f j` for all `i ≤ j`
(`TauCeti.le_pow_sub_mul_of_forall_covBy`). If instead the successive ratios `a i / a j` are at
least `t > 0`, then the ratios `a j / a i` for `i ≤ j` are at most `max t⁻¹ 1 ^ n`
(`TauCeti.inv_mul_le_max_inv_pow_of_forall_covBy`).

Positive numbers with product `1` are bounded above and below as soon as their ratios are bounded
(`TauCeti.le_and_inv_le_of_prod_eq_one`). So if they are indexed by `Fin n` and the ratios
`a j / a i` for `i ≤ j` are bounded, they are bounded in terms of the largest ratio `a i / a j` of
successive ones (`TauCeti.exists_covBy_forall_le_and_inv_le`).

A finite sequence `w 0, …, w m` with `C w (i + 1) ≤ w i` for some `C ≥ 0` decreases geometrically:
`C ^ (m - i) w m ≤ w i` (`TauCeti.pow_sub_mul_le_of_mul_succ_le`). Similarly, a
one-step bound `x n ≤ c x (n + 1) + d y n` with `c ≥ 0` iterates to
`x 0 ≤ c ^ N x N + d ∑_{j < N} c ^ j y j` (`TauCeti.le_pow_mul_add_mul_sum_of_le_mul_add`).
-/

public section

namespace TauCeti

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- A sequence `h` with `L ≤ h 0` and `M h k ≤ h (k + 1)` for `M ≥ 1` and `L > 0` is positive and
monotone. -/
theorem forall_pos_and_monotone_of_mul_le {h : ℕ → R} {M L : R} (hM : 1 ≤ M) (hL : 0 < L)
    (h₀ : L ≤ h 0) (hh : ∀ k, M * h k ≤ h (k + 1)) : (∀ k, 0 < h k) ∧ Monotone h := by
  have hpos : ∀ k, 0 < h k := by
    intro k
    induction k with
    | zero => exact hL.trans_le h₀
    | succ k ih => exact ih.trans_le ((le_mul_of_one_le_left ih.le hM).trans (hh k))
  exact ⟨hpos, monotone_nat_of_le_succ fun k ↦ (le_mul_of_one_le_left (hpos k).le hM).trans (hh k)⟩

/-- If each term of a finite sequence is at most `r ≥ 0` times the next one, then `f i` is at most
`r ^ (j - i)` times `f j` for all `i ≤ j`. -/
theorem le_pow_sub_mul_of_forall_covBy {α : Type*} [MonoidWithZero α] [Preorder α] [PosMulMono α]
    {n : ℕ} {f : Fin n → α} {r : α} (hr : 0 ≤ r) (h : ∀ i j, i ⋖ j → f i ≤ r * f j)
    {i j : Fin n} (hij : i ≤ j) : f i ≤ r ^ (j.val - i.val) * f j := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hij)
  rw [hm, Nat.add_sub_cancel_left]
  induction m generalizing i with
  | zero => simp [Fin.ext (hm.trans (Nat.add_zero _))]
  | succ m ih =>
    let k : Fin n := ⟨i.val + 1, by omega⟩
    have hik : i ⋖ k := Fin.covBy_of_val_add_one_eq rfl
    calc f i ≤ r * f k := h i k hik
      _ ≤ r * (r ^ m * f j) := mul_le_mul_of_nonneg_left
          (ih (Fin.le_def.2 (by simp only [k]; omega)) (by simp only [k]; omega)) hr
      _ = r ^ (m + 1) * f j := by rw [pow_succ', mul_assoc]

/-- If `t ≤ aᵢ / aᵢ₊₁` for all `i`, with `0 < t`, then the ratios `aⱼ / aᵢ` for `i ≤ j` are
bounded. -/
theorem inv_mul_le_max_inv_pow_of_forall_covBy {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {t : K} (ht : 0 < t) {a : Fin n → K}
    (hat : ∀ i j, i ⋖ j → t ≤ a i / a j) {i j : Fin n} (hij : i ≤ j) :
    (a i)⁻¹ * a j ≤ max t⁻¹ 1 ^ n := by
  have h := le_pow_sub_mul_of_forall_covBy (f := fun i ↦ |a i|⁻¹) (r := max t⁻¹ 1)
    (by positivity) (fun i j hij ↦ ?_) hij
  · calc (a i)⁻¹ * a j ≤ |a i|⁻¹ * |a j| := by
          rw [← abs_inv, ← abs_mul]
          exact le_abs_self _
      _ ≤ max t⁻¹ 1 ^ (j.val - i.val) * |a j|⁻¹ * |a j| := by gcongr
      _ ≤ max t⁻¹ 1 ^ (j.val - i.val) := by
          rw [mul_assoc]
          exact mul_le_of_le_one_right (by positivity) inv_mul_le_one
      _ ≤ max t⁻¹ 1 ^ n := pow_le_pow_right₀ (le_max_right _ _) (by omega)
  · have htj : t ≤ |a i| / |a j| := (hat i j hij).trans <| by
      rw [← abs_div]
      exact le_abs_self _
    have hj : 0 < |a j| := (abs_nonneg _).lt_of_ne fun h0 ↦ by
      rw [← h0, div_zero] at htj
      exact ht.not_ge htj
    calc |a i|⁻¹ ≤ (t * |a j|)⁻¹ := inv_anti₀ (mul_pos ht hj) ((le_div_iff₀ hj).1 htj)
      _ = t⁻¹ * |a j|⁻¹ := mul_inv _ _
      _ ≤ max t⁻¹ 1 * |a j|⁻¹ := by
          gcongr
          exact le_max_left _ _

/-- Positive numbers with product `1` whose ratios are all at most `C` lie between `C⁻¹` and `C`. -/
theorem le_and_inv_le_of_prod_eq_one {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a : ι → K} {C : K} (ha : ∀ i, 0 < a i) (hprod : ∏ i, a i = 1)
    (hC : ∀ i j, a i / a j ≤ C) (i : ι) : a i ≤ C ∧ (a i)⁻¹ ≤ C := by
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  -- one of the numbers is at most `1`, and one is at least `1`
  obtain ⟨j, hj⟩ : ∃ j, a j ≤ 1 := by
    by_contra! h
    simpa [hprod] using Finset.prod_lt_prod_of_nonempty₀ (f := 1) (fun _ _ ↦ zero_lt_one)
      (fun j _ ↦ h j) hne
  obtain ⟨k, hk⟩ : ∃ k, 1 ≤ a k := by
    by_contra! h
    simpa [hprod] using Finset.prod_lt_prod_of_nonempty₀ (g := 1) (fun j _ ↦ ha j)
      (fun j _ ↦ h j) hne
  refine ⟨(le_div_self (ha i).le (ha j) hj).trans (hC i j), le_trans ?_ (hC k i)⟩
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right hk (ha i).le

/-- Let `a i`, for `i : Fin n`, be positive numbers with product `1` such that `a j / a i ≤ M` for
`i ≤ j`. Then all of them are bounded above and below in terms of the largest ratio `a i / a j` of
successive ones. -/
theorem exists_covBy_forall_le_and_inv_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} [Nontrivial (Fin n)] {a : Fin n → K} {M : K}
    (ha : ∀ i, 0 < a i) (hprod : ∏ i, a i = 1) (hM : ∀ i j, i ≤ j → a j / a i ≤ M) :
    ∃ i j, i ⋖ j ∧ ∀ l, a l ≤ M * (M * (a i / a j)) ^ n ∧ (a l)⁻¹ ≤ M * (M * (a i / a j)) ^ n := by
  obtain ⟨x, y, hxy⟩ := exists_pair_lt (Fin n)
  obtain ⟨z, hxz, -⟩ := exists_covBy_le_of_lt hxy
  have : Nonempty {p : Fin n × Fin n // p.1 ⋖ p.2} := ⟨⟨(x, z), hxz⟩⟩
  obtain ⟨⟨⟨i, j⟩, hij⟩, hmax⟩ :=
    Finite.exists_max fun p : {p : Fin n × Fin n // p.1 ⋖ p.2} ↦ a p.val.1 / a p.val.2
  have hM1 : 1 ≤ M := (div_self (ha x).ne').ge.trans (hM x x le_rfl)
  refine ⟨i, j, hij, le_and_inv_le_of_prod_eq_one ha hprod fun l m ↦ ?_⟩
  set Q := M * (a i / a j) with hQ
  have hQ1 : 1 ≤ Q := by
    have h := hM i j hij.le
    rw [div_le_iff₀ (ha i)] at h
    rwa [hQ, ← mul_div_assoc, one_le_div (ha j)]
  rcases le_total l m with h | h
  · have h1 := inv_mul_le_max_inv_pow_of_forall_covBy (t := Q⁻¹) (a := fun i ↦ (a i)⁻¹)
      (by positivity) (fun i' j' hij' ↦ ?_) h
    · rw [inv_inv, inv_inv, max_eq_left hQ1, ← div_eq_mul_inv] at h1
      exact h1.trans (le_mul_of_one_le_left (by positivity) hM1)
    · rw [inv_div_inv, inv_le_comm₀ (by positivity) (div_pos (ha _) (ha _)), inv_div]
      exact (hmax ⟨(i', j'), hij'⟩).trans
        (le_mul_of_one_le_left (div_pos (ha i) (ha j)).le hM1)
  · exact (hM m l h).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hQ1))

/-- If `C * w (i + 1) ≤ w i` for `i < m`, with `C ≥ 0`, then `C ^ (m - i) * w m ≤ w i` for
`i ≤ m`. -/
theorem pow_sub_mul_le_of_mul_succ_le {R : Type*} [MonoidWithZero R] [Preorder R] [PosMulMono R]
    {w : ℕ → R} {C : R} {m : ℕ} (hC : 0 ≤ C) (hw : ∀ i < m, C * w (i + 1) ≤ w i) {i : ℕ}
    (hi : i ≤ m) : C ^ (m - i) * w m ≤ w i := by
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    rw [← Nat.succ_sub_succ m i, Nat.succ_sub hi, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hC).trans (hw i hi)

/-- **Iterating a one-step bound**: if `x n ≤ c x (n + 1) + d y n` for every `n < N`, with
`c ≥ 0`, then `x 0 ≤ c ^ N x N + d ∑_{j < N} c ^ j y j`. For quantities at the dyadic radii
`2 ^ n t`, this iterates a doubling bound `N` times. -/
theorem le_pow_mul_add_mul_sum_of_le_mul_add {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {x y : ℕ → R} {c d : R} (hc : 0 ≤ c) {N : ℕ}
    (hx : ∀ n < N, x n ≤ c * x (n + 1) + d * y n) :
    x 0 ≤ c ^ N * x N + d * ∑ j ∈ Finset.range N, c ^ j * y j := by
  induction N with
  | zero => simp
  | succ N ih =>
    refine (ih fun n hn ↦ hx n (by omega)).trans ?_
    calc c ^ N * x N + d * ∑ j ∈ Finset.range N, c ^ j * y j
        ≤ c ^ N * (c * x (N + 1) + d * y N) + d * ∑ j ∈ Finset.range N, c ^ j * y j :=
          add_le_add (mul_le_mul_of_nonneg_left (hx N N.lt_succ_self) (pow_nonneg hc N)) le_rfl
      _ = c ^ (N + 1) * x (N + 1) + d * ∑ j ∈ Finset.range (N + 1), c ^ j * y j := by
          rw [Finset.sum_range_succ]
          ring

end TauCeti
