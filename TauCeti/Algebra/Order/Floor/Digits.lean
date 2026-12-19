/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Leading digits of points of `[0, 1)`

For `x ≥ 0` in a linearly ordered semifield, `⌊bᵐ x⌋₊` records the first `m` base-`b` digits of
`x`, and dropping the last `d` of the first `m + d` digits is division by `bᵈ`. In base `2`,
`⌊2ᵐ x⌋₊ = j` says that `x` lies in the `j`-th dyadic interval `[j 2^{-m}, (j + 1) 2^{-m})`.
Two points `x < y` of `[0, 1)` in an Archimedean field lie in the two halves of a common dyadic
interval, `⌊2^{n + 1} x⌋₊ = 2k` and `⌊2^{n + 1} y⌋₊ = 2k + 1`, at exactly one level `n + 1`: the
first level at which their binary digits differ. This is the indexing of the dyadic Whitney
decomposition of `{(x, y) | x < y}` in `[0, 1)²`.

## Main results

* `TauCeti.floor_pow_mul_eq_div`: `⌊bᵐ x⌋₊ = ⌊b^{m + d} x⌋₊ / bᵈ`.
* `TauCeti.floor_pow_mul_eq_floor_pow_succ_mul_div`: the one-digit case
  `⌊bᵐ x⌋₊ = ⌊b^{m + 1} x⌋₊ / b`.
* `TauCeti.floor_pow_mul_eq_iff_mem_Ico`: `⌊bᵐ x⌋₊ = a` exactly when
  `x ∈ [a b^{-m}, (a + 1) b^{-m})`.
* `TauCeti.exists_forall_floor_pow_mul_lt`: points `0 ≤ x < y` have distinct base-`b` digits
  among the first `m`, for every large `m`.
* `TauCeti.exists_forall_floor_pow_mul_ne`: the same for any two distinct points `x, y ≥ 0`.
* `TauCeti.exists_floor_two_pow_mul_eq`: points `0 ≤ x < y < 1` lie in sibling dyadic intervals at
  some level.
* `TauCeti.eq_of_floor_two_pow_mul_eq`: that level and the common parent are unique.
* `TauCeti.disjoint_or_subset_Icc_dyadic`: an open interval containing none of the points
  `k / 2 ^ m`, `0 ≤ k ≤ 2 ^ m`, misses `(0, 1)` or lies in one dyadic interval of length `2 ^ (-m)`.
* `TauCeti.exists_lt_two_pow_mem_Icc_dyadic`: each point of `[0, 1]` lies in a dyadic interval
  `[k / 2 ^ m, (k + 1) / 2 ^ m]` with `k < 2 ^ m`.
-/

public section

namespace TauCeti

section Semifield

variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

/-- Truncating a base-`b` expansion: the first `m` digits of `x` are the first `m + d` digits with
the last `d` dropped. -/
theorem floor_pow_mul_eq_div (x : K) {b : ℕ} (hb : b ≠ 0) (m d : ℕ) :
    ⌊(b : K) ^ m * x⌋₊ = ⌊(b : K) ^ (m + d) * x⌋₊ / b ^ d := by
  rw [← Nat.floor_div_natCast]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

/-- Dropping the last of the first `m + 1` base-`b` digits of `x`:
`⌊bᵐ x⌋₊ = ⌊b^{m + 1} x⌋₊ / b`. -/
theorem floor_pow_mul_eq_floor_pow_succ_mul_div (x : K) {b : ℕ} (hb : b ≠ 0) (m : ℕ) :
    ⌊(b : K) ^ m * x⌋₊ = ⌊(b : K) ^ (m + 1) * x⌋₊ / b := by
  simpa using floor_pow_mul_eq_div x hb m 1

/-- The first `m` base-`b` digits of `x ≥ 0` are `a`, that is `⌊bᵐ x⌋₊ = a`, exactly when `x` lies
in the base-`b` interval `[a b^{-m}, (a + 1) b^{-m})`. -/
theorem floor_pow_mul_eq_iff_mem_Ico {x : K} (hx : 0 ≤ x) {b : ℕ} (hb : b ≠ 0) (m a : ℕ) :
    ⌊(b : K) ^ m * x⌋₊ = a ↔ x ∈ Set.Ico ((a : K) / (b : K) ^ m) (((a : K) + 1) / (b : K) ^ m) := by
  have hbm : (0 : K) < (b : K) ^ m := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hb)) m
  rw [Nat.floor_eq_iff (mul_nonneg hbm.le hx), Set.mem_Ico, div_le_iff₀ hbm, lt_div_iff₀ hbm,
    mul_comm]

/-- Two points lie in sibling dyadic intervals at no more than one level, and the common parent
interval at that level is unique. -/
theorem eq_of_floor_two_pow_mul_eq {x y : K} {n k n' k' : ℕ}
    (h₁ : ⌊2 ^ (n + 1) * x⌋₊ = 2 * k) (h₂ : ⌊2 ^ (n + 1) * y⌋₊ = 2 * k + 1)
    (h₁' : ⌊2 ^ (n' + 1) * x⌋₊ = 2 * k') (h₂' : ⌊2 ^ (n' + 1) * y⌋₊ = 2 * k' + 1) :
    n = n' ∧ k = k' := by
  have h (m d : ℕ) := floor_pow_mul_eq_div (b := 2) x two_ne_zero m d
  have h' (m d : ℕ) := floor_pow_mul_eq_div (b := 2) y two_ne_zero m d
  push_cast at h h'
  -- At a level where the digits differ, they differ at every finer level.
  have key : ∀ {n k n' k' : ℕ}, ⌊2 ^ (n + 1) * x⌋₊ = 2 * k → ⌊2 ^ (n + 1) * y⌋₊ = 2 * k + 1 →
      ⌊2 ^ (n' + 1) * x⌋₊ = 2 * k' → ⌊2 ^ (n' + 1) * y⌋₊ = 2 * k' + 1 → ¬ n < n' := by
    intro n k n' k' h₁ h₂ h₁' h₂' hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_iff_add_one_le.1 hlt)
    have ex := h (n + 1) d
    have ey := h' (n + 1) d
    have ex' := h (n + 1 + d) 1
    have ey' := h' (n + 1 + d) 1
    have : ⌊2 ^ (n + 1 + d) * x⌋₊ = ⌊2 ^ (n + 1 + d) * y⌋₊ := by omega
    rw [this] at ex
    omega
  have hn : n = n' := le_antisymm (not_lt.1 (key h₁' h₂' h₁ h₂)) (not_lt.1 (key h₁ h₂ h₁' h₂'))
  subst hn
  exact ⟨rfl, by omega⟩

omit [FloorSemiring K] in
/-- Each point of `[0, 1]` lies in a dyadic interval `[k / 2 ^ m, (k + 1) / 2 ^ m]` with
`k < 2 ^ m`: that of the largest such `k` with `k / 2 ^ m ≤ x`. -/
theorem exists_lt_two_pow_mem_Icc_dyadic (m : ℕ) {x : K} (hx : x ∈ Set.Icc (0 : K) 1) :
    ∃ k : ℕ, k < 2 ^ m ∧ x ∈ Set.Icc ((k : K) / 2 ^ m) ((k + 1) / 2 ^ m) := by
  classical
  have h2 : (0 : K) < 2 ^ m := by positivity
  have hone : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  set k := Nat.findGreatest (fun k : ℕ ↦ (k : K) / 2 ^ m ≤ x) (2 ^ m - 1)
  have hk : k ≤ 2 ^ m - 1 := Nat.findGreatest_le _
  refine ⟨k, by omega, Nat.findGreatest_spec (P := fun k : ℕ ↦ (k : K) / 2 ^ m ≤ x)
    (Nat.zero_le _) (by simpa using hx.1), ?_⟩
  rcases hk.lt_or_eq with hlt | heq
  · have h := Nat.findGreatest_is_greatest (P := fun k : ℕ ↦ (k : K) / 2 ^ m ≤ x)
      (Nat.lt_succ_self k) (by omega)
    rw [Nat.cast_add_one] at h
    exact (not_le.1 h).le
  · have hcast : (k : K) + 1 = 2 ^ m := by
      have : k + 1 = 2 ^ m := by omega
      exact_mod_cast this
    rw [hcast, div_self h2.ne']
    exact hx.2

end Semifield

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

/-- An open interval containing none of the dyadic points `k / 2 ^ m`, `0 ≤ k ≤ 2 ^ m`, either
misses `(0, 1)` or lies in one dyadic interval `[k / 2 ^ m, (k + 1) / 2 ^ m]` with `k < 2 ^ m`:
that of its midpoint. -/
theorem disjoint_or_subset_Icc_dyadic {m : ℕ} {a b : K}
    (hab : ∀ k : ℕ, k ≤ 2 ^ m → (k : K) / 2 ^ m ∉ Set.Ioo a b) :
    Disjoint (Set.Ioo a b) (Set.Ioo 0 1) ∨
      ∃ k : ℕ, k < 2 ^ m ∧ Set.Ioo a b ⊆ Set.Icc ((k : K) / 2 ^ m) ((k + 1) / 2 ^ m) := by
  have h2 : (0 : K) < 2 ^ m := by positivity
  rcases le_or_gt b a with hba | hab'
  · exact .inl (by rw [Set.Ioo_eq_empty (not_lt.2 hba)]; exact disjoint_bot_left)
  set c := (a + b) / 2
  have hac : a < c := by simp only [c]; linarith
  have hcb : c < b := by simp only [c]; linarith
  have h0 : (0 : K) ∉ Set.Ioo a b := by simpa using hab 0 (Nat.zero_le _)
  have h1 : (1 : K) ∉ Set.Ioo a b := by simpa [h2.ne'] using hab (2 ^ m) le_rfl
  rcases le_or_gt c 0 with hc0 | hc0
  · exact .inl (Set.disjoint_left.2 fun x hx hx' => h0 ⟨by linarith, by linarith [hx.2, hx'.1]⟩)
  rcases le_or_gt 1 c with hc1 | hc1
  · exact .inl (Set.disjoint_left.2 fun x hx hx' => h1 ⟨by linarith [hx.1, hx'.2], by linarith⟩)
  -- The dyadic interval containing the midpoint `c` has index `k = ⌊2 ^ m * c⌋`.
  set k := ⌊2 ^ m * c⌋₊
  have hk : k < 2 ^ m := by
    have : 2 ^ m * c < (2 ^ m : ℕ) := by push_cast; nlinarith
    exact (Nat.floor_lt (by positivity)).2 this
  have hkc : (k : K) / 2 ^ m ≤ c := by
    rw [div_le_iff₀ h2, mul_comm]
    exact Nat.floor_le (by positivity)
  have hck : c < ((k : K) + 1) / 2 ^ m := by
    rw [lt_div_iff₀ h2, mul_comm]
    exact Nat.lt_floor_add_one _
  have hak : (k : K) / 2 ^ m ≤ a := by
    by_contra h
    exact hab k hk.le ⟨not_le.1 h, by linarith⟩
  have hkb : b ≤ ((k : K) + 1) / 2 ^ m := by
    by_contra h
    have := hab (k + 1) hk
    push_cast at this
    exact this ⟨by linarith, not_le.1 h⟩
  exact .inr ⟨k, hk, fun x hx => ⟨hak.trans hx.1.le, hx.2.le.trans hkb⟩⟩

end Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  [Archimedean K]

/-- Two points `0 ≤ x < y` lie in distinct base-`b` intervals `[j b^{-m}, (j + 1) b^{-m})` of every
fine enough level `m`: once `bᵐ (y - x) > 1`, the integer parts of `bᵐ x` and `bᵐ y` differ. -/
theorem exists_forall_floor_pow_mul_lt {b x y : K} (hb : 1 < b) (hx : 0 ≤ x) (hxy : x < y) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ⌊b ^ m * x⌋₊ < ⌊b ^ m * y⌋₊ := by
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (y - x)⁻¹ hb
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hgap := (inv_lt_iff_one_lt_mul₀ (sub_pos.2 hxy)).1 hm₀
  have hpow : b ^ m₀ ≤ b ^ m := pow_le_pow_right₀ hb.le hm
  rw [Nat.lt_iff_add_one_le, ← Nat.floor_add_one (mul_nonneg (pow_nonneg (by linarith) m) hx)]
  exact Nat.floor_mono (by nlinarith)

/-- Two distinct points `x, y ≥ 0` lie in distinct base-`b` intervals `[j b^{-m}, (j + 1) b^{-m})`
of every fine enough level `m`. -/
theorem exists_forall_floor_pow_mul_ne {b x y : K} (hb : 1 < b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≠ y) : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ⌊b ^ m * x⌋₊ ≠ ⌊b ^ m * y⌋₊ := by
  rcases hxy.lt_or_gt with hlt | hlt
  · obtain ⟨m₀, hm₀⟩ := exists_forall_floor_pow_mul_lt hb hx hlt
    exact ⟨m₀, fun m hm ↦ (hm₀ m hm).ne⟩
  · obtain ⟨m₀, hm₀⟩ := exists_forall_floor_pow_mul_lt hb hy hlt
    exact ⟨m₀, fun m hm ↦ (hm₀ m hm).ne'⟩

/-- Two points `x < y` of `[0, 1)` lie in sibling dyadic intervals at some level: the first level
`n + 1` at which their binary digits differ. -/
theorem exists_floor_two_pow_mul_eq {x y : K} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    ∃ n k : ℕ, ⌊2 ^ (n + 1) * x⌋₊ = 2 * k ∧ ⌊2 ^ (n + 1) * y⌋₊ = 2 * k + 1 := by
  have hex : ∃ m : ℕ, ⌊2 ^ m * x⌋₊ ≠ ⌊2 ^ m * y⌋₊ := by
    obtain ⟨m, hm⟩ := exists_forall_floor_pow_mul_lt one_lt_two hx hxy
    exact ⟨m, (hm m le_rfl).ne⟩
  classical
  have hzero : ⌊2 ^ 0 * x⌋₊ = ⌊2 ^ 0 * y⌋₊ := by
    rw [pow_zero, one_mul, one_mul, Nat.floor_eq_zero.2 (hxy.trans hy), Nat.floor_eq_zero.2 hy]
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    exact this hzero
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero hpos)
  have hdiff := Nat.find_spec hex
  have hsame : ⌊2 ^ n * x⌋₊ = ⌊2 ^ n * y⌋₊ := by
    by_contra h
    exact Nat.find_min hex (by omega) h
  rw [hn] at hdiff
  have hle : ⌊2 ^ (n + 1) * x⌋₊ ≤ ⌊2 ^ (n + 1) * y⌋₊ := Nat.floor_mono (by gcongr)
  have h₁ := floor_pow_mul_eq_div (b := 2) x two_ne_zero n 1
  have h₂ := floor_pow_mul_eq_div (b := 2) y two_ne_zero n 1
  push_cast at h₁ h₂
  refine ⟨n, ⌊2 ^ n * x⌋₊, ?_, ?_⟩ <;> omega

end TauCeti
