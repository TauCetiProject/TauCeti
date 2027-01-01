/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Choosing multiples and step counts in Archimedean ordered structures

This file chooses a positive number of steps `n` with `L * n⁻¹ < c`, which splits a segment into `n`
steps of length `n⁻¹` with an error of at most `c`.

It also chooses the length of a finite geometric sequence of exponents. Given a ratio `r > 1`
and a target `s < r`, it finds a number `M ≥ 1` of steps such that the starting value
`s / r ^ M` lies below any prescribed `p > 0` while every term `s / r ^ M * r ^ k` with `k < M`
stays below `1`. Moser's iteration uses it to pick the exponents `p₀ χ^k` along which a reverse
Hölder inequality is iterated.

Finally, it chooses a dyadic scale `2ᵏ` comparable to a given length: for `ρ, n > 0` there is
an integer `k` with `4 · 2ᵏ n ≤ ρ < 8 · 2ᵏ n`. Covering arguments with dyadic cubes use it to fit
a cube of side `2ᵏ` and diameter `2ᵏ √d` into a ball of radius `ρ`, with `n = √d`. A bound
`a ^ (2 ^ j) ≤ m * R ^ (2 ^ j)` for every `j` forces `a ≤ R`, since the constant `m` is eventually
dominated by the powers of `a / R`. Likewise, for `r > 1` a nonnegative `u` whose multiples
`r ^ n * u` stay bounded is `0`. For `0 < a < 1` the half-open intervals `[a ^ (n + 1), a ^ n)`
partition `(0, 1)`; for `a = 1 / 2` this splits integrals over `(0, 1)` into dyadic pieces.
Similarly, for `s > 1` the intervals `(t / s ^ (k + 1), t / s ^ k]` cover `(0, t]`.
The integer powers of a single `0 < c < 1` separate `0 ≤ a < b` after raising `a` and `b` to a
common positive power.
A positive `ε` with `v₂ ε < v₁ ε` under two multiplicative maps `v₁ v₂` into the field acts on
slopes `v₂ u / v₁ u` by a factor below `1`, so an integer power of `ε` moves any positive slope
into a fundamental interval `[1, v₁ ε / v₂ ε)`.

In an Archimedean linearly ordered commutative ring, a quotient `a / b` is determined by how the
integer multiples of `a` and `b` compare, which identifies two quotients from such comparisons
without dividing.

Beyond ordered semifields, in an Archimedean linearly ordered additive group the integer
multiples `k • ℓ` of a nonzero element `ℓ` are unbounded above, whatever the sign of `ℓ`. For maps
of the strip `ℝ × Y` commuting with the translation by a period `ℓ`, it gives a multiple of the
period exceeding any prescribed distance. This shows that such maps are onto along horizontal
lines, and that the inverse of a positive twist lift twists negatively.

A function on a linearly ordered set, bounded below and with values in an Archimedean partially
ordered additive group, cannot decrease by at least a fixed positive amount at every step of an
infinite descending chain. So a nonempty subset of the domain along which it increases by at least
that amount between any two points has a least element.

Two power inequalities hold in Archimedean linearly ordered semirings with `ExistsAddOfLE`, which
need not be commutative or embed in a field. If the semiring is strictly ordered
(`IsStrictOrderedRing`), a bound `a ^ n ≤ (n + 1) * M ^ n` for every `n` forces `a ≤ M`, which turns
the binomial expansion into the ultrametric inequality for power-multiplicative functions. If it is
only ordered (`IsOrderedRing`) and `r > 1` is right regular, some power `R` of `r` has every `R ^ d`
greater than `∑ i < d, R ^ i`, which shows that an absolute value trivial on a base ring is `1` at
every nonzero algebraic element.

## Main results

* `Nat.exists_isLeast_dvd_and_lt_le_add`: the least multiple of `q` strictly above a nonnegative
  threshold exceeds it by at most `q`.
* `TauCeti.exists_pos_nat_mul_inv_lt`: for `0 < c` there is `n > 0` with `L * n⁻¹ < c`.
* `TauCeti.exists_div_pow_lt`: for `1 < r` and `0 < ε` there is `m` with `w / r ^ m < ε`.
* `TauCeti.exists_mul_pow_lt`: for `r < 1` and `0 < ε` there is `m` with `w * r ^ m < ε`.
* `TauCeti.exists_ge_geometric_bracket`: for `ρ < 1` and `0 < ε ≤ c * ρ ^ n`, there is `k ≥ n`
  with `c * ρ ^ (k + 1) < ε ≤ c * ρ ^ k`.
* `TauCeti.exists_lt_pow_mul`: for `1 < r` and `0 < u`, `r ^ n * u` is unbounded above.
* `TauCeti.finite_zpow_mul_mem_Icc`: for `1 < r`, `0 < u` and `0 < a`, only finitely many integers
  `n` satisfy `a ≤ r ^ n * u ≤ b`.
* `TauCeti.existsUnique_zpow_mul_mem_Ico`: for `1 < r`, `0 < u` and `0 < a`, exactly one integer
  `n` satisfies `a ≤ r ^ n * u < r * a`.
* `TauCeti.eq_zero_of_forall_pow_mul_le`: for `1 < r`, a nonnegative `u` with `r ^ n * u`
  bounded above for every `n` is `0`.
* `TauCeti.exists_div_pow_lt_and_forall_mul_pow_lt_one`: for `1 < r`, `s < r` and `0 < p`
  there is `M > 0` with `s / r ^ M < p` and `s / r ^ M * r ^ k < 1` for all `k < M`.
* `TauCeti.exists_nat_ge_and_div_le`: for `0 < δ` and `n₀ : ℕ` there are `n ≥ n₀` and `N > 0`
  with `1 / (N + 1) ≤ δ` and `2 * n / N ≤ δ`.
* `TauCeti.exists_four_mul_two_zpow_mul_le_and_lt`: for `ρ, n > 0` there is `k : ℤ` with
  `4 · 2ᵏ n ≤ ρ < 8 · 2ᵏ n`.
* `TauCeti.le_of_forall_pow_two_pow_le`: if `a ^ (2 ^ j) ≤ m * R ^ (2 ^ j)` for every `j` and
  `0 < R`, then `a ≤ R`.
* `TauCeti.exists_pow_lt_zpow_lt_pow`: for `0 ≤ a < b` and `0 < c < 1` there are `n > 0` and
  `m : ℤ` with `a ^ n < c ^ m < b ^ n`.
* `TauCeti.iUnion_Ico_pow_succ_pow`: for `0 < a < 1` the intervals `[a ^ (n + 1), a ^ n)`
  partition `(0, 1)`.
* `TauCeti.iUnion_Ioc_div_pow_succ_div_pow`: for `s > 1` the intervals
  `(t / s ^ (k + 1), t / s ^ k]` cover `(0, t]`.
* `TauCeti.exists_zpow_mul_map_le_map_and_map_lt_map`: for multiplicative maps `v₁ v₂`, `u`
  positive under both and `0 < v₂ ε < v₁ ε`, some `εᵏ u` has slope `v₂ / v₁` in
  `[1, v₁ ε / v₂ ε)`.
* `TauCeti.mul_eq_mul_of_forall_intCast_mul_le_iff`: if `p * a ≤ q * b ↔ p * c ≤ q * d` for all
  integers `p` and `q`, then `c * b = d * a`.
* `TauCeti.exists_lt_zsmul`: in an Archimedean linearly ordered additive group, the integer
  multiples of a nonzero element are unbounded above.
* `Set.Nonempty.exists_isLeast_of_add_le`: a nonempty subset of a linear order along which a
  function bounded below, with values in an Archimedean partially ordered additive group, increases
  by at least `ε > 0` between any two points has a least element.
* `Antitone.iSup_pos_eq_iSup_one_div`: for an antitone family on an Archimedean field, the
  supremum over the positive parameters is the supremum over the parameters `1 / (m + 1)`.
* `TauCeti.exists_nnrat_btwn`: in an Archimedean ordered field, between an element and a larger
  positive element there is a nonnegative rational.
* `TauCeti.le_of_forall_pow_le_succ_mul_pow`: in an Archimedean linearly ordered strictly ordered
  semiring with `ExistsAddOfLE`, if `a ^ n ≤ (n + 1) * M ^ n` for all `n : ℕ`, then `a ≤ M`.
* `TauCeti.not_forall_exists_pow_le_sum_range`: in an Archimedean linearly ordered semiring with
  `ExistsAddOfLE`, there is no right regular `r > 1` such that every power `r ^ m` satisfies
  `(r ^ m) ^ d ≤ ∑ i < d, (r ^ m) ^ i` for some `d`.
-/

public section

namespace TauCeti

/-- In an Archimedean ordered field, between an element and a larger positive element there is a
nonnegative rational. -/
theorem exists_nnrat_btwn {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {a b : K} (h : a < b) (hb : 0 < b) : ∃ q : ℚ≥0, a < q ∧ (q : K) < b := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (max_lt h hb)
  have hq : 0 ≤ q := by exact_mod_cast ((le_max_right a 0).trans_lt h₁).le
  have hcast : ((q.toNNRat : ℚ≥0) : K) = q := by
    rw [← Rat.cast_nnratCast, Rat.coe_toNNRat q hq]
  exact ⟨q.toNNRat, hcast ▸ (le_max_left a 0).trans_lt h₁, hcast ▸ h₂⟩

end TauCeti

namespace Nat

/-- For `0 < q` and `0 ≤ t`, the least natural multiple of `q` strictly above `t` is at most
`t + q`. -/
theorem exists_isLeast_dvd_and_lt_le_add {R : Type*} [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [Archimedean R] {q : ℕ} (hq : 0 < q) {t : R} (ht : 0 ≤ t) :
    ∃ b : ℕ, IsLeast {n : ℕ | q ∣ n ∧ t < (n : R)} b ∧ (b : R) ≤ t + q := by
  classical
  have hex : ∃ n : ℕ, q ∣ n ∧ t < (n : R) := by
    obtain ⟨k, hk⟩ := exists_lt_nsmul (Nat.cast_pos.mpr hq : (0 : R) < q) t
    exact ⟨k * q, dvd_mul_left q k, by simpa only [nsmul_eq_mul, Nat.cast_mul] using hk⟩
  have hex' : ∃ b : ℕ, IsLeast {n : ℕ | q ∣ n ∧ t < (n : R)} b :=
    ⟨Nat.find hex, Nat.isLeast_find hex⟩
  obtain ⟨b, hb⟩ := hex'
  refine ⟨b, hb, ?_⟩
  obtain ⟨⟨k, rfl⟩, hlt⟩ := hb.1
  cases k with
  | zero => exact (ht.not_gt (by simpa using hlt)).elim
  | succ k =>
    have hk : ((q * k : ℕ) : R) ≤ t := by
      by_contra! h
      exact (Nat.mul_lt_mul_of_pos_left k.lt_succ_self hq).not_ge (hb.2 ⟨dvd_mul_right q k, h⟩)
    simpa only [Nat.mul_succ, Nat.cast_add] using add_le_add_left hk (q : R)

end Nat

namespace TauCeti

variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

/-- For `r > 1`, `s < r` and `p > 0` there is a number `M ≥ 1` of steps such that the
starting value `s / r ^ M` is below `p`, and the terms `s / r ^ M * r ^ k` of the geometric
sequence for the steps `k < M` stay below `1`. -/
theorem exists_div_pow_lt_and_forall_mul_pow_lt_one [ExistsAddOfLE K] {r s p : K} (hr : 1 < r)
    (hsr : s < r) (hp : 0 < p) :
    ∃ M : ℕ, 0 < M ∧ s / r ^ M < p ∧ ∀ k < M, s / r ^ M * r ^ k < 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (s / p) hr
  refine ⟨m + 1, m.succ_pos, ?_, fun k hk => ?_⟩
  · rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hp]
    exact hm.trans_le (pow_le_pow_right₀ hr.le m.le_succ)
  · rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    calc s * r ^ k < r * r ^ k := by gcongr
      _ = r ^ (k + 1) := (pow_succ' r k).symm
      _ ≤ r ^ (m + 1) := pow_le_pow_right₀ hr.le hk

/-- For `r > 1` and `ε > 0`, dividing any `w` by a large enough power of `r` brings it below
`ε`. -/
theorem exists_div_pow_lt [ExistsAddOfLE K] (w : K) {r ε : K} (hr : 1 < r) (hε : 0 < ε) :
    ∃ m : ℕ, w / r ^ m < ε := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (w / ε) hr
  refine ⟨m, ?_⟩
  rw [div_lt_iff₀ (pow_pos (zero_lt_one.trans hr) m), ← div_lt_iff₀' hε]
  exact hm

/-- For `r < 1` and `ε > 0`, multiplying any `w` by some power of `r` brings it below `ε`. -/
theorem exists_mul_pow_lt [ExistsAddOfLE K] (w : K) {r ε : K} (hr : r < 1) (hε : 0 < ε) :
    ∃ m : ℕ, w * r ^ m < ε := by
  rcases le_or_gt w 0 with hw | hw
  · exact ⟨0, by simpa using hw.trans_lt hε⟩
  · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hw) hr
    exact ⟨m, (lt_div_iff₀' hw).1 hm⟩

/-- For `ρ < 1` and `0 < ε ≤ c * ρ ^ n`, there is an index `k ≥ n` bracketing `ε` between
consecutive geometric terms: `c * ρ ^ (k + 1) < ε ≤ c * ρ ^ k`. -/
theorem exists_ge_geometric_bracket [ExistsAddOfLE K] {c ρ ε : K} {n : ℕ} (hρ₁ : ρ < 1)
    (hε₀ : 0 < ε) (hε : ε ≤ c * ρ ^ n) :
    ∃ k ≥ n, c * ρ ^ (k + 1) < ε ∧ ε ≤ c * ρ ^ k := by
  rcases le_or_gt ρ 0 with hρ | hρ₀
  · exact ⟨n, le_rfl, by
      rw [pow_succ, ← mul_assoc]
      exact (mul_nonpos_of_nonneg_of_nonpos (hε₀.trans_le hε).le hρ).trans_lt hε₀, hε⟩
  · have hc : 0 < c := pos_of_mul_pos_left (hε₀.trans_le hε) (pow_pos hρ₀ n).le
    obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near_of_lt_one (div_pos hε₀ hc)
      ((div_le_iff₀' hc).2 (hε.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ hρ₀.le hρ₁.le)
        hc.le))) hρ₀ hρ₁
    rw [lt_div_iff₀' hc] at hk₁
    rw [div_le_iff₀' hc] at hk₂
    have hnk : n ≤ k := by
      have := (pow_lt_pow_iff_right_of_lt_one₀ hρ₀ hρ₁).1
        (lt_of_mul_lt_mul_left (hk₁.trans_le hε) hc.le)
      omega
    exact ⟨k, hnk, hk₁, hk₂⟩

/-- A geometric sequence with positive initial value and ratio greater than one is unbounded. -/
theorem exists_lt_pow_mul [ExistsAddOfLE K] {r u : K} (hr : 1 < r) (hu : 0 < u) (w : K) :
    ∃ n : ℕ, w < r ^ n * u := by
  obtain ⟨n, hn⟩ := exists_div_pow_lt w hr hu
  exact ⟨n, (div_lt_iff₀' (pow_pos (zero_lt_one.trans hr) n)).mp hn⟩

/-- Only finitely many terms `r ^ n * u`, `n : ℤ`, of a geometric sequence with `r > 1` and `u > 0`
lie in an interval `[a, b]` with `a > 0`. The semifield satisfies `ExistsAddOfLE`. -/
theorem finite_zpow_mul_mem_Icc [ExistsAddOfLE K] {r u a b : K} (hr : 1 < r) (hu : 0 < u)
    (ha : 0 < a) : {n : ℤ | r ^ n * u ∈ Set.Icc a b}.Finite := by
  obtain ⟨N, hN⟩ := exists_lt_pow_mul hr hu b
  obtain ⟨M, hM⟩ := exists_lt_pow_mul hr ha u
  refine (Set.finite_Icc (-(M : ℤ)) N).subset fun n hn ↦ ⟨?_, ?_⟩
  · have h : r ^ (-(M : ℤ)) * u < r ^ n * u := by
      refine lt_of_lt_of_le ?_ hn.1
      rwa [zpow_neg, zpow_natCast, inv_mul_lt_iff₀ (pow_pos (zero_lt_one.trans hr) M)]
    exact ((zpow_lt_zpow_iff_right₀ hr).mp (lt_of_mul_lt_mul_right h hu.le)).le
  · have h : r ^ n * u < r ^ (N : ℤ) * u := by
      rw [zpow_natCast]
      exact hn.2.trans_lt hN
    exact ((zpow_lt_zpow_iff_right₀ hr).mp (lt_of_mul_lt_mul_right h hu.le)).le

/-- For `r > 1`, `u > 0` and `a > 0`, exactly one term `r ^ n * u`, `n : ℤ`, lies in the half-open
interval `[a, r * a)`. The semifield satisfies `ExistsAddOfLE`. -/
theorem existsUnique_zpow_mul_mem_Ico [ExistsAddOfLE K] {r u a : K} (hr : 1 < r) (hu : 0 < u)
    (ha : 0 < a) : ∃! n : ℤ, r ^ n * u ∈ Set.Ico a (r * a) := by
  let e := (Nonneg.unitsEquivPos K).symm
  have h := existsUnique_mul_zpow_mem_Ico (a := e ⟨r, zero_lt_one.trans hr⟩)
    (by simpa only [e, ← Units.val_lt_val, ← Nonneg.val_lt_val, Units.val_one, Nonneg.coe_one,
      Nonneg.val_unitsEquivPos_symm_apply_val] using hr) (e ⟨u, hu⟩) (e ⟨a, ha⟩)
  simpa only [e, Set.mem_Ico, ← Units.val_le_val, ← Units.val_lt_val, ← Nonneg.val_le_val,
    ← Nonneg.val_lt_val, Units.val_mul, Units.val_zpow_eq_zpow_val, Nonneg.coe_mul,
    Nonneg.coe_zpow, Nonneg.val_unitsEquivPos_symm_apply_val, mul_comm] using h

/-- A nonnegative `u` whose multiples `r ^ n * u` by the powers of some `r > 1` are bounded above
is `0`. -/
theorem eq_zero_of_forall_pow_mul_le [ExistsAddOfLE K] {r u δ : K} (hr : 1 < r) (hu : 0 ≤ u)
    (h : ∀ n : ℕ, r ^ n * u ≤ δ) : u = 0 := by
  by_contra hu'
  obtain ⟨n, hn⟩ := exists_lt_pow_mul hr (hu.lt_of_ne (Ne.symm hu')) δ
  exact (h n).not_gt hn

/-- For any `L` and `c > 0` there is a positive integer `n` with `L * n⁻¹ < c`. -/
theorem exists_pos_nat_mul_inv_lt (L : K) {c : K} (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧ L * (n : K)⁻¹ < c := by
  obtain ⟨m, hm⟩ := exists_nat_gt (L / c)
  refine ⟨m + 1, m.succ_pos, ?_⟩
  rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity), ← div_lt_iff₀' hc]
  exact hm.trans (by simp)

/-- For `δ > 0` and any `n₀`, there are a positive `n ≥ n₀` and a positive `N` so large that both
`1 / (N + 1)` and `2 * n / N` are at most `δ`. -/
theorem exists_nat_ge_and_div_le {δ : K} (hδ : 0 < δ) (n₀ : ℕ) :
    ∃ n N : ℕ, 0 < n ∧ n₀ ≤ n ∧ 0 < N ∧ 1 / ((N : K) + 1) ≤ δ ∧ 2 * (n : K) / N ≤ δ := by
  obtain ⟨N, hNpos, h2⟩ := exists_pos_nat_mul_inv_lt (2 * ((n₀ + 1 : ℕ) : K)) hδ
  rw [← div_eq_mul_inv] at h2
  refine ⟨n₀ + 1, N, n₀.succ_pos, n₀.le_succ, hNpos, ?_, h2.le⟩
  calc 1 / ((N : K) + 1) ≤ 1 / N :=
        one_div_le_one_div_of_le (Nat.cast_pos.2 hNpos) (le_add_of_nonneg_right zero_le_one)
    _ ≤ 2 * ((n₀ + 1 : ℕ) : K) / N := by gcongr; norm_cast; omega
    _ ≤ δ := h2.le

/-- The integer powers of a single `0 < c < 1` separate two elements `0 ≤ a < b` after raising
these to a common positive power. -/
theorem exists_pow_lt_zpow_lt_pow [ExistsAddOfLE K] {a b c : K} (ha : 0 ≤ a) (hab : a < b)
    (hc₀ : 0 < c) (hc₁ : c < 1) : ∃ (n : ℕ) (m : ℤ), 0 < n ∧ a ^ n < c ^ m ∧ c ^ m < b ^ n := by
  have hb := ha.trans_lt hab
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc₀ ((div_lt_one hb).mpr hab)
  rw [div_pow, div_lt_iff₀' (pow_pos hb _)] at hn
  obtain ⟨m, hl, hr⟩ := exists_zpow_btwn_of_lt_mul hn (pow_pos hb _) hc₀ hc₁
  exact ⟨n, m, Nat.pos_of_ne_zero (by rintro rfl; simpa using hl.trans hr), hl, hr⟩

section Field

variable {L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L] [Archimedean L]

/-- A dyadic scale `2ᵏ` with `4 · 2ᵏ n ≤ ρ < 8 · 2ᵏ n`, for `ρ, n > 0`. -/
theorem exists_four_mul_two_zpow_mul_le_and_lt {ρ n : L} (hρ : 0 < ρ) (hn : 0 < n) :
    ∃ k : ℤ, 4 * 2 ^ k * n ≤ ρ ∧ ρ / 4 < 2 * 2 ^ k * n := by
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow (x := ρ / (4 * n)) (by positivity) one_lt_two
  rw [le_div_iff₀ (by positivity)] at hk1
  rw [div_lt_iff₀ (by positivity), zpow_add_one₀ two_ne_zero] at hk2
  exact ⟨k, by linarith, by linarith⟩

/-- If `a ^ (2 ^ j) ≤ m * R ^ (2 ^ j)` for every `j`, with `0 < R`, then `a ≤ R`. -/
theorem le_of_forall_pow_two_pow_le {a R m : L} (hR : 0 < R)
    (h : ∀ j : ℕ, a ^ 2 ^ j ≤ m * R ^ 2 ^ j) : a ≤ R := by
  by_contra hlt
  push Not at hlt
  have hq : 1 < a / R := (one_lt_div hR).2 hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt m hq
  have h2n : (a / R) ^ n ≤ (a / R) ^ 2 ^ n := pow_le_pow_right₀ hq.le Nat.lt_two_pow_self.le
  have := h n
  rw [← div_le_iff₀ (pow_pos hR _), ← div_pow] at this
  linarith

/-- For `0 < a < 1`, the half-open intervals `[a ^ (n + 1), a ^ n)`, `n ∈ ℕ`, cover `(0, 1)`
exactly. -/
theorem iUnion_Ico_pow_succ_pow {a : L} (ha₀ : 0 < a) (ha₁ : a < 1) :
    ⋃ n : ℕ, Set.Ico (a ^ (n + 1)) (a ^ n) = Set.Ioo 0 1 := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ioo]
  constructor
  · rintro ⟨n, hn₁, hn₂⟩
    exact ⟨(pow_pos ha₀ _).trans_le hn₁, hn₂.trans_le (pow_le_one₀ ha₀.le ha₁.le)⟩
  · rintro ⟨ht₀, ht₁⟩
    obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near_of_lt_one ht₀ ht₁.le ha₀ ha₁
    rcases hn₂.lt_or_eq with hn₂ | rfl
    · exact ⟨n, hn₁.le, hn₂⟩
    · -- `t = a ^ n` with `n ≠ 0` lies at the left end of the `(n - 1)`-th interval
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by rintro rfl; simp at ht₁)
      exact ⟨m, le_rfl, pow_lt_pow_right_of_lt_one₀ ha₀ ha₁ m.lt_succ_self⟩

/-- For `s > 1`, the half-open intervals `(t / s ^ (k + 1), t / s ^ k]`, `k ∈ ℕ`, cover `(0, t]`
exactly. For `t ≤ 0` both sides are empty. -/
theorem iUnion_Ioc_div_pow_succ_div_pow {s : L} (hs : 1 < s) (t : L) :
    ⋃ k : ℕ, Set.Ioc (t / s ^ (k + 1)) (t / s ^ k) = Set.Ioc 0 t := by
  have hs₀ : 0 < s := zero_lt_one.trans hs
  refine Set.Subset.antisymm (Set.iUnion_subset fun k u ⟨hu, hu'⟩ ↦ ?_) fun u ⟨hu, hut⟩ ↦ ?_
  · -- A nonempty interval forces `0 < t`, since `t / s ^ (k + 1) ≥ t / s ^ k` when `t ≤ 0`.
    have ht : 0 < t := by
      by_contra! ht
      have hneg : t / s ^ k ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht (pow_pos hs₀ k).le
      have hle : t / s ^ k ≤ t / s ^ (k + 1) := by
        rw [pow_succ, ← div_div, le_div_iff₀ hs₀]
        nlinarith
      exact (hu.trans_le hu').not_ge hle
    exact ⟨(div_pos ht (pow_pos hs₀ _)).trans hu, hu'.trans (div_le_self ht.le (one_le_pow₀ hs.le))⟩
  · obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hu).2 hut) hs
    refine Set.mem_iUnion.2 ⟨k, ?_, ?_⟩
    · rwa [div_lt_iff₀ (pow_pos hs₀ _), ← div_lt_iff₀' hu]
    · rwa [le_div_iff₀ (pow_pos hs₀ _), ← le_div_iff₀' hu]

/-- **Normalising a slope by powers.** Let `v₁ v₂` be multiplicative maps from a group with zero
to `L`, let `u` be positive under both, and let `0 < v₂ ε < v₁ ε`. Then an integer power of
`ε` moves the slope `v₂ u / v₁ u` into `[1, v₁ ε / v₂ ε)`: there is `k : ℤ` with
`v₁ (εᵏ u) ≤ v₂ (εᵏ u)` and `v₂ (ε εᵏ u) < v₁ (ε εᵏ u)`. -/
theorem exists_zpow_mul_map_le_map_and_map_lt_map {G₀ H : Type*} [GroupWithZero G₀]
    [FunLike H G₀ L] [MonoidWithZeroHomClass H G₀ L] {v₁ v₂ : H} {ε u : G₀} (hε₂ : 0 < v₂ ε)
    (hε : v₂ ε < v₁ ε) (hu₁ : 0 < v₁ u) (hu₂ : 0 < v₂ u) :
    ∃ k : ℤ, v₁ (ε ^ k * u) ≤ v₂ (ε ^ k * u) ∧ v₂ (ε * (ε ^ k * u)) < v₁ (ε * (ε ^ k * u)) := by
  have hε₁ : 0 < v₁ ε := hε₂.trans hε
  have hε₀ : ε ≠ 0 := fun h₀ ↦ by simp [h₀] at hε₁
  set σ : G₀ → L := fun x ↦ v₂ x / v₁ x with hσ
  have hσmul : ∀ x y, σ (x * y) = σ x * σ y := fun x y ↦ by
    simp only [hσ, map_mul, mul_div_mul_comm]
  have hσzpow : ∀ n : ℤ, σ (ε ^ n) = σ ε ^ n := fun n ↦ by simp only [hσ, map_zpow₀, div_zpow]
  have hr₀ : 0 < σ ε := div_pos hε₂ hε₁
  obtain ⟨k, hk₁, hk₂⟩ := exists_mem_Ico_zpow (x := σ u) (y := (σ ε)⁻¹) (div_pos hu₂ hu₁)
    (one_lt_inv₀ hr₀ |>.2 ((div_lt_one hε₁).2 hε))
  have hcancel : ∀ n : ℤ, σ ε ^ n * (σ ε)⁻¹ ^ n = 1 := fun n ↦ by
    rw [← mul_zpow, mul_inv_cancel₀ hr₀.ne', one_zpow]
  have hpos : ∀ n : ℤ, 0 < v₁ (ε ^ n * u) := fun n ↦ by
    rw [map_mul, map_zpow₀]; exact mul_pos (zpow_pos hε₁ n) hu₁
  have h₀ : 1 ≤ σ (ε ^ k * u) := by
    rw [hσmul, hσzpow, ← hcancel k]
    exact mul_le_mul_of_nonneg_left hk₁ (zpow_pos hr₀ k).le
  have h₁ : σ (ε ^ (1 + k) * u) < 1 := by
    rw [hσmul, hσzpow, ← hcancel (1 + k), add_comm 1 k]
    exact mul_lt_mul_of_pos_left hk₂ (zpow_pos hr₀ _)
  refine ⟨k, (one_le_div (hpos k)).1 h₀, ?_⟩
  rw [← mul_assoc, ← zpow_one_add₀ hε₀]
  exact (div_lt_one (hpos _)).1 h₁

end Field

/-- In an Archimedean linearly ordered commutative ring, if the integer multiples of `a` and `b`
compare like those of `c` and `d`, then `a / b = c / d`, written without division:
`c * b = d * a`. -/
theorem mul_eq_mul_of_forall_intCast_mul_le_iff {L : Type*} [CommRing L] [LinearOrder L]
    [IsStrictOrderedRing L] [Archimedean L] {a b c d : L}
    (h : ∀ p q : ℤ, p * a ≤ q * b ↔ p * c ≤ q * d) : c * b = d * a := by
  -- Comparing with `p = 0` shows that `b` and `d` have the same sign.
  have h₀ : ∀ q : ℤ, 0 ≤ q * b ↔ 0 ≤ q * d := fun q ↦ by
    simpa only [Int.cast_zero, zero_mul] using h 0 q
  wlog hb : 0 < b generalizing b d
  · rcases (not_lt.1 hb).lt_or_eq with hb | rfl
    · have := this (b := -b) (d := -d) (fun p q ↦ by simpa using h p (-q))
        (fun q ↦ by simpa using h₀ (-q)) (neg_pos.2 hb)
      linarith
    · have h₁ := h₀ 1
      have h₂ := h₀ (-1)
      simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, mul_zero,
        le_refl, true_iff, neg_nonneg] at h₁ h₂
      rw [le_antisymm h₂ h₁, zero_mul, mul_zero]
  have hd : 0 < d := by
    have h₂ := h₀ (-1)
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_nonneg] at h₂
    exact lt_of_not_ge fun hd ↦ hb.not_ge (h₂.2 hd)
  -- If `a / b` and `c / d` differed, some integer quotient `q / p` would separate them.
  have key : ∀ {a b c d : L}, 0 < b → 0 < d → (∀ p q : ℤ, p * a ≤ q * b ↔ p * c ≤ q * d) →
      ¬ c * b < d * a := by
    intro a b c d hb hd h hlt
    have hbd : 0 < b * d := mul_pos hb hd
    obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.2 hlt) (b * d)
    obtain ⟨k, hk₁, hk₂⟩ := (existsUnique_zsmul_near_of_pos hbd (n * c * b)).exists
    rw [nsmul_eq_mul] at hn
    rw [zsmul_eq_mul] at hk₁ hk₂
    have hq₁ : ((k + 1 : ℤ) : L) * b * d < (n : ℤ) * a * d := by push_cast at hk₂ ⊢; nlinarith
    have hq₂ : (n : ℤ) * c * b < ((k + 1 : ℤ) : L) * d * b := by push_cast at hk₂ ⊢; nlinarith
    have h₁ : ((k + 1 : ℤ) : L) * b < (n : ℤ) * a := lt_of_mul_lt_mul_right hq₁ hd.le
    have h₂ : ((n : ℤ) : L) * c < ((k + 1 : ℤ) : L) * d := lt_of_mul_lt_mul_right hq₂ hb.le
    exact h₁.not_ge ((h n (k + 1)).2 h₂.le)
  rcases lt_trichotomy (c * b) (d * a) with hlt | heq | hgt
  · exact (key hb hd h hlt).elim
  · exact heq
  · exact (key hd hb (fun p q ↦ (h p q).symm) (by linarith)).elim

/-- In an Archimedean linearly ordered additive group, some integer multiple of a nonzero element
`ℓ` exceeds any given `r`, whatever the sign of `ℓ`. -/
theorem exists_lt_zsmul {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
    [Archimedean M] {ℓ : M} (hℓ : ℓ ≠ 0) (r : M) : ∃ k : ℤ, r < k • ℓ := by
  rcases hℓ.lt_or_gt with h | h
  · obtain ⟨n, hn⟩ := exists_lt_nsmul (neg_pos.2 h) r
    exact ⟨-n, by rwa [neg_zsmul, natCast_zsmul, ← neg_nsmul]⟩
  · obtain ⟨n, hn⟩ := exists_lt_nsmul h r
    exact ⟨n, by rwa [natCast_zsmul]⟩

/-- For an antitone family on an Archimedean field, the supremum over the positive parameters
`ε > 0` is the supremum over the parameters `1 / (m + 1)`. -/
theorem _root_.Antitone.iSup_pos_eq_iSup_one_div {α : Type*} [CompleteLattice α] {f : K → α}
    (hf : Antitone f) : ⨆ (ε : K) (_ : 0 < ε), f ε = ⨆ m : ℕ, f (1 / (m + 1)) := by
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_)
    (iSup_le fun m ↦ le_iSup₂_of_le (1 / (m + 1)) Nat.one_div_pos_of_nat le_rfl)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact le_iSup_of_le m (hf hm.le)

/-- In an Archimedean linearly ordered strictly ordered semiring with `ExistsAddOfLE`, if
`a ^ n ≤ (n + 1) * M ^ n` for all `n : ℕ`, then `a ≤ M`.

This is the growth step in the binomial argument for
`IsPowMul.isNonarchimedean_of_forall_natCast_le_one`. For `S = ℝ` it is part of the proof of
Mathlib's `IsUltrametricDist.isUltrametricDist_of_forall_pow_norm_le_nsmul_pow_max_one_norm`: the
powers of a ratio `a / M > 1` eventually exceed `n + 1`. Here the ratio is replaced by a fraction
`(k + 1) / k > 1` with `(k + 1) • M ≤ k • a`. -/
theorem le_of_forall_pow_le_succ_mul_pow {S : Type*} [Semiring S] [LinearOrder S]
    [IsStrictOrderedRing S] [ExistsAddOfLE S] [Archimedean S] {a M : S}
    (hpow : ∀ n : ℕ, a ^ n ≤ ((n + 1 : ℕ) : S) * M ^ n) : a ≤ M := by
  rcases le_or_gt M 0 with hM0 | hM
  · have h1 := hpow 1
    simp only [pow_one, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h1
    exact h1.trans (add_le_of_nonpos_right hM0)
  by_contra! hlt
  obtain ⟨d, hd, hxy⟩ := exists_pos_add_of_lt' hlt
  obtain ⟨k, hk⟩ := Archimedean.arch M hd
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hM.not_ge (by simpa [h0] using hk)
  have hstep : (k + 1) • M ≤ k • (M + d) := by
    rw [succ_nsmul, nsmul_add]; exact add_le_add_right hk _
  have hnat_le (n : ℕ) : (k + 1) ^ n ≤ k ^ n * (n + 1) := by
    refine Nat.cast_le.mp (le_of_mul_le_mul_right ?_ (pow_pos hM n))
    calc ((k + 1) ^ n : ℕ) * M ^ n = ((k + 1) • M) ^ n := by
            rw [nsmul_eq_mul, (Nat.cast_commute _ _).mul_pow, Nat.cast_pow]
      _ ≤ (k • (M + d)) ^ n := pow_le_pow_left₀ (nsmul_nonneg hM.le _) hstep n
      _ = (k ^ n : ℕ) * a ^ n := by
            rw [nsmul_eq_mul, (Nat.cast_commute _ _).mul_pow, Nat.cast_pow, hxy]
      _ ≤ (k ^ n : ℕ) * (((n + 1 : ℕ) : S) * M ^ n) :=
            mul_le_mul_of_nonneg_left (hpow n) (Nat.cast_nonneg _)
      _ = ((k ^ n * (n + 1) : ℕ) : S) * M ^ n := by rw [Nat.cast_mul, mul_assoc]
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  obtain ⟨n, hn⟩ := Real.exists_natCast_add_one_lt_pow_of_one_lt
    ((one_lt_div hk_real).mpr (by linarith : (k : ℝ) < k + 1))
  rw [div_pow, lt_div_iff₀ (pow_pos hk_real n), mul_comm] at hn
  exact hn.not_ge (by exact_mod_cast hnat_le n)

/-- In an Archimedean linearly ordered semiring with `ExistsAddOfLE`, there is no right regular
element `r > 1` such that every power `r ^ m` satisfies `(r ^ m) ^ d ≤ ∑ i < d, (r ^ m) ^ i` for
some `d`. -/
theorem not_forall_exists_pow_le_sum_range {S : Type*} [Semiring S] [LinearOrder S]
    [IsOrderedRing S] [ExistsAddOfLE S] [Archimedean S] {r : S} (hr : 1 < r)
    (hreg : IsRightRegular r) :
    ¬ ∀ m : ℕ, ∃ d : ℕ, (r ^ m) ^ d ≤ ∑ i ∈ Finset.range d, (r ^ m) ^ i := by
  intro hpoly
  have : Nontrivial S := ⟨⟨1, r, hr.ne⟩⟩
  -- `1 = 2` would make every multiple of `1` at most `1`, bounding `r` by `1`.
  have h12 : (1 : S) ≠ 1 + 1 := fun h12 ↦ by
    have hn1 (n : ℕ) : n • (1 : S) ≤ 1 := by
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul]; exact (add_le_add_left ih 1).trans_eq h12.symm
    obtain ⟨n, hn⟩ := Archimedean.arch r (zero_lt_one' S)
    exact hr.not_ge (hn.trans (hn1 n))
  obtain ⟨d, hd, rfl⟩ := exists_pos_add_of_lt' hr
  obtain ⟨m, hm⟩ := Archimedean.arch (2 : S) hd
  -- By Bernoulli's inequality some power of `r` has the form `e + 1` with `2 ≤ e`.
  obtain ⟨e, he, hR⟩ : ∃ e, 2 ≤ e ∧ (1 + d) ^ m = e + 1 := by
    have hbern : 1 + m • d ≤ (1 + d) ^ m := by
      simpa only [nsmul_eq_mul] using
        one_add_le_pow_of_two_add_nonneg (add_nonneg zero_le_two hd.le) m
    rcases hbern.eq_or_lt with hR | hlt
    · exact ⟨m • d, hm, by rw [← hR, add_comm]⟩
    · obtain ⟨c, hc, hR⟩ := exists_pos_add_of_lt' hlt
      exact ⟨m • d + c, hm.trans (le_add_of_nonneg_right hc.le),
        by rw [← hR, add_assoc, add_comm]⟩
  have he0 (n : ℕ) : 0 ≤ (e + 1) ^ n :=
    pow_nonneg (add_nonneg (zero_le_two.trans he) zero_le_one) n
  obtain ⟨k, hk⟩ := hpoly m
  rw [hR] at hk
  -- `(e + 1) ^ k` absorbs its own double, and cancelling it gives `1 = 2`.
  have hdouble : (e + 1) ^ k = (e + 1) ^ k + (e + 1) ^ k :=
    (le_add_of_nonneg_left (he0 k)).antisymm <| calc
      (e + 1) ^ k + (e + 1) ^ k ≤ (∑ i ∈ Finset.range k, (e + 1) ^ i) * 2 := by
        rw [mul_two]; exact add_le_add hk hk
      _ ≤ (∑ i ∈ Finset.range k, (e + 1) ^ i) * e + 1 :=
        (mul_le_mul_of_nonneg_left he (Finset.sum_nonneg fun i _ ↦ he0 i)).trans
          (le_add_of_nonneg_right zero_le_one)
      _ = (e + 1) ^ k := geom_sum_mul_add e k
  exact h12 (((hreg.pow m).pow k) (by simpa only [hR, one_mul, add_mul] using hdouble))

end TauCeti

/-- Let `S` be a nonempty subset of a linear order, and let `f` be a function bounded below on `S`,
with values in an Archimedean partially ordered additive group. If `f` increases by at least `ε > 0`
between any two points of `S`, then `S` has a least element. -/
theorem Set.Nonempty.exists_isLeast_of_add_le {ι G : Type*} [LinearOrder ι] [AddCommGroup G]
    [PartialOrder G] [IsOrderedAddMonoid G] [Archimedean G] {S : Set ι} (hS : S.Nonempty)
    {f : ι → G} (hf : BddBelow (f '' S)) {ε : G} (hε : 0 < ε)
    (h : ∀ s ∈ S, ∀ t ∈ S, s < t → f s + ε ≤ f t) : ∃ a, IsLeast S a := by
  obtain ⟨c, hc⟩ := hf
  -- Descend from a point of `S`: each step lowers `f` by at least `ε`.
  have key (n : ℕ) : ∀ t ∈ S, f t < c + n • ε → ∃ a, IsLeast S a := by
    induction n with
    | zero => exact fun t ht hlt ↦ absurd (hc (mem_image_of_mem f ht)) (by simpa using hlt.not_ge)
    | succ n ih =>
      intro t ht hlt
      by_cases hmin : ∀ s ∈ S, t ≤ s
      · exact ⟨t, ht, hmin⟩
      push Not at hmin
      obtain ⟨s, hs, hst⟩ := hmin
      refine ih s hs (lt_of_add_lt_add_right ((h s hs t ht hst).trans_lt ?_))
      rwa [add_assoc, ← succ_nsmul]
  obtain ⟨t, ht⟩ := hS
  obtain ⟨n, hn⟩ := exists_lt_nsmul hε (f t - c)
  exact key n t ht (sub_lt_iff_lt_add'.1 hn)
