/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.ArithmeticGeometric

/-!
# Specific limits for real sequences

This module extends `Mathlib.Analysis.SpecificLimits.Basic` with asymptotic divergence for real
sequences under eventual multiplicative step growth, with the comparison of two geometric
sequences of different ratios, with the sum over `ℤ` of a geometric sequence cut off below, with
the summability of `ρ^(n²) / (1 - ρ)^n` for `0 ≤ ρ < 1`, with the eventual bound
`θ k⁻ᵐ ≤ (k + 1)⁻ᵐ` for `θ < 1`, with the eventual positivity at `+∞` of a power series whose
coefficients are nonnegative from some index `m` onward and whose coefficient at `m` is
positive, with rescaling a convergent sequence `(n : ℝ)⁻¹ • u n` along Euclidean division
`n / m`, with the bound `c / (1 - q)` on the limsup of a sequence with eventual
`aᵢ₊₁ ≤ q aᵢ + c` and `0 ≤ q < 1`, provided some real `L` satisfies `L ≤ aᵢ` for arbitrarily
large `i`, with series dominated by a geometric sequence `b / x ^ e`, with the decay of the
inverse powers `((n + 1) ^ k)⁻¹` in an Archimedean ordered semifield, with the stability of a
limit under the correction `d / (n + 1)`, with the equality of the averaged limits `n⁻¹ b n`
and `n⁻¹ a n` of two real sequences with `a (n + 1) - b n` bounded, with the limit of `C / n`
from above for `0 < C`, with the bound `y ≤ M` for a number that is at most `max M (r ^ n)` for
all `n`, with the affine bound `u n ≤ c n + C` for a sequence with `u n / n → L < c`, with the
divergence of `A r` when `a ⌈A r⌉₊ / r` has a nonzero limit, with the invariance of a sublevel set
`u < r` under a contraction that holds only on it, and with the comparison, for large `s`, of a
finite sum of powers `(c + d_j s + 1) ^ n` of natural numbers with `N (s + 1) ^ n`. If `a → ∞` and
`c ^ 2 / a` converges, then `c / a → 0`.

## Main results

* `TauCeti.eventually_natCast_lt_two_mul`: a natural sequence asymptotic to its index is
  eventually less than twice the index.
* `TauCeti.exists_le_mul_add_of_tendsto_div`: if `u n / n → L` and `L < c`, then
  `u n ≤ c n + C` for some `C` and every `n`.

* `TauCeti.tendsto_atTop_of_eventually_geom_le`: if `1 < c`, `c * v m ≤ v (m + 1)` eventually,
  and `0 < v m` frequently, then `v n → +∞`.
* `TauCeti.eventually_div_pow_le_div_pow`: for `0 < d < r`, the geometric sequence `M / r ^ k`
  is eventually at most `δ / d ^ (k + 1)`, for every `δ > 0`.
* `TauCeti.zpow_le_add_zpow_of_le_of_le`: for `0 < x ≤ y ≤ z` and `n ∈ ℤ`,
  `y ^ n ≤ x ^ n + z ^ n`.
* `TauCeti.hasSum_ite_le_zpow`, `TauCeti.summable_ite_le_zpow`: for `0 < ρ < 1`, `n ↦ ρ ^ n` on
  `n ≥ N` (and `0` below) is summable over `ℤ`, with sum `ρ ^ N / (1 - ρ)`.
* `TauCeti.summable_pow_sq_div_one_sub_pow`: for `0 ≤ ρ < 1`, `ρ^(n²) / (1 - ρ)^n` is summable.
* `TauCeti.eventually_mul_inv_pow_le_inv_add_one_pow`: for `θ < 1` and every `m`,
  `θ k⁻ᵐ ≤ (k + 1)⁻ᵐ` for large natural `k`.
* `TauCeti.eventually_pos_of_hasSum_mul_pow`: a real power series whose coefficients are
  nonnegative from some index `m` on, with a positive `m`-th coefficient, is eventually positive.
* `TauCeti.tendsto_inv_smul_natDiv`: on a topological space `M` with a continuous
  `MulActionWithZero ℝ M` action (given `[Zero M]`, `[MulActionWithZero ℝ M]`,
  `[TopologicalSpace M]`, and `[ContinuousSMul ℝ M]`), if `(n : ℝ)⁻¹ • u n → c`, then
  `(n : ℝ)⁻¹ • u (n / m) → (m : ℝ)⁻¹ • c` for every `m : ℕ`.
* `Filter.Tendsto.div_zero_of_tendsto_sq_div`: if `a → ∞` and `c ^ 2 / a` converges, then
  `c / a → 0`.
* `TauCeti.limsup_le_div_one_sub_of_le_mul_add`: a sequence with eventual `aᵢ₊₁ ≤ q aᵢ + c`
  and `0 ≤ q < 1` has `limsup aᵢ ≤ c / (1 - q)` if some real `L` satisfies `L ≤ aᵢ` for
  arbitrarily large `i`.
* `TauCeti.summable_of_le_div_pow`: a nonnegative series with terms at most `b / x ^ e`, where
  `1 < x`, is summable.
* `TauCeti.tsum_nat_add_le_of_le_div_pow`: its tail from `n` is at most
  `(1 - x⁻¹)⁻¹ b / x ^ n`.
* `TauCeti.tendsto_inv_natCast_add_one_pow_atTop_nhds_zero`: for `k ≠ 0`, `((n + 1) ^ k)⁻¹ → 0`
  in an Archimedean linearly ordered semifield with the order topology.
* `Filter.Tendsto.add_div_natCast_add_one`: if `r n → t`, then `r n + d / (n + 1) → t`.
* `Filter.Tendsto.sub_div_of_abs_sub_le`: if `a → ∞` and `|u - (a z + b)|` is bounded, then
  `(u - b) / a → z`.
* `Filter.Tendsto.exists_int_forall_tendsto_add_mul_add_sub_div`: the lattices `c + δℤ` contain
  points `p` with `(p + x - b) / a → z` for every fixed `x`.
* `Filter.Tendsto.tendsto_atTop_of_natCeil_div`: if `a ⌈A r⌉₊ / r` has a nonzero limit as `r → ∞`,
  then `A r → ∞`.
* `TauCeti.le_of_forall_le_max_pow`: if `0 ≤ M`, `0 ≤ r < 1` and `y ≤ max M (r ^ n)` for all `n`,
  then `y ≤ M`.
* `TauCeti.tendsto_const_div_atTop_nhdsGT_zero_nat`: `C / n → 0+` for `0 < C`. This refines
  `tendsto_const_div_atTop_nhds_zero_nat`, which gives the limit in `𝓝 0`.
* `TauCeti.tendsto_mul_pow_nhdsGT_zero`: a geometric sequence `c * ρ ^ k` with `0 < c` and
  `0 < ρ < 1` tends to `0⁺`.
* `TauCeti.tendsto_nat_floor_mul_add_one_div_atTop`: `(⌊c * n⌋₊ + 1) / n → c` for `0 ≤ c`, with
  the `ℝ≥0∞`-valued form `TauCeti.tendsto_ennreal_nat_floor_mul_add_one_div_atTop`.
* `TauCeti.tendsto_natFloor_div_mul_nhdsGT_zero`: `⌊t / k⌋₊ k → t` as `k → 0⁺`, for `0 ≤ t`.
* `TauCeti.forall_lt_and_tendsto_zero_of_le_mul`: a nonnegative sequence with `u 0 < r` that
  contracts by a factor `q < 1` at every term below `r` stays below `r` and tends to `0`.
* `Finset.eventually_sum_pow_lt_mul_pow`: for natural numbers with `∑ j ∈ S, d j ^ n < N`, all large
  `s` satisfy `∑ j ∈ S, (c + d j * s + 1) ^ n < N * (s + 1) ^ n`.

The limsup bound follows `limsup_le_div_one_sub_of_le_mul_add` in B. Braams, `lean-NASC`,
<https://github.com/bjbraams/lean-NASC>, file `NASC/DirectMethods/QR.lean`.
-/

public section

open Filter

namespace TauCeti

/-- A sequence of natural numbers asymptotic to `l` is eventually less than `2 l`. -/
theorem eventually_natCast_lt_two_mul {k : ℕ → ℕ}
    (hk : Tendsto (fun l ↦ (k l : ℝ) / l) atTop (nhds 1)) :
    ∀ᶠ l : ℕ in atTop, (k l : ℝ) < 2 * l := by
  filter_upwards [(tendsto_order.1 hk).2 2 one_lt_two, eventually_gt_atTop 0] with l h hl
  exact (div_lt_iff₀ (Nat.cast_pos.2 hl)).1 h

/-- **Affine bound from a linear rate.** If `u n / n → L`, for instance by Fekete's lemma, then for
every `c > L` the sequence is at most `c n` up to an additive constant: `u n ≤ c n + C` for some `C`
and every `n`. -/
theorem exists_le_mul_add_of_tendsto_div {u : ℕ → ℝ} {L c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ u n / n) atTop (nhds L)) (hc : L < c) :
    ∃ C, ∀ n : ℕ, u n ≤ c * n + C := by
  have hle : ∀ᶠ n : ℕ in atTop, u n - c * n ≤ 0 := by
    filter_upwards [h.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with n hn hn0
    exact sub_nonpos.2 ((div_lt_iff₀ (Nat.cast_pos.2 hn0)).1 hn).le
  obtain ⟨C, hC⟩ := (isBoundedUnder_of_eventually_le hle).bddAbove_range
  exact ⟨C, fun n ↦ sub_le_iff_le_add'.1 (hC ⟨n, rfl⟩)⟩

/-- If `1 < c`, `c * v m ≤ v (m + 1)` eventually, and `0 < v m` frequently, then `v n → +∞` as
`n → ∞`. -/
theorem tendsto_atTop_of_eventually_geom_le {v : ℕ → ℝ} {c : ℝ} (hc : 1 < c)
    (hstep : ∀ᶠ m in atTop, c * v m ≤ v (m + 1)) (hne : ∃ᶠ m in atTop, 0 < v m) :
    Tendsto v atTop atTop := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hstep
  obtain ⟨M, hpos, _⟩ := (hne.and_eventually (eventually_ge_atTop M₀)).exists
  exact (tendsto_add_atTop_iff_nat M).1 <|
    tendsto_atTop_of_geom_le (v := fun n ↦ v (n + M)) (by simpa using hpos) hc
      fun n ↦ by simpa only [Nat.add_right_comm] using hM₀ (n + M) (by omega)

/-- A geometric sequence is eventually dominated by any positive multiple of a geometric sequence
of larger ratio: for `0 < d < r` and `0 < δ`, eventually `M / r ^ k ≤ δ / d ^ (k + 1)`. -/
theorem eventually_div_pow_le_div_pow (M : ℝ) {δ d r : ℝ} (hδ : 0 < δ) (hd : 0 < d)
    (hdr : d < r) : ∀ᶠ k : ℕ in atTop, M / r ^ k ≤ δ / d ^ (k + 1) := by
  have hr : 0 < r := hd.trans hdr
  have hlim : Tendsto (fun k : ℕ ↦ M * d * (d / r) ^ k) atTop (nhds (M * d * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hd.le hr.le)
      ((div_lt_one hr).2 hdr)).const_mul _
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_le_const hδ] with k hk
  have hrk : 0 < r ^ k := pow_pos hr k
  rw [div_le_div_iff₀ hrk (pow_pos hd _)]
  calc M * d ^ (k + 1) = M * d * (d / r) ^ k * r ^ k := by
        rw [div_pow, pow_succ]
        field_simp
    _ ≤ δ * r ^ k := mul_le_mul_of_nonneg_right hk hrk.le

/-- For `0 < x ≤ y ≤ z`, every integer power of `y` is at most `x ^ n + z ^ n`: the second term
dominates for `n ≥ 0` and the first for `n < 0`. -/
theorem zpow_le_add_zpow_of_le_of_le {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {x y z : α} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (n : ℤ) :
    y ^ n ≤ x ^ n + z ^ n := by
  rcases le_or_gt 0 n with hn | hn
  · exact le_add_of_nonneg_of_le (zpow_nonneg hx.le n)
      (zpow_le_zpow_left₀ hn (hx.trans_le hxy).le hyz)
  · have h := inv_anti₀ (zpow_pos hx (-n)) (zpow_le_zpow_left₀ (neg_nonneg.2 hn.le) hx.le hxy)
    rw [zpow_neg, zpow_neg, inv_inv, inv_inv] at h
    exact le_add_of_le_of_nonneg h (zpow_nonneg (hx.le.trans (hxy.trans hyz)) n)

/-- For `0 < ρ < 1`, the geometric sum of `ρ ^ n` over the integers `n ≥ N` is
`ρ ^ N / (1 - ρ)`. -/
theorem hasSum_ite_le_zpow (N : ℤ) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1) :
    HasSum (fun n : ℤ ↦ if N ≤ n then ρ ^ n else 0) (ρ ^ N / (1 - ρ)) := by
  have hinj : Function.Injective fun m : ℕ ↦ N + (m : ℤ) := fun m₁ m₂ h ↦ by simpa using h
  rw [← hinj.hasSum_iff, div_eq_mul_inv]
  · refine ((hasSum_geometric_of_lt_one hρ₀.le hρ).mul_left (ρ ^ N)).congr_fun fun m ↦ ?_
    rw [Function.comp_apply, ite_eq_left (le_add_of_nonneg_right m.cast_nonneg),
      zpow_add₀ hρ₀.ne', zpow_natCast]
  · exact fun n hn ↦ ite_eq_right fun hNn ↦ hn ⟨(n - N).toNat, by simp only; omega⟩

/-- The two-sided geometric sequence `n ↦ ρ ^ n` on `ℤ`, cut off below `N`, is summable for
`0 < ρ < 1`. -/
theorem summable_ite_le_zpow (N : ℤ) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1) :
    Summable fun n : ℤ ↦ if N ≤ n then ρ ^ n else 0 :=
  (hasSum_ite_le_zpow N hρ₀ hρ).summable

/-- The sequence `ρ^(n²) / (1 - ρ)^n` is summable for `0 ≤ ρ < 1`: its `n`-th term is
`(ρ^n / (1 - ρ))^n`, eventually at most `2⁻ⁿ`. -/
theorem summable_pow_sq_div_one_sub_pow {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) :
    Summable fun n : ℕ ↦ ρ ^ (n ^ 2) / (1 - ρ) ^ n := by
  have h₁ : 0 < 1 - ρ := by linarith
  have hlim : Tendsto (fun n : ℕ ↦ ρ ^ n / (1 - ρ)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ).div_const (1 - ρ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (1 / 2) (by norm_num))
  refine (summable_nat_add_iff N).mp <| ((summable_nat_add_iff N).mpr
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).of_nonneg_of_le
    (fun n ↦ div_nonneg (pow_nonneg hρ₀ _) (pow_nonneg h₁.le _)) fun n ↦ ?_
  rw [sq, pow_mul, ← div_pow]
  exact pow_le_pow_left₀ (div_nonneg (pow_nonneg hρ₀ _) h₁.le) (hN _ (Nat.le_add_left N n)).le _

/-- For `θ < 1` and every exponent `m`, `θ k⁻ᵐ ≤ (k + 1)⁻ᵐ` for large natural `k`, since
`(k / (k + 1))ᵐ → 1`. -/
theorem eventually_mul_inv_pow_le_inv_add_one_pow {θ : ℝ} (hθ : θ < 1) (m : ℕ) :
    ∀ᶠ k : ℕ in atTop, θ * ((k : ℝ) ^ m)⁻¹ ≤ (((k + 1 : ℕ) : ℝ) ^ m)⁻¹ := by
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).pow m
  rw [one_pow] at h
  filter_upwards [h.eventually (lt_mem_nhds hθ), eventually_ne_atTop 0] with k hk hk0
  have hk' : (k : ℝ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hk0)
  calc θ * ((k : ℝ) ^ m)⁻¹ ≤ ((k : ℝ) / (k + 1)) ^ m * ((k : ℝ) ^ m)⁻¹ := by
        gcongr
    _ = (((k + 1 : ℕ) : ℝ) ^ m)⁻¹ := by
        rw [div_pow]
        push_cast
        field_simp [hk']

/-- A real power series whose coefficients are nonnegative from the index `m` on, with
`c m > 0`, is eventually positive at `+∞`: if `∑ c k yᵏ = S y` for all large `y`, then `S y > 0`
for all large `y`. The finitely many earlier coefficients may have any sign. -/
theorem eventually_pos_of_hasSum_mul_pow {c : ℕ → ℝ} {S : ℝ → ℝ} {m : ℕ}
    (hc : ∀ k, m ≤ k → 0 ≤ c k) (hm : 0 < c m)
    (hS : ∀ᶠ y in atTop, HasSum (fun k => c k * y ^ k) (S y)) :
    ∀ᶠ y in atTop, 0 < S y := by
  set C := ∑ k ∈ Finset.range m, |c k|
  filter_upwards [hS, eventually_gt_atTop (max 1 (C / c m))] with y hy hyC
  have hy1 : 1 < y := (le_max_left _ _).trans_lt hyC
  have hy0 : 0 < y := one_pos.trans hy1
  have hCy : C < c m * y := by
    rw [← div_lt_iff₀' hm]
    exact (le_max_right _ _).trans_lt hyC
  -- the tail from the index `m` on is at least its first term
  have htail : c m * y ^ m ≤ S y - ∑ k ∈ Finset.range m, c k * y ^ k := by
    have := le_hasSum ((hasSum_nat_add_iff' m).mpr hy) 0 fun j _ =>
      mul_nonneg (hc _ (by omega)) (by positivity)
    simpa using this
  -- the head is at most `C yᵐ / y`, since `yᵏ⁺¹ ≤ yᵐ` for `k < m`
  have hhead : |∑ k ∈ Finset.range m, c k * y ^ k| * y ≤ C * y ^ m := by
    calc |∑ k ∈ Finset.range m, c k * y ^ k| * y
        ≤ (∑ k ∈ Finset.range m, |c k| * y ^ k) * y := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
          rw [abs_mul, abs_of_pos (pow_pos hy0 k)]
      _ ≤ C * y ^ m := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun k hk => ?_
          rw [mul_assoc, ← pow_succ]
          gcongr
          exacts [hy1.le, Finset.mem_range.1 hk]
  have hlt : |∑ k ∈ Finset.range m, c k * y ^ k| < c m * y ^ m := by
    refine lt_of_mul_lt_mul_right (hhead.trans_lt ?_) hy0.le
    nlinarith [pow_pos hy0 m]
  linarith [neg_abs_le (∑ k ∈ Finset.range m, c k * y ^ k)]

/-- On a topological space `M` with a continuous `MulActionWithZero ℝ M` action (given `[Zero M]`,
`[MulActionWithZero ℝ M]`, `[TopologicalSpace M]`, and `[ContinuousSMul ℝ M]`), if
`(n : ℝ)⁻¹ • u n` converges to `c`, then the rescaled sequence `(n : ℝ)⁻¹ • u (n / m)` converges
to `(m : ℝ)⁻¹ • c` for every natural number `m` (using `n / 0 = 0` in `ℕ` and `(0 : ℝ)⁻¹ = 0` in
`ℝ` when `m = 0`). -/
theorem tendsto_inv_smul_natDiv {M : Type*} [Zero M] [MulActionWithZero ℝ M]
    [TopologicalSpace M] [ContinuousSMul ℝ M] {u : ℕ → M} {c : M} (m : ℕ)
    (hu : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • u n) atTop (nhds c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • u (n / m)) atTop (nhds ((m : ℝ)⁻¹ • c)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simpa only [Nat.div_zero, Nat.cast_zero, inv_zero, zero_smul] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).zero_smul_const (u 0)
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  have hdiv : Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) / n) atTop (nhds (m : ℝ)⁻¹) := by
    simpa only [Function.comp_def, inv_mul_eq_div, Nat.floor_div_eq_div] using
      (tendsto_nat_floor_mul_div_atTop (a := (m : ℝ)⁻¹) (by positivity)).comp
        tendsto_natCast_atTop_atTop
  have hmain : Tendsto (fun n : ℕ ↦ (((n / m : ℕ) : ℝ) / n) • (((n / m : ℕ) : ℝ)⁻¹ • u (n / m)))
      atTop (nhds ((m : ℝ)⁻¹ • c)) :=
    hdiv.smul (hu.comp (Nat.tendsto_div_const_atTop hm0))
  refine hmain.congr' ((eventually_ge_atTop m).mono fun n hn ↦ ?_)
  have hq0 : ((n / m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos hn hm).ne'
  rw [smul_smul]
  congr 1
  field_simp

/-- A real sequence eventually satisfying `a (i + 1) ≤ q a i + c` with `0 ≤ q < 1` has
`limsup a ≤ c / (1 - q)` if some real `L` satisfies `L ≤ a i` for arbitrarily large `i`. -/
theorem limsup_le_div_one_sub_of_le_mul_add {a : ℕ → ℝ}
    (ha : atTop.IsCoboundedUnder (· ≤ ·) a) {q c : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ᶠ i in atTop, a (i + 1) ≤ q * a i + c) :
    limsup a atTop ≤ c / (1 - q) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hbound (i : ℕ) : a (N + i) ≤ arithGeom q c (a N) i := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc a (N + (i + 1)) ≤ q * a (N + i) + c := by
            simpa only [Nat.add_assoc] using hN (N + i) (Nat.le_add_right _ _)
        _ ≤ q * arithGeom q c (a N) i + c := by gcongr
        _ = arithGeom q c (a N) (i + 1) := (arithGeom_succ i).symm
  have hlim := (tendsto_arithGeom_nhds_of_lt_one (b := c) (u₀ := a N) hq hq').comp
    (tendsto_sub_atTop_nat N)
  have hcmp : ∀ᶠ i in atTop, a i ≤ arithGeom q c (a N) (i - N) := by
    filter_upwards [eventually_ge_atTop N] with i hNi
    simpa only [Nat.add_sub_of_le hNi] using hbound (i - N)
  exact (limsup_le_limsup hcmp ha hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

/-- A nonnegative series whose terms are at most `b / x ^ e`, where `x > 1`, is summable. -/
theorem summable_of_le_div_pow {x b : ℝ} (hx : 1 < x) {t : ℕ → ℝ} (ht : ∀ e, 0 ≤ t e)
    (htb : ∀ e, t e ≤ b / x ^ e) : Summable t :=
  ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hx)).mul_left
    b).of_nonneg_of_le ht fun e ↦ by simpa [div_eq_mul_inv] using htb e

/-- If the terms of a nonnegative series are at most `b / x ^ e`, where `x > 1`, then its tail
from `n` adds up to at most `(1 - x⁻¹)⁻¹ b / x ^ n`. -/
theorem tsum_nat_add_le_of_le_div_pow {x b : ℝ} (hx : 1 < x) {t : ℕ → ℝ}
    (ht : ∀ e, 0 ≤ t e) (htb : ∀ e, t e ≤ b / x ^ e) (n : ℕ) :
    ∑' e, t (e + n) ≤ (1 - x⁻¹)⁻¹ * b / x ^ n := by
  have hx' : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have h_geom (e : ℕ) : t (e + n) ≤ b / x ^ n * x⁻¹ ^ e :=
    (htb _).trans_eq <| by rw [pow_add, inv_pow, mul_comm, ← div_div, div_eq_mul_inv _ (x ^ e)]
  calc ∑' e, t (e + n) ≤ ∑' e, b / x ^ n * x⁻¹ ^ e :=
        ((summable_nat_add_iff n).2 (summable_of_le_div_pow hx ht htb)).tsum_le_tsum
          h_geom ((summable_geometric_of_lt_one (by positivity) hx').mul_left _)
    _ = (1 - x⁻¹)⁻¹ * b / x ^ n := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hx']; ring

/-- For `k ≠ 0`, the inverse powers `((n + 1) ^ k)⁻¹` of the shifted natural numbers tend to `0`
in an Archimedean linearly ordered semifield with the order topology, such as `ℝ` or `ℝ≥0`. -/
theorem tendsto_inv_natCast_add_one_pow_atTop_nhds_zero {𝕜 : Type*} [Semifield 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Archimedean 𝕜] [TopologicalSpace 𝕜]
    [OrderTopology 𝕜] {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ ↦ (((n : 𝕜) + 1) ^ k)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk).comp
    (tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop))

/-- If `a → ∞` and `c ^ 2 / a` converges, then `c / a → 0`. -/
theorem _root_.Filter.Tendsto.div_zero_of_tendsto_sq_div {α : Type*} {l : Filter α} {a c : α → ℝ}
    {s : ℝ} (ha : Tendsto a l atTop) (hc : Tendsto (fun x ↦ c x ^ 2 / a x) l (nhds s)) :
    Tendsto (fun x ↦ c x / a x) l (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero, ← Real.sqrt_zero]
  refine (hc.div_atTop ha).sqrt.congr fun x ↦ ?_
  rw [Function.comp_apply, ← Real.sqrt_sq_eq_abs, div_pow, div_div, sq (a x)]

/-- A sequence keeps its limit after the correction `d / (n + 1)` is added. -/
theorem _root_.Filter.Tendsto.add_div_natCast_add_one {𝕜 : Type*} [DivisionSemiring 𝕜]
    [CharZero 𝕜] [TopologicalSpace 𝕜] [ContinuousSMul ℚ≥0 𝕜] [ContinuousMul 𝕜] [ContinuousAdd 𝕜]
    {r : ℕ → 𝕜} {t : 𝕜} (hr : Tendsto r atTop (nhds t)) (d : 𝕜) :
    Tendsto (fun n : ℕ ↦ r n + d / ((n + 1 : ℕ) : 𝕜)) atTop (nhds t) := by
  simpa only [add_zero, Function.comp_def] using
    hr.add ((tendsto_const_div_atTop_nhds_zero_nat d).comp (tendsto_add_atTop_nat 1))

/-- Two real sequences `b n` and `a (n + 1)` whose difference is bounded have the same averaged
limits: `b n / n → l` exactly when `a n / n → l`. -/
theorem tendsto_inv_mul_iff_of_abs_sub_succ_le {a b : ℕ → ℝ} {C : ℝ}
    (h : ∀ n, |a (n + 1) - b n| ≤ C) {l : ℝ} :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * b n) atTop (nhds l) ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * a n) atTop (nhds l) := by
  -- `(1 / n) b n` and `(1 / n) a (n + 1)` have distance at most `C / n`.
  have hdist : Tendsto (fun n : ℕ ↦ dist ((n : ℝ)⁻¹ * b n) ((n : ℝ)⁻¹ * a (n + 1))) atTop
      (nhds 0) := by
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat C)
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_inv, Nat.abs_cast, abs_sub_comm, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (h n) (by positivity)
  -- Then `1 / n` may be replaced by `1 / (n + 1)`, their ratio tending to `1`, and the
  -- sequence `a` shifted by one step.
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / n) atTop (nhds 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
  have hmul := Filter.tendsto_mul_iff_of_ne_zero (x := l) (f := fun n : ℕ ↦
    ((n + 1 : ℕ) : ℝ)⁻¹ * a (n + 1)) hratio one_ne_zero
  rw [mul_one] at hmul
  rw [tendsto_iff_of_dist hdist, ← tendsto_add_atTop_iff_nat 1
    (f := fun n : ℕ ↦ (n : ℝ)⁻¹ * a n), ← hmul]
  refine iff_of_eq (congrArg (Tendsto · atTop (nhds l)) (funext fun n ↦ ?_))
  rw [Nat.cast_succ, mul_right_comm, div_eq_mul_inv,
    inv_mul_cancel_left₀ (Nat.cast_add_one_ne_zero n)]

open Topology in
/-- For `0 < C`, `C / n` tends to `0` from above as the natural number `n` tends to infinity.

The topology of `𝕜` must make the scalar action of `ℚ≥0` continuous. -/
theorem tendsto_const_div_atTop_nhdsGT_zero_nat {𝕜 : Type*} [DivisionSemiring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [ContinuousSMul ℚ≥0 𝕜]
    {C : 𝕜} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ C / n) atTop (𝓝[>] 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ C / n) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℚ≥0)).smul_const C
    rw [zero_smul] at h
    refine h.congr fun n ↦ ?_
    rw [NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, div_eq_mul_inv]
    exact (Nat.cast_commute n C).inv_left₀.eq
  exact tendsto_nhdsWithin_iff.2 ⟨h0,
    (eventually_gt_atTop 0).mono fun _ hn ↦ div_pos hC (Nat.cast_pos.2 hn)⟩

open Topology in
/-- For `0 ≤ c`, the quotient `(⌊c * n⌋₊ + 1) / n` tends to `c` as the natural number `n` tends
to infinity. -/
theorem tendsto_nat_floor_mul_add_one_div_atTop {R : Type*} [TopologicalSpace R] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [OrderTopology R] [FloorRing R] {c : R}
    (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ ((⌊c * n⌋₊ + 1 : ℕ) : R) / n) atTop (𝓝 c) := by
  have h := ((tendsto_nat_floor_mul_div_atTop hc).comp (tendsto_natCast_atTop_atTop (R := R))).add
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := R)))
  rw [add_zero] at h
  refine h.congr fun n ↦ ?_
  simp [add_div]

open Topology in
/-- The `ℝ≥0∞`-valued form of `TauCeti.tendsto_nat_floor_mul_add_one_div_atTop`. -/
theorem tendsto_ennreal_nat_floor_mul_add_one_div_atTop {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ ((⌊c * n⌋₊ + 1 : ℕ) : ENNReal) / n) atTop (𝓝 (ENNReal.ofReal c)) := by
  refine (ENNReal.tendsto_ofReal (tendsto_nat_floor_mul_add_one_div_atTop hc)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

open Topology in
/-- For `0 ≤ t`, the lower node `⌊t / k⌋₊ k` of the grid of step `k` tends to `t` as `k → 0⁺`:
it is `⌊t k⁻¹⌋₊ / k⁻¹` with `k⁻¹ → ∞`. -/
theorem tendsto_natFloor_div_mul_nhdsGT_zero {R : Type*} [TopologicalSpace R] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [OrderTopology R] [FloorRing R] {t : R}
    (ht : 0 ≤ t) : Tendsto (fun k ↦ (⌊t / k⌋₊ : R) * k) (𝓝[>] 0) (𝓝 t) :=
  ((tendsto_nat_floor_mul_div_atTop ht).comp tendsto_inv_nhdsGT_zero).congr fun k ↦ by
    simp only [Function.comp_apply, div_eq_mul_inv, inv_inv]

open Topology in
/-- **Invariance and decay under a conditional contraction.** Let `u` be a nonnegative real
sequence with `u 0 < r`, and let `u (k + 1) ≤ q u k` whenever `u k < r`, where `q < 1`. Then
`u k < r` for every `k`, and `u k → 0`. -/
theorem forall_lt_and_tendsto_zero_of_le_mul {u : ℕ → ℝ} {q r : ℝ} (hq : q < 1)
    (hu : ∀ k, 0 ≤ u k) (h0 : u 0 < r) (hstep : ∀ k, u k < r → u (k + 1) ≤ q * u k) :
    (∀ k, u k < r) ∧ Tendsto u atTop (𝓝 0) := by
  have hstep' (k : ℕ) (hk : u k < r) : u (k + 1) ≤ max q 0 * u k :=
    (hstep k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hu k))
  have hlt (k : ℕ) : u k < r := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      exact (hstep' k ih).trans_lt
        ((mul_le_of_le_one_left (hu k) (max_le hq.le zero_le_one)).trans_lt ih)
  refine ⟨hlt, squeeze_zero hu (fun k ↦ le_geom (le_max_right q 0) k fun j _ ↦ hstep' j (hlt j))
    ?_⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right q 0)
    (max_lt hq one_pos)).mul_const (u 0)

/-- If `a i → ∞` and `u i` is within a fixed distance of `a i * z + b i`, then
`(u i - b i) / a i → z`. -/
theorem _root_.Filter.Tendsto.sub_div_of_abs_sub_le {ι : Type*} {l : Filter ι} {a b u : ι → ℝ}
    {z C : ℝ} (ha : Tendsto a l atTop) (h : ∀ᶠ i in l, |u i - (a i * z + b i)| ≤ C) :
    Tendsto (fun i ↦ (u i - b i) / a i) l (nhds z) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_
    (ha.const_div_atTop C))
  filter_upwards [h, ha.eventually_gt_atTop 0] with i hi hai
  have heq : (u i - b i) / a i - z = (u i - (a i * z + b i)) / a i := by
    field_simp
    ring
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hai]
  gcongr

/-- If `a i → ∞` and `δ ≠ 0`, then there are points `p i` of the lattices `c i + δℤ` such that
`(p i + x - b i) / a i → z` for every fixed `x`. -/
theorem _root_.Filter.Tendsto.exists_int_forall_tendsto_add_mul_add_sub_div {ι : Type*}
    {l : Filter ι} {a : ι → ℝ} (ha : Tendsto a l atTop) (b c : ι → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (z : ℝ) :
    ∃ m : ι → ℤ, ∀ x, Tendsto (fun i ↦ (c i + δ * m i + x - b i) / a i) l (nhds z) := by
  have hex (i : ι) : ∃ m : ℤ, c i + δ * m ∈ Set.Ico (a i * z + b i) (a i * z + b i + |δ|) := by
    obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico (abs_pos.2 hδ) (c i) (a i * z + b i)).exists
    rw [zsmul_eq_mul, mul_comm (m : ℝ)] at hm
    rcases abs_choice δ with h | h
    · exact ⟨m, by simpa only [h] using hm⟩
    · exact ⟨-m, by simpa [h] using hm⟩
  choose m hm using hex
  refine ⟨m, fun x ↦ ha.sub_div_of_abs_sub_le (C := |δ| + |x|) (.of_forall fun i ↦ ?_)⟩
  obtain ⟨h₁, h₂⟩ := hm i
  exact abs_le.2 ⟨by linarith [neg_abs_le x, abs_nonneg δ], by linarith [le_abs_self x]⟩

/-- If `a ⌈A r⌉₊ / r` has a nonzero limit, then `A r → ∞`. -/
theorem _root_.Filter.Tendsto.tendsto_atTop_of_natCeil_div {a A : ℕ → ℝ} {c : ℝ}
    (hA : Tendsto (fun r : ℕ ↦ a ⌈A r⌉₊ / r) atTop (nhds c)) (hc : c ≠ 0) :
    Tendsto A atTop atTop := by
  have h1 : Tendsto (fun r : ℕ ↦ |a ⌈A r⌉₊|) atTop atTop :=
    tendsto_natCast_atTop_atTop.num (abs_pos.2 hc) (by simpa [abs_div] using hA.abs)
  have h2 : Tendsto (fun r ↦ ⌈A r⌉₊) atTop atTop :=
    (h1.mono_right atTop_le_cofinite).of_tendsto_comp (g := fun k ↦ |a k|)
      ((comap_cofinite_le _).trans_eq Nat.cofinite_eq_atTop)
  exact tendsto_atTop.2 fun b ↦ (h2.eventually_gt_atTop ⌈b⌉₊).mono fun r hr ↦
    (Nat.ceil_mono.reflect_lt hr).le

/-- Let `S` be a finite set and let `d j`, `c`, `n` and `N` be natural numbers. If
`∑ j ∈ S, d j ^ n < N`, then `∑ j ∈ S, (c + d j * s + 1) ^ n < N * (s + 1) ^ n` for all
sufficiently large natural numbers `s`. -/
theorem _root_.Finset.eventually_sum_pow_lt_mul_pow {κ : Type*} (S : Finset κ) (d : κ → ℕ) (c : ℕ)
    {n N : ℕ} (h : ∑ j ∈ S, d j ^ n < N) :
    ∀ᶠ s : ℕ in atTop, ∑ j ∈ S, (c + d j * s + 1) ^ n < N * (s + 1) ^ n := by
  have hlim := tendsto_finsetSum S fun j _ ↦
    (tendsto_add_mul_div_add_mul_atTop_nhds ((c : ℝ) + 1) 1 (d j : ℝ) one_ne_zero).pow n
  filter_upwards [hlim.eventually_lt_const (u := (N : ℝ)) (by simpa using mod_cast h)] with s hs
  have hs0 : (0 : ℝ) < s + 1 := by positivity
  simp only [div_pow, ← Finset.sum_div, one_mul, add_right_comm (c : ℝ) 1, add_comm 1 (s : ℝ),
    div_lt_iff₀ (pow_pos hs0 n)] at hs
  exact mod_cast hs

/-- A real number that is at most `max M (r ^ n)` for all `n`, where `0 ≤ M` and `0 ≤ r < 1`,
is at most `M`. -/
theorem le_of_forall_le_max_pow {y M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n : ℕ, y ≤ max M (r ^ n)) : y ≤ M := by
  have := ge_of_tendsto' (tendsto_const_nhds.max (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1)) h
  rwa [max_eq_left hM] at this

open Topology in
/-- A geometric sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1` tends to `0⁺`. -/
theorem tendsto_mul_pow_nhdsGT_zero {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [ExistsAddOfLE 𝕜] [Archimedean 𝕜] [TopologicalSpace 𝕜]
    [OrderTopology 𝕜] {c ρ : 𝕜} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    Tendsto (fun k : ℕ => c * ρ ^ k) atTop (𝓝[>] 0) := by
  rw [(nhdsGT_basis_of_exists_gt ⟨c, hc⟩).tendsto_right_iff]
  intro b hb
  filter_upwards [(tendsto_pow_atTop_nhdsWithin_zero_of_lt_one hρ₀ hρ₁).eventually
    (Ioo_mem_nhdsGT (div_pos hb hc))] with k ⟨_, hk⟩
  exact ⟨mul_pos hc (pow_pos hρ₀ k), (lt_div_iff₀' hc).1 hk⟩

end TauCeti
