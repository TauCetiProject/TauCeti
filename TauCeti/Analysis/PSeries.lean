/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.PSeries
public import TauCeti.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# `p`-series and weighted summability from sublevel counts

`∑' m : ℕ, m ^ (-t) ≤ 2` for every real `t ≥ 2`. Mathlib supplies the exact value at the endpoint,
`ζ (2) = π ^ 2 / 6`, and summability throughout `t > 1`, but no inequality valid across a range of
exponents; that is what this file adds.

The bound is deliberately lossy. The supremum over `t ≥ 2` is `ζ (2) = 1.6449…`, so `2` gives away
about 18%. A round constant is the useful thing to expose: consumers carry it through chains of
inequalities and none of them wants `π` in the goal.

Nothing here is specific to any application, and the file contains no number theory. The `m = 0`
term is `0`, by the junk value of `0 ^ (-t)`.

The file also records the value `π ^ 2 / 3` of `∑_{n ∈ ℤ} n⁻²`, and the tail bound
`∑_{k ∈ s} k⁻² ≤ 2 / (m + 1)` for a finite set `s` of natural numbers above `m`. The summability
over `ℤ` of the shifted weights `(1 + |n|) ^ r` for `r < -1` is in
`TauCeti.Analysis.PSeries.Shifted`, which needs none of the zeta values used here.

A weighted family of radii with finite sublevel sets also has summable reciprocal powers
when its weighted counts grow at a smaller exponent. The proof partitions the radii into
dyadic annuli and compares their contributions with a geometric series.

## Main results

* `TauCeti.tsum_nat_rpow_neg_le_two` — `∑' m : ℕ, m ^ (-t) ≤ 2` for `2 ≤ t`.
* `TauCeti.hasSum_int_inv_sq` — `∑_{n ∈ ℤ} n⁻² = π ^ 2 / 3`.
* `TauCeti.hasSum_one_div_add_one_sq`: `∑_{n ≥ 0} 1 / (n + 1) ^ 2 = π ^ 2 / 6`.
* `TauCeti.sum_inv_sq_le_two_div_of_forall_lt` — `∑_{k ∈ s} k⁻² ≤ 2 / (m + 1)` for a finite set
  `s` of natural numbers `k > m`.
* `Nat.tsum_ite_lt_inv_sq_le_two_div` — `∑_{k > m} k⁻² ≤ 2 / (m + 1)` in `ℝ≥0∞`.
* `TauCeti.summable_mul_rpow_of_count_growth` — weighted reciprocal powers are summable
  when sublevel counts grow at a smaller exponent.
* `TauCeti.summable_natCast_rpow_neg_of_ncard_fiber_le` — `∑ N(i) ^ (-σ)` converges for
  `σ > n + 1` when each nonzero value `q` of `N : ι → ℕ` is taken at most `C * q ^ n` times.
* `TauCeti.summable_norm_inv_natCast_add_one_zpow` — `∑ k : ℕ, ‖((k + 1) ^ n)⁻¹‖` converges in
  an `RCLike` field for an integer exponent `n > 1`.
* `TauCeti.not_summable_norm_zpow_neg_add_mul` — along a nonvanishing arithmetic progression
  `w + v n` in `ℂ`, the norms of the inverse `k`-th powers are not summable for `k < 2`.
* `TauCeti.not_summable_one_div_add_add_two_sq` — the double series `∑_{a, b ≥ 0} (a + b + 2)⁻²`
  over `ℕ × ℕ` diverges; it is the comparison series for lattice sums of weight two.
* `TauCeti.tsum_Ioi_le_of_le_rpow` — a nonnegative sequence bounded by `E (m + n₀) ^ (e - s)`
  with `e ≤ 0` and `1 < s` has tails `∑_{m > n}` bounded by a multiple of `(n + 1 + n₀) ^ e`.
-/

public section

namespace TauCeti

/-- Shifting the natural index by one preserves the sum of its real powers. -/
theorem tsum_nat_add_one_rpow (r : ℝ) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ r) = ∑' n : ℕ, (n : ℝ) ^ r := by
  obtain rfl | hr := eq_or_ne r 0
  · simp only [Real.rpow_zero]
  apply Nat.succ_injective.tsum_eq (f := fun n : ℕ ↦ (n : ℝ) ^ r)
  rintro (_ | n) hn
  · exact (hn (by simp [Real.zero_rpow hr])).elim
  · exact ⟨n, rfl⟩

/-- **The `p`-series over `ℕ` is at most `2` beyond exponent two.** For `2 ≤ t`,
`∑' m : ℕ, m ^ (-t) ≤ 2`, the case `t = 2` being `ζ(2) = π ^ 2 / 6 < 2`.  The `m = 0` term is
`0`, by the junk value of `0 ^ (-t)`. -/
theorem tsum_nat_rpow_neg_le_two {t : ℝ} (ht : 2 ≤ t) : ∑' m : ℕ, (m : ℝ) ^ (-t) ≤ 2 := by
  have hsum : ∀ u : ℝ, 1 < u → Summable fun m : ℕ ↦ (m : ℝ) ^ (-u) := fun u hu ↦
    Real.summable_nat_rpow.mpr (by linarith)
  have hfun : (fun m : ℕ ↦ (m : ℝ) ^ (-(2 : ℝ))) = fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2 := by
    funext m
    rw [Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_two, one_div]
  have hzeta : ∑' m : ℕ, (m : ℝ) ^ (-(2 : ℝ)) = Real.pi ^ 2 / 6 := by
    rw [hfun]
    exact hasSum_zeta_two.tsum_eq
  refine le_trans (Summable.tsum_le_tsum (fun m ↦ ?_) (hsum t (by linarith))
    (hsum 2 one_lt_two)) ?_
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by linarith)
  · rw [hzeta]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- **`2 ζ(2)` as a sum over `ℤ`**: `∑_{n ∈ ℤ} n⁻² = π ^ 2 / 3`, the `n = 0` term being `0`
by the junk value of `0⁻¹`. -/
theorem hasSum_int_inv_sq : HasSum (fun n : ℤ ↦ ((n : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 3) := by
  have h : HasSum (fun n : ℕ ↦ (((n : ℤ) : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
    simpa [one_div] using hasSum_zeta_two
  have h' : HasSum (fun n : ℕ ↦ (((-n : ℤ) : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
    simpa only [Int.cast_neg, neg_sq] using h
  convert HasSum.of_nat_of_neg (f := fun n : ℤ ↦ ((n : ℝ) ^ 2)⁻¹) h h' using 1
  simp only [Int.cast_zero, zero_pow two_ne_zero, inv_zero, sub_zero]
  ring

/-- **Reciprocal squares from one.** `∑_{n ≥ 0} 1 / (n + 1) ^ 2 = π ^ 2 / 6`. This is
Mathlib's `hasSum_zeta_two` with the index shifted by one. -/
theorem hasSum_one_div_add_one_sq :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two

/-- A finite set `s` of natural numbers `k > m` satisfies `∑_{k ∈ s} 1 / k ^ 2 ≤ 2 / (m + 1)`:
Mathlib's `sum_Ioo_inv_sq_le`, for an arbitrary finite set above `m` in place of an interval. -/
theorem sum_inv_sq_le_two_div_of_forall_lt {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {m : ℕ} {s : Finset ℕ} (hs : ∀ k ∈ s, m < k) :
    ∑ k ∈ s, ((k : α) ^ 2)⁻¹ ≤ 2 / (m + 1) :=
  (Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk ↦ Finset.mem_Ioo.2 ⟨hs k hk, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩)
    fun _ _ _ ↦ by positivity).trans (sum_Ioo_inv_sq_le m (s.sup id + 1))

open scoped ENNReal in
/-- **The tail of `∑ k⁻²` in `ℝ≥0∞`.** `∑_{k > m} 1 / k ^ 2 ≤ 2 / (m + 1)`, with the real
bound `2 / (m + 1)` embedded by `ENNReal.ofReal`. -/
theorem _root_.Nat.tsum_ite_lt_inv_sq_le_two_div (m : ℕ) :
    ∑' k : ℕ, (if m < k then ((k : ℝ≥0∞) ^ 2)⁻¹ else 0) ≤ ENNReal.ofReal (2 / (m + 1)) := by
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hterm : ∀ k ∈ (Finset.range n).filter (m < ·),
      ((k : ℝ≥0∞) ^ 2)⁻¹ = ENNReal.ofReal (((k : ℝ) ^ 2)⁻¹) := fun k hk ↦ by
    have hk : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_filter.1 hk).2.trans_le' (Nat.zero_le m)
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hk.le,
      ENNReal.ofReal_natCast]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  exact ENNReal.ofReal_le_ofReal
    (sum_inv_sq_le_two_div_of_forall_lt fun k hk ↦ (Finset.mem_filter.1 hk).2)

open Filter Topology

/-- Weighted reciprocal powers are summable when the weighted sublevel counts grow at a
strictly smaller power. The radii are at least one and every sublevel set is finite. -/
theorem summable_mul_rpow_of_count_growth {ι : Type*} (r w : ι → ℝ)
    (hr : ∀ i, 1 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (hfinite : ∀ R : ℝ, {i | r i ≤ R}.Finite)
    {C B p : ℝ} (hp : 0 ≤ p) (hBp : B < p)
    (hcount : ∀ᶠ R : ℝ in atTop,
      (∑' i : {i | r i ≤ R}, w i) ≤ C * R ^ B) :
    Summable (fun i ↦ w i * (r i) ^ (-p)) := by
  classical
  -- Partition the radii into dyadic annuli, each with a finite index set.
  let bin (i : ι) : ℕ := ⌊Real.logb 2 (r i)⌋₊
  have hb (i : ι) : (2 : ℝ) ^ bin i ≤ r i ∧ r i < (2 : ℝ) ^ (bin i + 1) :=
    ⟨Real.pow_natFloor_logb_le_self (by norm_num) (hr i),
      Real.lt_pow_natFloor_logb_add_one (by norm_num) (by linarith [hr i])⟩
  have hbinfinite (n : ℕ) : {i | bin i = n}.Finite :=
    (hfinite ((2 : ℝ) ^ (n + 1))).subset (fun i hi ↦ by
      have hi' : bin i = n := hi
      rw [Set.mem_ofPred_eq]
      simpa only [hi'] using (hb i).2.le)
  let (n : ℕ) : Fintype {i | bin i = n} := (hbinfinite n).fintype
  let (R : ℝ) : Fintype {i | r i ≤ R} := (hfinite R).fintype
  rw [summable_partition (fun i ↦ mul_nonneg (hw i) (Real.rpow_nonneg (by linarith [hr i]) _))
    (s := fun n ↦ {i | bin i = n}) (fun i ↦ ⟨bin i, rfl, fun n hn ↦ hn.symm⟩)]
  refine ⟨fun n ↦ Summable.of_finite, ?_⟩
  -- The annular upper bounds form a convergent geometric series because B < p.
  let q : ℝ := 2 ^ (B - p)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hBp)
  have hgeo := (summable_geometric_of_lt_one hq0 hq1).mul_left (C * 2 ^ B)
  apply hgeo.of_norm_bounded_eventually_nat
  have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually hcount] with n hn
  have hsum0 : 0 ≤ ∑' i : {i | bin i = n}, w i * (r i) ^ (-p) :=
    tsum_nonneg (fun i ↦ mul_nonneg (hw i) (Real.rpow_nonneg (by linarith [hr i]) _))
  rw [Real.norm_eq_abs, abs_of_nonneg hsum0]
  -- Compare the weight of one annulus with the enclosing sublevel count.
  have hweight : (∑' i : {i | bin i = n}, w i) ≤
      ∑' i : {i | r i ≤ (2 : ℝ) ^ (n + 1)}, w i := by
    let e : {i | bin i = n} → {i | r i ≤ (2 : ℝ) ^ (n + 1)} :=
      fun i ↦ ⟨i, by
        have hi : bin i = n := i.property
        rw [Set.mem_ofPred_eq]
        simpa only [hi] using (hb i).2.le⟩
    apply Summable.tsum_le_tsum_of_inj e
      (fun i j h ↦ Subtype.ext (congrArg
        (fun t : {i | r i ≤ (2 : ℝ) ^ (n + 1)} ↦ (t : ι)) h))
      (fun i _ ↦ hw i) (fun i ↦ le_rfl) Summable.of_finite Summable.of_finite
  have hscale : ((2 : ℝ) ^ (n + 1)) ^ B * ((2 : ℝ) ^ n) ^ (-p) =
      2 ^ B * q ^ n := by
    simpa only [q, sub_eq_add_neg] using Real.pow_succ_rpow_mul_pow_rpow zero_le_two B (-p) n
  calc
    _ ≤ ∑' i : {i | bin i = n}, w i * ((2 : ℝ) ^ n) ^ (-p) := by
      apply Summable.tsum_le_tsum _ Summable.of_finite Summable.of_finite
      intro i
      apply mul_le_mul_of_nonneg_left _ (hw i)
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hp)
      have hi : bin i = n := i.property
      simpa only [hi] using (hb i).1
    _ = (∑' i : {i | bin i = n}, w i) * ((2 : ℝ) ^ n) ^ (-p) := tsum_mul_right
    _ ≤ (C * ((2 : ℝ) ^ (n + 1)) ^ B) * ((2 : ℝ) ^ n) ^ (-p) :=
      mul_le_mul_of_nonneg_right (hweight.trans hn) (by positivity)
    _ = (C * 2 ^ B) * q ^ n := by rw [mul_assoc, hscale]; ring

/-- **Reciprocal powers are summable when the fibres grow polynomially.** Let `N : ι → ℕ` take
each nonzero value `q` on a finite set of at most `C * q ^ n` indices. Then `∑ N(i) ^ (-σ)`
converges for every `σ > n + 1`. Indices with `N i = 0` contribute `0`, by the junk value of
`0 ^ (-σ)`. It applies to the Dirichlet series `∑_x N(x) ^ (-σ)` over the points `x` of a scheme
of finite type over `ℤ`, with `N(x)` the size of the residue field. -/
theorem summable_natCast_rpow_neg_of_ncard_fiber_le {ι : Type*} (N : ι → ℕ) {C n : ℕ}
    (hfin : ∀ q ≠ 0, {i | N i = q}.Finite) (hcard : ∀ q ≠ 0, {i | N i = q}.ncard ≤ C * q ^ n)
    {σ : ℝ} (hσ : n + 1 < σ) : Summable fun i ↦ (N i : ℝ) ^ (-σ) := by
  classical
  have hσ0 : -σ ≠ 0 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  -- The fibre over `q` contributes at most `C * q ^ n * q ^ (-σ) = C * q ^ (n - σ)`.
  have hsum : Summable fun q : ℕ ↦ (C : ℝ) * ((q : ℝ) ^ n * (q : ℝ) ^ (-σ)) := by
    have h := (Real.summable_nat_rpow (p := (n : ℝ) - σ)).mpr (by linarith)
    refine (h.mul_left (C : ℝ)).congr fun q ↦ ?_
    rw [sub_eq_add_neg, Real.rpow_add' q.cast_nonneg (by linarith), Real.rpow_natCast]
  refine summable_of_sum_le (c := ∑' q : ℕ, (C : ℝ) * ((q : ℝ) ^ n * (q : ℝ) ^ (-σ)))
    (fun i ↦ by positivity) fun u ↦ ?_
  calc ∑ i ∈ u, (N i : ℝ) ^ (-σ)
      = ∑ q ∈ u.image N, ((u.filter (N · = q)).card : ℝ) * (q : ℝ) ^ (-σ) := by
        rw [Finset.sum_comp (fun q : ℕ ↦ (q : ℝ) ^ (-σ)) N]
        simp only [nsmul_eq_mul]
    _ ≤ ∑ q ∈ u.image N, (C : ℝ) * ((q : ℝ) ^ n * (q : ℝ) ^ (-σ)) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rcases eq_or_ne q 0 with rfl | hq
        · simp [Real.zero_rpow hσ0]
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hle : (u.filter (N · = q)).card ≤ C * q ^ n := by
          rw [← Set.ncard_coe_finset]
          exact (Set.ncard_le_ncard (fun i hi ↦ (Finset.mem_filter.mp hi).2) (hfin q hq)).trans
            (hcard q hq)
        exact_mod_cast hle
    _ ≤ ∑' q : ℕ, (C : ℝ) * ((q : ℝ) ^ n * (q : ℝ) ^ (-σ)) :=
        hsum.sum_le_tsum _ fun _ _ ↦ by positivity

/-- **The shifted `p`-series in `𝕜`.** For an integer exponent `n > 1`, the norms of the
reciprocals `((k + 1) ^ n)⁻¹` in an `RCLike` field `𝕜` are summable over `k : ℕ`. -/
theorem summable_norm_inv_natCast_add_one_zpow (𝕜 : Type*) [RCLike 𝕜] {n : ℤ} (hn : 1 < n) :
    Summable fun k : ℕ ↦ ‖((k + 1 : 𝕜) ^ n)⁻¹‖ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
  simpa [zpow_natCast, one_div] using summable_pow_div_add (1 : 𝕜) m 1 (by omega)

/-- Along a nonvanishing arithmetic progression `w + v n`, the norms of the inverse `k`-th powers
are not summable for `k < 2`: they are bounded below by a multiple of the harmonic series. -/
theorem not_summable_norm_zpow_neg_add_mul {k : ℕ} {v : ℂ} (hk : k < 2) {w : ℂ}
    (hne : ∀ n : ℕ, w + v * n ≠ 0) :
    ¬ Summable fun n : ℕ ↦ ‖(w + v * n) ^ (-(k : ℤ))‖ := by
  intro h1
  set C : ℝ := ‖w‖ + ‖v‖ + 1 with hC
  have hC1 : 1 ≤ C := by linarith [norm_nonneg w, norm_nonneg v]
  -- the harmonic lower bound `‖w + v n‖ ≤ C (n + 1)`, hence `1 / (C (n + 1)) ≤ ‖(w + v n)⁻ᵏ‖`
  have hbound (n : ℕ) : 1 / (C * (n + 1)) ≤ ‖(w + v * n) ^ (-(k : ℤ))‖ := by
    have hpos : 0 < ‖w + v * n‖ := norm_pos_iff.mpr (hne n)
    have hle : ‖w + v * n‖ ≤ C * (n + 1) := by
      calc ‖w + v * n‖ ≤ ‖w‖ + ‖v‖ * n := by
            refine (norm_add_le _ _).trans ?_
            simp
        _ ≤ C * (n + 1) := by
            rw [hC]
            have : (0 : ℝ) ≤ n := n.cast_nonneg
            nlinarith [norm_nonneg w, norm_nonneg v]
    interval_cases k
    · simp only [Nat.cast_zero, neg_zero, zpow_zero, norm_one]
      rw [div_le_one (by positivity)]
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    · simp only [Nat.cast_one, zpow_neg, zpow_one, norm_inv]
      rw [← one_div]
      exact one_div_le_one_div_of_le hpos hle
  have h2 : Summable fun n : ℕ ↦ 1 / (C * (n + 1)) :=
    h1.of_nonneg_of_le (fun n ↦ by positivity) hbound
  have h3 : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) := by
    refine (h2.mul_left C).congr fun n ↦ ?_
    push_cast
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h3)

/-- **Tails dominated by shifted powers.** If `0 ≤ b m ≤ E * (m + n₀) ^ (e - s)` with `e ≤ 0`
and `1 < s`, then the tails satisfy `∑_{m > n} b m ≤ E * S * (n + 1 + n₀) ^ e`, where
`S = ∑ m, (m + n₀) ^ (-s)`. -/
theorem tsum_Ioi_le_of_le_rpow {b : ℕ → ℝ} {E e s : ℝ} {n₀ : ℕ} (hE : 0 ≤ E) (he : e ≤ 0)
    (hs : 1 < s) (hb0 : ∀ m, 0 ≤ b m) (hb : ∀ m, b m ≤ E * ((m + n₀ : ℕ) : ℝ) ^ (e - s))
    (n : ℕ) : ∑' m : Set.Ioi n, b m ≤
      E * (∑' m : ℕ, ((m + n₀ : ℕ) : ℝ) ^ (-s)) * ((n + 1 + n₀ : ℕ) : ℝ) ^ e := by
  have hbs : Summable b := (((summable_nat_add_iff n₀).2
    (Real.summable_nat_rpow.2 (by linarith))).mul_left E).of_nonneg_of_le hb0 hb
  -- reindex the tail over `m > n` as the shifted sum `∑ᵢ b (i + (n + 1))`
  refine ((hbs.subtype _).tsum_le_tsum_of_inj (fun m : Set.Ioi n ↦ (m : ℕ) - (n + 1))
    (fun m m' h ↦ ?_) (fun _ _ ↦ hb0 _) (fun m ↦ ?_) ((summable_nat_add_iff (n + 1)).2 hbs)).trans
    (tsum_nat_add_le_of_le_rpow hE he hs hb0 hb (by omega))
  · have := m.property.out
    have := m'.property.out
    exact Subtype.ext (by simp only at h; omega)
  · have := m.property.out
    exact le_of_eq (congrArg b (by omega))

/-- `∑_{a,b ≥ 0} (a + b + 2)^{−2}` diverges. Adapted from B. Braams,
`lean-DLMF`, `DLMF/Theta/PowerSeries.lean`. -/
theorem not_summable_one_div_add_add_two_sq :
    ¬ Summable fun p : ℕ × ℕ ↦ (1 : ℝ) / ((p.1 : ℝ) + p.2 + 2) ^ 2 := by
  intro h
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
  refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun a ↦ ?_) (h.prod.mul_left 4)
  -- the terms with `b ≤ a` contribute at least `(a + 1) / (2 (a + 1))²`
  have hsum := (h.prod_factor a).card_add_one_nsmul_le_tsum
    (s := Finset.range a) (j := a) (by simp) (fun b hb ↦ by
      have := (Finset.mem_range.mp hb).le
      gcongr) (fun _ _ _ ↦ by positivity)
  rw [Finset.card_range, nsmul_eq_mul] at hsum
  calc (1 : ℝ) / ((a + 1 : ℕ) : ℝ) = 4 * (((a + 1 : ℕ) : ℝ) * (1 / (2 * (a + 1)) ^ 2)) := by
        push_cast
        field_simp
        norm_num
    _ ≤ _ := by
      rw [show 2 * ((a : ℝ) + 1) = a + a + 2 by ring]
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)

end TauCeti

