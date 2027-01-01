/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Lebesgue.Sublevel.Growth
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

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
`∑_{k ∈ s} k⁻² ≤ 2 / (m + 1)` for a finite set `s` of natural numbers above `m`. The one-dimensional
shifted `p`-series criteria, arithmetic-progression divergence bounds, and shifted-power tail bounds
live in `TauCeti.Analysis.PSeries.Shifted`, which needs none of the zeta values used here.

A family with nonnegative weights and finite sublevel sets has summable reciprocal powers whenever
its weighted sublevel counts grow at a strictly smaller exponent. In two natural variables,
`∑_{a, b ≥ 0} (a + b + c) ^ s` converges if and only if `s < -2`.

## Main results

* `TauCeti.tsum_nat_add_one_rpow` — `∑' n : ℕ, (n + 1) ^ r = ∑' n : ℕ, n ^ r`.
* `TauCeti.tsum_nat_rpow_neg_le_two` — `∑' m : ℕ, m ^ (-t) ≤ 2` for `2 ≤ t`.
* `TauCeti.hasSum_int_inv_sq` — `∑_{n ∈ ℤ} n⁻² = π ^ 2 / 3`.
* `TauCeti.hasSum_one_div_add_one_sq` — `∑_{n ≥ 0} 1 / (n + 1) ^ 2 = π ^ 2 / 6`.
* `TauCeti.sum_inv_sq_le_two_div_of_forall_lt` — `∑_{k ∈ s} k⁻² ≤ 2 / (m + 1)` for a finite set
  `s` of natural numbers `k > m`.
* `Nat.tsum_ite_lt_inv_sq_le_two_div` — `∑_{k > m} k⁻² ≤ 2 / (m + 1)` in `ℝ≥0∞`.
* `TauCeti.summable_mul_rpow_of_count_growth` — nonnegatively weighted reciprocal powers are
  summable when sublevel counts grow at a smaller exponent.
* `TauCeti.summable_natCast_rpow_neg_of_ncard_fiber_le` — `∑ N(i) ^ (-σ)` converges for
  `σ > n + 1` when each nonzero value `q` of `N : ι → ℕ` is taken at most `C * q ^ n` times.
* `TauCeti.summable_add_add_rpow_iff`, `TauCeti.summable_one_div_add_add_pow_iff` — the double
  series `∑_{a, b ≥ 0} (a + b + c) ^ s` converges if and only if `s < -2`, and
  `∑_{a, b ≥ 0} 1 / (a + b + c) ^ k` converges if and only if `2 < k`.
-/

public section

namespace TauCeti

/-! ### Real `p`-series values and bounds -/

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

/-! ### Summability from counting bounds -/

/-- Nonnegatively weighted reciprocal powers are summable when the weighted sublevel counts grow at
a strictly smaller power and every sublevel set is finite. -/
theorem summable_mul_rpow_of_count_growth {ι : Type*} (r w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hfinite : ∀ R : ℝ, {i | r i ≤ R}.Finite)
    {C B p : ℝ} (hBp : B < p)
    (hcount : ∀ᶠ R : ℝ in atTop,
      (∑' i : {i | r i ≤ R}, w i) ≤ C * R ^ B) :
    Summable (fun i ↦ w i * (r i) ^ (-p)) := by
  classical
  -- When `p ≤ 0`, `B < 0` forces `C * R ^ B → 0`, so every weight vanishes.
  rcases le_or_gt p 0 with hp | hp
  · have hw0 (i : ι) : w i = 0 := by
      refine le_antisymm (ge_of_tendsto (f := fun R : ℝ ↦ C * R ^ B)
        (by simpa only [mul_zero, neg_neg] using
          (tendsto_rpow_neg_atTop (neg_pos.mpr (hBp.trans_le hp))).const_mul C) ?_) (hw i)
      filter_upwards [hcount, eventually_ge_atTop (r i)] with R hR hri
      have := (hfinite R).to_subtype
      exact (Summable.of_finite.le_tsum (⟨i, hri⟩ : {j | r j ≤ R}) fun j _ ↦ hw j).trans hR
    simp [hw0]
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hcount
  set R₀ : ℝ := max 1 R₁
  have hR₀1 : 1 ≤ R₀ := le_max_left 1 R₁
  let v (i : ι) : ℝ := max R₀ (r i)
  have hv1 (i : ι) : 1 ≤ v i := hR₀1.trans (le_max_left R₀ (r i))
  have hle := tsum_mul_ofReal_rpow_neg_le_of_tsum_indicator_le_rpow
    (w := fun i ↦ ENNReal.ofReal (w i)) (v := v) (C := ENNReal.ofReal C)
    (fun i _ ↦ hv1 i) hp hBp fun R hR ↦ by
      rcases lt_or_ge R R₀ with hlt | hge
      · have hempty : {i | v i ≤ R} = ∅ := Set.eq_empty_of_forall_notMem fun i hi ↦
          hlt.not_ge ((le_max_left R₀ (r i)).trans hi)
        simp [hempty]
      · have heq : {i | v i ≤ R} = {i | r i ≤ R} :=
          Set.ext fun i ↦ max_le_iff.trans (and_iff_right hge)
        have := (hfinite R).to_subtype
        rw [heq, ← tsum_subtype,
          ← ENNReal.ofReal_tsum_of_nonneg (fun i : {i | r i ≤ R} ↦ hw i) Summable.of_finite,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans hR) _), mul_comm (R ^ B)]
        exact ENNReal.ofReal_le_ofReal (hR₁ R ((le_max_right 1 R₁).trans hge))
  have hsum_v : Summable fun i ↦ w i * v i ^ (-p) := by
    refine (ENNReal.tsum_ofReal_ne_top_iff fun i ↦
      mul_nonneg (hw i) (Real.rpow_nonneg (zero_le_one.trans (hv1 i)) _)).mp ?_
    simp_rw [ENNReal.ofReal_mul (hw _)]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle
  refine hsum_v.congr_cofinite ?_
  filter_upwards [(hfinite R₀).compl_mem_cofinite] with i hi
  have hi' : ¬ r i ≤ R₀ := hi
  simp only [v, max_eq_right (le_of_not_ge hi')]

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

/-! ### Double `p`-series -/

/-- Divergence half of `summable_add_add_rpow_iff`. Adapted from B. Braams, `lean-DLMF`,
`DLMF/Theta/PowerSeries.lean`. -/
private theorem not_summable_add_add_rpow_of_le {c s : ℝ} (hs : -2 ≤ s) :
    ¬ Summable fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + p.2 + c) ^ s := by
  intro h
  set N : ℕ := ⌈|c|⌉₊ + 1
  have hlow (a : ℕ) : (1 / 9 : ℝ) / ((a : ℝ) + N) ≤
      ∑' b : ℕ, (((a + N : ℕ) : ℝ) + b + c) ^ s := by
    have ha_c : |c| + 1 ≤ (a + N : ℕ) := by
      have : (⌈|c|⌉₊ : ℝ) + 1 ≤ (a + N : ℕ) := by exact_mod_cast (by omega : ⌈|c|⌉₊ + 1 ≤ a + N)
      linarith [Nat.le_ceil |c|]
    have hterm (b : ℕ) (hb : b ∈ Finset.range (a + N + 1)) :
        ((3 * ((a + N : ℕ) : ℝ)) ^ 2)⁻¹ ≤ (((a + N : ℕ) : ℝ) + b + c) ^ s := by
      have hb' : (b : ℝ) ≤ (a + N : ℕ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hge1 : 1 ≤ ((a + N : ℕ) : ℝ) + b + c := by
        linarith [neg_abs_le c, (b.cast_nonneg : (0 : ℝ) ≤ b)]
      calc ((3 * ((a + N : ℕ) : ℝ)) ^ 2)⁻¹ = (3 * ((a + N : ℕ) : ℝ)) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_two]
        _ ≤ (((a + N : ℕ) : ℝ) + b + c) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [le_abs_self c]) (by norm_num)
        _ ≤ (((a + N : ℕ) : ℝ) + b + c) ^ s := Real.rpow_le_rpow_of_exponent_le hge1 hs
    have hsum := ((h.prod_factor (a + N)).sum_le_tsum (Finset.range (a + N + 1)) fun b _ ↦
      Real.rpow_nonneg (by linarith [neg_abs_le c, (b.cast_nonneg : (0 : ℝ) ≤ b)]) s).trans'
      (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    refine le_trans ?_ hsum
    have hpos : (0 : ℝ) < (a + N : ℕ) := by linarith [abs_nonneg c]
    rw [← Nat.cast_add, div_div, one_div, inv_le_iff_one_le_mul₀ (by positivity)]
    field_simp; push_cast; nlinarith
  exact Real.not_summable_div_natCast_add (d := 1 / 9) (by norm_num) N <|
    ((summable_nat_add_iff N).2 h.prod).of_nonneg_of_le (fun _ ↦ by positivity) hlow

/-- The double series `∑_{a, b ≥ 0} (a + b + c) ^ s` over `ℕ × ℕ` converges if and only if
`s < -2`. The divergence half is adapted from B. Braams, `lean-DLMF`,
`DLMF/Theta/PowerSeries.lean`. -/
@[simp]
theorem summable_add_add_rpow_iff {c s : ℝ} :
    Summable (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + p.2 + c) ^ s) ↔ s < -2 := by
  refine ⟨fun h ↦ lt_of_not_ge fun hs ↦ not_summable_add_add_rpow_of_le hs h, fun hs ↦ ?_⟩
  have hsub (R : ℝ) : {q : ℕ × ℕ | (q.1 : ℝ) + q.2 + c ≤ R} ⊆
      ((Finset.range (⌊R - c⌋₊ + 1) ×ˢ Finset.range (⌊R - c⌋₊ + 1) : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) := fun q hq ↦ by
    have hq' : (q.1 : ℝ) + q.2 + c ≤ R := hq
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, Nat.lt_succ_iff]
    exact ⟨Nat.le_floor (by linarith [(q.2.cast_nonneg : (0 : ℝ) ≤ q.2)]),
      Nat.le_floor (by linarith [(q.1.cast_nonneg : (0 : ℝ) ≤ q.1)])⟩
  have hfin (R : ℝ) := (Finset.finite_toSet _).subset (hsub R)
  simpa only [one_mul, neg_neg] using summable_mul_rpow_of_count_growth
    (fun q : ℕ × ℕ ↦ (q.1 : ℝ) + q.2 + c) (fun _ ↦ 1) (fun _ ↦ zero_le_one) hfin
    (C := 9) (B := 2) (p := -s) (by linarith) <| by
      filter_upwards [eventually_ge_atTop (max 1 |c|)] with R hR
      have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
      have hRc : |c| ≤ R := (le_max_right _ _).trans hR
      have := (hfin R).to_subtype
      rw [tsum_const, Nat.card_coe_set_eq, nsmul_one, Real.rpow_two]
      have hle := Set.ncard_le_ncard (hsub R) (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range, ← sq] at hle
      have hcard : ({q : ℕ × ℕ | (q.1 : ℝ) + q.2 + c ≤ R}.ncard : ℝ) ≤
          (⌊R - c⌋₊ + 1 : ℝ) ^ 2 := by exact_mod_cast hle
      nlinarith [Nat.floor_le (by linarith [le_abs_self c] : 0 ≤ R - c), neg_abs_le c,
        le_abs_self c]

/-- The double series `∑_{a, b ≥ 0} 1 / (a + b + c) ^ k` over `ℕ × ℕ` converges if and only if
`2 < k`. -/
theorem summable_one_div_add_add_pow_iff {c : ℝ} {k : ℕ} :
    Summable (fun p : ℕ × ℕ ↦ (1 : ℝ) / ((p.1 : ℝ) + p.2 + c) ^ k) ↔ 2 < k := by
  simp_rw [one_div, ← Real.rpow_neg_natCast_eq_inv_pow]
  rw [summable_add_add_rpow_iff]
  norm_cast
  omega

end TauCeti

