/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Families with summable inverse powers

Let `a : ι → E` be a family in a normed group and `0 ≤ τ` with `∑' i, ‖a i‖⁻¹ ^ τ < ∞`, as for
the zeros of an entire function of finite order below `τ`. Then only finitely many nonzero
`a i` lie in each ball `‖a i‖ ≤ R`, and any finite set of them numbers at most
`R ^ τ * ∑' i, ‖a i‖⁻¹ ^ τ`.

With natural weights `m`, summability of `∑' i, m i * ‖a i‖⁻¹ ^ τ` passes to every larger
exponent, since only finitely many terms have `‖a i‖ < 1`. At an exponent `p + 1 ≥ τ` it gives
the hypothesis `∑' i, m i * (R / ‖a i‖) ^ (p + 1) < ∞` of the genus-`p` primary product. The
unweighted natural-exponent forms state the same for `∑' i, ‖a i‖ ^ -(p + 1)`.

## Main results

* `Summable.finite_setOf_ne_zero_norm_le`: `{i | a i ≠ 0 ∧ ‖a i‖ ≤ R}` is finite.
* `Summable.card_le_rpow_mul_tsum`: for `0 ≤ R`, a finite set of indices with `a i ≠ 0` and
  `‖a i‖ ≤ R` has at most `R ^ τ * ∑' i, ‖a i‖⁻¹ ^ τ` elements.
* `Summable.natCast_mul_inv_rpow_of_le`: with natural weights, summability of
  `m i * ‖a i‖⁻¹ ^ τ` passes from `τ` to every `σ ≥ τ`.
* `Summable.natCast_mul_div_pow_succ`: for `τ ≤ p + 1`, it gives summability of
  `m i * (R / ‖a i‖) ^ (p + 1)` for every `R`.
* `Summable.norm_pow_inv_of_le`, `Summable.div_norm_pow`: the unweighted forms with natural
  exponents, summability of `‖a i‖ ^ -(p + 1)` passing to every larger `q` and giving
  summability of `(R / ‖a i‖) ^ (p + 1)`.
* `Summable.norm_add_inv_rpow`: if only finitely many `a i` vanish, summability of `‖a i‖⁻¹ ^ τ`
  passes to the translated family `a i + c`.
* `Real.summable_one_div_add_iff`: if only finitely many denominators vanish, `∑ 1 / (a i + c)`
  converges absolutely if and only if `∑ 1 / a i` does.
* `Real.summable_one_div_add_iff_of_le`: for `a i ≥ b`, summability of `1 / (a i + c)` is
  independent of the shift `c > -b`.
-/

public section

open Filter

namespace Summable

variable {ι E : Type*} [NormedAddGroup E] {τ : ℝ} {a : ι → E}

/-- If `∑' i, ‖a i‖⁻¹ ^ τ` converges with `0 ≤ τ`, only finitely many nonzero `a i` have norm at
most `R`. -/
theorem finite_setOf_ne_zero_norm_le (ha : Summable fun i ↦ ‖a i‖⁻¹ ^ τ) (hτ : 0 ≤ τ) (R : ℝ) :
    {i | a i ≠ 0 ∧ ‖a i‖ ≤ R}.Finite := by
  rcases le_or_gt R 0 with hR | hR
  · exact Set.finite_empty.subset fun i hi ↦ (norm_pos_iff.mpr hi.1).not_ge (hi.2.trans hR)
  have hε : 0 < R⁻¹ ^ τ := Real.rpow_pos_of_pos (inv_pos.mpr hR) τ
  refine (eventually_cofinite.mp (ha.tendsto_cofinite_zero.eventually (gt_mem_nhds hε))).subset
    fun i hi ↦ not_lt.mpr ?_
  exact Real.rpow_le_rpow (inv_nonneg.mpr hR.le) (inv_anti₀ (norm_pos_iff.mpr hi.1) hi.2) hτ

/-- If `∑' i, ‖a i‖⁻¹ ^ τ` converges with `0 ≤ τ`, a finite set of indices with `a i ≠ 0` and
`‖a i‖ ≤ R`, `0 ≤ R`, has at most `R ^ τ * ∑' i, ‖a i‖⁻¹ ^ τ` elements. -/
theorem card_le_rpow_mul_tsum (ha : Summable fun i ↦ ‖a i‖⁻¹ ^ τ) (hτ : 0 ≤ τ) {R : ℝ}
    (hR : 0 ≤ R) {s : Finset ι} (hs : ∀ i ∈ s, a i ≠ 0 ∧ ‖a i‖ ≤ R) :
    (s.card : ℝ) ≤ R ^ τ * ∑' i, ‖a i‖⁻¹ ^ τ := by
  calc
    (s.card : ℝ) = ∑ i ∈ s, 1 := by simp
    _ ≤ ∑ i ∈ s, R ^ τ * ‖a i‖⁻¹ ^ τ := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr (hs i hi).1
      rw [← Real.mul_rpow hR (by positivity), ← div_eq_mul_inv]
      exact Real.one_le_rpow ((one_le_div hpos).mpr (hs i hi).2) hτ
    _ ≤ R ^ τ * ∑' i, ‖a i‖⁻¹ ^ τ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ha.sum_le_tsum s fun i _ ↦ by positivity)
        (Real.rpow_nonneg hR τ)

/-- If `∑' i, m i * ‖a i‖⁻¹ ^ τ` converges for natural weights `m` and `0 ≤ τ`, then so does
`∑' i, m i * ‖a i‖⁻¹ ^ σ` for every `σ ≥ τ`. -/
theorem natCast_mul_inv_rpow_of_le {m : ι → ℕ} (ha : Summable fun i ↦ (m i : ℝ) * ‖a i‖⁻¹ ^ τ)
    (hτ : 0 ≤ τ) {σ : ℝ} (hτσ : τ ≤ σ) : Summable fun i ↦ (m i : ℝ) * ‖a i‖⁻¹ ^ σ := by
  refine ha.of_norm_bounded_eventually ?_
  filter_upwards [ha.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)] with i hi
  rw [Real.norm_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos (m i) with hm | hm
  · simp [hm]
  have hm1 : (1 : ℝ) ≤ m i := by exact_mod_cast hm
  have hx1 : ‖a i‖⁻¹ ≤ 1 := by
    by_contra! hx
    nlinarith [Real.one_le_rpow hx.le hτ]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' (by positivity) hx1 hτ hτσ) (Nat.cast_nonneg _)

/-- If `∑' i, m i * ‖a i‖⁻¹ ^ τ` converges for natural weights `m` and `0 ≤ τ ≤ p + 1`, then so
does `∑' i, m i * (R / ‖a i‖) ^ (p + 1)` for every `R`: the summability hypothesis of the
genus-`p` primary product. -/
theorem natCast_mul_div_pow_succ {m : ι → ℕ} (ha : Summable fun i ↦ (m i : ℝ) * ‖a i‖⁻¹ ^ τ)
    (hτ : 0 ≤ τ) {p : ℕ} (hτp : τ ≤ p + 1) (R : ℝ) :
    Summable fun i ↦ (m i : ℝ) * (R / ‖a i‖) ^ (p + 1) := by
  refine ((ha.natCast_mul_inv_rpow_of_le hτ (σ := ((p + 1 : ℕ) : ℝ))
    (by push_cast; exact hτp)).mul_left (R ^ (p + 1))).congr fun i ↦ ?_
  rw [Real.rpow_natCast, div_eq_mul_inv, mul_pow]
  ring

/-- Summability of `‖a i‖ ^ -(p + 1)` passes to every larger exponent. -/
theorem norm_pow_inv_of_le {p q : ℕ} (h : Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹) (hpq : p ≤ q) :
    Summable fun i ↦ (‖a i‖ ^ (q + 1))⁻¹ := by
  have hconv (n : ℕ) (i : ι) :
      ((1 : ℕ) : ℝ) * ‖a i‖⁻¹ ^ ((n + 1 : ℕ) : ℝ) = (‖a i‖ ^ (n + 1))⁻¹ := by
    rw [Nat.cast_one, one_mul, Real.rpow_natCast, inv_pow]
  simpa only [hconv] using (h.congr fun i ↦ (hconv p i).symm).natCast_mul_inv_rpow_of_le
    (by positivity) (σ := ((q + 1 : ℕ) : ℝ)) (by exact_mod_cast Nat.succ_le_succ hpq)

/-- Summability of `‖a i‖ ^ -(p + 1)` gives summability of `(R / ‖a i‖) ^ (p + 1)` for every
real `R`, the convergence hypothesis of the primary products of constant genus `p`. -/
theorem div_norm_pow {p : ℕ} (h : Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹) (R : ℝ) :
    Summable fun i ↦ (R / ‖a i‖) ^ (p + 1) :=
  (h.mul_left (R ^ (p + 1))).congr fun i ↦ by rw [div_pow, div_eq_mul_inv]

/-- If `∑' i, ‖a i‖⁻¹ ^ τ` converges with `0 ≤ τ` and only finitely many `a i` vanish, then
`∑' i, ‖a i + c‖⁻¹ ^ τ` converges for every `c`. -/
theorem norm_add_inv_rpow (ha : Summable fun i ↦ ‖a i‖⁻¹ ^ τ) (hτ : 0 ≤ τ)
    (h0 : {i | a i = 0}.Finite) (c : E) : Summable fun i ↦ ‖a i + c‖⁻¹ ^ τ := by
  refine (ha.mul_left (2 ^ τ)).of_norm_bounded_eventually ?_
  -- Outside a finite set `2 ‖c‖ < ‖a i‖`, so `‖a i‖ / 2 ≤ ‖a i + c‖`.
  filter_upwards [h0.compl_mem_cofinite,
    (ha.finite_setOf_ne_zero_norm_le hτ (2 * ‖c‖)).compl_mem_cofinite] with i hi hi'
  have hc : 2 * ‖c‖ < ‖a i‖ := not_le.1 fun h ↦ hi' ⟨hi, h⟩
  have hac : ‖a i‖ - ‖c‖ ≤ ‖a i + c‖ := norm_sub_le_norm_add _ _
  have hpos : 0 < ‖a i‖ := norm_pos_iff.2 hi
  rw [Real.norm_of_nonneg (by positivity), ← Real.mul_rpow zero_le_two (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hτ
  rw [← div_eq_mul_inv, ← inv_div]
  exact inv_anti₀ (by positivity) (by linarith)

end Summable

/-- For a real family `a` and `c : ℝ` such that only finitely many of the `a i` and of the
`a i + c` vanish, `∑ 1 / (a i + c)` converges absolutely if and only if `∑ 1 / a i` does. -/
theorem Real.summable_one_div_add_iff {ι : Type*} {a : ι → ℝ} (c : ℝ) (h0 : {i | a i = 0}.Finite)
    (hc : {i | a i + c = 0}.Finite) :
    (Summable fun i ↦ 1 / (a i + c)) ↔ Summable fun i ↦ 1 / a i := by
  have key {b : ι → ℝ} (hb : {i | b i = 0}.Finite) (d : ℝ) (h : Summable fun i ↦ 1 / b i) :
      Summable fun i ↦ 1 / (b i + d) := by
    rw [← summable_abs_iff] at h ⊢
    simp only [← Real.norm_eq_abs, one_div, norm_inv] at h ⊢
    simpa only [Real.rpow_one] using
      Summable.norm_add_inv_rpow (τ := 1) (by simpa only [Real.rpow_one] using h) zero_le_one hb d
  exact ⟨fun h ↦ by simpa only [add_neg_cancel_right] using key hc (-c) h, key h0 c⟩

/-- For a real family `λₖ ≥ a`, convergence of `∑ₖ 1 / (λₖ + c)` is the same for all `c > -a`. -/
theorem Real.summable_one_div_add_iff_of_le {ι : Type*} {lam : ι → ℝ} (c d : ℝ) {a : ℝ}
    (hc : 0 < a + c) (hd : 0 < a + d)
    (hlam : ∀ k, a ≤ lam k) :
    (Summable fun k ↦ 1 / (lam k + c)) ↔ Summable fun k ↦ 1 / (lam k + d) := by
  have hfin {e : ℝ} (he : 0 < a + e) : {k | lam k + e = 0}.Finite :=
    Set.finite_empty.subset fun k (hk : lam k + e = 0) ↦ by linarith [hlam k]
  have h := Real.summable_one_div_add_iff (d - c) (hfin hc)
    (by simpa only [add_add_sub_cancel] using hfin hd)
  simpa only [add_add_sub_cancel] using h.symm
