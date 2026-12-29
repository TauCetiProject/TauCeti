/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Topology.Instances.ENNReal

/-!
# Specific limits in `ℝ≥0∞`

## Main results

* `ENNReal.tendsto_natCast_div_add_atTop`: `n / (n + c) → 1` for finite `c`, the counterpart in
  `ℝ≥0∞` of Mathlib's `tendsto_natCast_div_add_atTop`, which is about division semirings.
* `ENNReal.exists_eventually_one_sub_le_div_of_liminf_pow_pos`: if `p nⁿ` has a positive lower
  limit, then `1 - p n = O(1 / n)`.
* `ENNReal.tendsto_zero_of_mul_le_sq_add`: if `f (b α) ≤ f(α) ^ 2 + g(α)` for large `α`, where
  `b > 1`, `f` is at most `1 / 2` on one period `[a, b a]`, `g ≤ 1 / 4` and `g → 0`, then `f → 0`.

## References

* *Subcritical regimes in the Poisson Boolean model of continuum percolation*, Ann. Probab. 36
  (2008), 1209–1220, Lemma 3.7. [arXiv:math/0611369v2](https://arxiv.org/abs/math/0611369v2).
  `ENNReal.tendsto_zero_of_mul_le_sq_add` generalises the limit conclusion from scale ratio `10`
  to any `b > 1` and allows extended nonnegative real values.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace ENNReal

/-- For finite `c`, the sequence `n / (n + c)` tends to `1` in `ℝ≥0∞`. For `c = ∞` it is `0`. -/
theorem tendsto_natCast_div_add_atTop {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) / (n + c)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ 1 + c / n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat hc)
  have hinv := tendsto_inv_iff.2 h
  rw [inv_one] at hinv
  refine hinv.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← ENNReal.div_self hn0 (natCast_ne_top n), ← ENNReal.add_div,
    ENNReal.inv_div (.inl (natCast_ne_top n)) (.inl hn0)]

/-- If the powers `p nⁿ` have a positive lower limit, then `1 - p n = O(1 / n)`. The subtraction is
truncated, so the terms with `p n > 1` satisfy the bound trivially. -/
theorem exists_eventually_one_sub_le_div_of_liminf_pow_pos {p : ℕ → ℝ≥0∞}
    (h : 0 < liminf (fun n ↦ p n ^ n) atTop) :
    ∃ K : ℝ≥0, ∀ᶠ n : ℕ in atTop, 1 - p n ≤ K / n := by
  obtain ⟨ε, hε0, hεL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  have hε : 0 < (ε : ℝ) := by exact_mod_cast hε0
  refine ⟨(-Real.log ε).toNNReal, ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf hεL, eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rcases le_total 1 (p n) with hp | hp
  · simp [tsub_eq_zero_of_le hp]
  lift p n to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hp with q
  -- `ε < qⁿ ≤ exp (-n (1 - q))`
  have hq : (ε : ℝ) < q ^ n := by exact_mod_cast hn
  have hexp : (q : ℝ) ^ n ≤ Real.exp (-(n * (1 - q))) := by
    have h := Real.one_sub_div_pow_le_exp_neg (n := n) (t := n * (1 - q))
      (mul_le_of_le_one_right hn0'.le (sub_le_self _ q.coe_nonneg))
    rwa [mul_div_cancel_left₀ _ hn0'.ne', sub_sub_self] at h
  have hlog : (n : ℝ) * (1 - q) ≤ -Real.log ε := by
    have := (Real.log_lt_iff_lt_exp hε).2 (hq.trans_le hexp)
    linarith
  rw [← ENNReal.ofReal_coe_nnreal (p := q), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ q.coe_nonneg, ← ENNReal.ofReal_natCast n,
    ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_div_of_pos hn0']
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hn0').2 hlog)

/-- **Quadratic recursion along a geometric scale.** Let `b > 1` and `a > 0`. If `f` is at most
`1 / 2` on `[a, b * a]` and `f (b * α) ≤ f α ^ 2 + g α` for `α ≥ a`, where `g ≤ 1 / 4` on `[a, ∞)`
and `g → 0` at infinity, then `f → 0` at infinity. -/
theorem tendsto_zero_of_mul_le_sq_add {f g : ℝ → ℝ≥0∞} {a b : ℝ} (hb : 1 < b) (ha : 0 < a)
    (hf : ∀ α ∈ Set.Icc a (b * a), f α ≤ 2⁻¹) (hrec : ∀ α ≥ a, f (b * α) ≤ f α ^ 2 + g α)
    (hg : ∀ α ≥ a, g α ≤ 4⁻¹) (hg0 : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hb0 : 0 < b := one_pos.trans hb
  have h4 : (2⁻¹ : ℝ≥0∞) ^ 2 + 4⁻¹ = 2⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  -- The bound `1 / 2` propagates from one period of scales to the next.
  have hhalf (n : ℕ) : ∀ α ≥ a, α ≤ b ^ n * (b * a) → f α ≤ 2⁻¹ := by
    induction n with
    | zero => exact fun α h1 h2 ↦ hf α ⟨h1, by simpa using h2⟩
    | succ n ih =>
      intro α h1 h2
      rcases le_or_gt α (b * a) with h | h
      · exact hf α ⟨h1, h⟩
      have h1' : a ≤ α / b := (le_div_iff₀' hb0).2 h.le
      calc f α = f (b * (α / b)) := by rw [mul_div_cancel₀ _ hb0.ne']
        _ ≤ 2⁻¹ ^ 2 + 4⁻¹ := (hrec _ h1').trans <| by
          gcongr
          · exact ih _ h1' ((div_le_iff₀' hb0).2 (by rwa [← mul_assoc, ← pow_succ']))
          · exact hg _ h1'
        _ = 2⁻¹ := h4
  have hle (α : ℝ) (hα : a ≤ α) : f α ≤ 2⁻¹ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (α / (b * a)) hb
    exact hhalf n α hα ((div_le_iff₀ (by positivity)).1 hn.le)
  -- So the upper limit `L` of `f` satisfies `L ≤ 2⁻¹ * L`.
  have hL : limsup f atTop ≤ 2⁻¹ * limsup f atTop := by
    calc limsup f atTop = limsup (fun α ↦ f (b * α)) atTop := by
          have : map (fun α : ℝ ↦ b * α) atTop = atTop := (OrderIso.mulLeft₀ b hb0).map_atTop
          exact (congrArg (limsup f) this).symm.trans (limsup_comp f (b * ·) atTop).symm
      _ ≤ limsup ((fun α ↦ 2⁻¹ * f α) + g) atTop := by
          refine limsup_le_limsup ((eventually_ge_atTop a).mono fun α hα ↦ ?_)
          refine (hrec α hα).trans ?_
          rw [sq, Pi.add_apply]
          gcongr
          exact hle α hα
      _ = 2⁻¹ * limsup f atTop := by
          rw [ENNReal.limsup_add_of_right_tendsto_zero hg0,
            ENNReal.limsup_const_mul_of_ne_top (by simp)]
  refine tendsto_of_le_liminf_of_limsup_le zero_le ?_
  have hL2 : limsup f atTop ≤ 2⁻¹ :=
    limsup_le_of_le (by isBoundedDefault) ((eventually_ge_atTop a).mono hle)
  by_contra! h0
  refine hL.not_gt ?_
  rw [mul_comm, ← div_eq_mul_inv]
  exact ENNReal.half_lt_self h0.ne' (hL2.trans_lt (by simp)).ne

end ENNReal
