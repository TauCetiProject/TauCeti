/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Duality and variational formulas for entropy

For a probability measure `μ` and an a.e. nonnegative function `g` such that `g` and `g log g`
are integrable, this file proves the two variational descriptions of the entropy
`Ent_μ(g) = ∫ g log g dμ - (∫ g dμ) log (∫ g dμ)`:

* the **duality formula**: `Ent_μ(g)` is the least upper bound of `∫ U g dμ` over the functions
  `U` with `∫ exp U dμ = 1`, and more generally `∫ W g dμ ≤ Ent_μ(g) + (∫ g dμ) log ∫ exp W dμ`
  for every `W` with `exp W` integrable;
* the **variational formula**: `Ent_μ(g) ≤ ∫ (g (log g - log u) - (g - u)) dμ` for every
  constant `u > 0`, with equality at `u = ∫ g dμ`.

Both are the steps through which the entropy method turns bounds on entropies into bounds on
moment generating functions: the duality formula decouples `∫ W g dμ` into an entropy and a
logarithmic moment generating function, and the variational formula bounds an entropy by the
integral of a pointwise nonnegative quantity.

## Main statements

* `MeasureTheory.Measure.integral_mul_le_entropy_add_mul_log_integral_exp`: the entropy
  inequality `∫ W g dμ ≤ Ent_μ(g) + (∫ g dμ) log ∫ exp W dμ`.
* `MeasureTheory.Measure.isLUB_entropy`: the duality formula.
* `MeasureTheory.Measure.entropy_le_integral_mul_log_sub`: the variational formula.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Theorem 4.13 (p. 97)
  and Corollary 4.17 (p. 100).
* R. van Handel, *Probability in High Dimension*, Lemma 3.15 (p. 57).
-/

public section

open MeasureTheory Filter Real
open scoped Topology

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- **The entropy inequality.** For an a.e. nonnegative `g` with `g` and `g log g` integrable
under a probability measure, and every `W` with `exp W` and `W g` integrable,
`∫ W g dμ ≤ Ent_μ(g) + (∫ g dμ) log ∫ exp W dμ`. -/
theorem integral_mul_le_entropy_add_mul_log_integral_exp (μ : Measure α) [IsProbabilityMeasure μ]
    {g W : α → ℝ} (hg : 0 ≤ᵐ[μ] g) (hgi : Integrable g μ)
    (hgl : Integrable (fun x ↦ g x * log (g x)) μ)
    (hW : Integrable (fun x ↦ exp (W x)) μ) (hWg : Integrable (fun x ↦ W x * g x) μ) :
    ∫ x, W x * g x ∂μ ≤
      entropy μ g + (∫ x, g x ∂μ) * log (∫ x, exp (W x) ∂μ) := by
  set m := ∫ x, g x ∂μ with hm_def
  set Z := ∫ x, exp (W x) ∂μ with hZ_def
  have hZ : 0 < Z := integral_exp_pos hW
  rcases (integral_nonneg_of_ae hg).eq_or_lt with hm | hm
  · -- A function with zero mean vanishes a.e., and then both sides are `0`.
    have h0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg hgi).1 hm.symm
    have hint : ∫ x, W x * g x ∂μ = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [h0] with x hx; simp [hx])
    have hent : entropy μ g = 0 := by rw [entropy_congr_ae μ h0]; exact entropy_zero μ
    rw [hint, hent, hm_def, ← hm]
    simp
  -- The supporting line of `x log x` at `a = (m / Z) exp W` gives
  -- `W g ≤ g log g + (log Z - log m - 1) g + (m / Z) exp W`.
  have hpt : ∀ᵐ x ∂μ, W x * g x ≤
      (g x * log (g x) + (log Z - log m - 1) * g x) + m / Z * exp (W x) := by
    filter_upwards [hg] with x hx
    have ha : 0 < m / Z * exp (W x) := by positivity
    have h := mul_log_sub_mul_log_ge ha hx
    rw [log_mul (div_pos hm hZ).ne' (exp_pos _).ne', log_div hm.ne' hZ.ne', log_exp] at h
    linarith [h]
  have h1 : Integrable (fun x ↦ (log Z - log m - 1) * g x) μ := hgi.const_mul _
  have h2 : Integrable (fun x ↦ m / Z * exp (W x)) μ := hW.const_mul _
  have h12 : Integrable (fun x ↦ g x * log (g x) + (log Z - log m - 1) * g x) μ := hgl.add h1
  have hb : Integrable (fun x ↦
      (g x * log (g x) + (log Z - log m - 1) * g x) + m / Z * exp (W x)) μ := h12.add h2
  refine (integral_mono_ae hWg hb hpt).trans_eq ?_
  rw [integral_add h12 h2, integral_add hgl h1, integral_const_mul, integral_const_mul, ← hm_def,
    ← hZ_def, entropy_def, ← hm_def]
  field_simp
  ring

/-- For `0 ≤ x` and `ε ≤ 1`, raising `x` to at least `ε` inside the logarithm does not increase
`|x log x|`: below `ε`, `|log ε| ≤ |log x|`. -/
private theorem abs_mul_log_max_le {x ε : ℝ} (hx : 0 ≤ x) (hε : ε ≤ 1) :
    |x * log (max x ε)| ≤ |x * log x| := by
  rcases le_total ε x with hεx | hxε
  · rw [max_eq_left hεx]
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rw [max_eq_right hxε, abs_mul, abs_mul, abs_of_nonpos (log_nonpos (hx.le.trans hxε) hε),
    abs_of_nonpos (log_nonpos hx.le (hxε.trans hε))]
  exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hx hxε)) (abs_nonneg x)

/-- Truncating `g` from below at `ε ∈ (0, 1]` inside the logarithm keeps `g log g` integrable. -/
private theorem integrable_mul_log_max {μ : Measure α} {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g)
    (hgi : Integrable g μ) (hgl : Integrable (fun x ↦ g x * log (g x)) μ) {ε : ℝ}
    (hε : ε ≤ 1) :
    Integrable (fun x ↦ g x * log (max (g x) ε)) μ := by
  refine hgl.mono ?_ ?_
  · exact (hgi.aemeasurable.mul (hgi.aemeasurable.max aemeasurable_const).log).aestronglyMeasurable
  · filter_upwards [hg] with x hx
    simpa only [Real.norm_eq_abs] using abs_mul_log_max_le hx hε

/-- For truncation levels `εₙ ≤ 1` tending to `0`, the integrals of `g log (max g εₙ)` tend to the
integral of `g log g`, by dominated convergence with the bound `|g log g|`. -/
private theorem tendsto_integral_mul_log_max {μ : Measure α} {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g)
    (hgi : Integrable g μ) (hgl : Integrable (fun x ↦ g x * log (g x)) μ) {ε : ℕ → ℝ}
    (hε1 : ∀ n, ε n ≤ 1) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, g x * log (max (g x) (ε n)) ∂μ) atTop
      (𝓝 (∫ x, g x * log (g x) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x * log (g x)‖)
    (fun n ↦ (integrable_mul_log_max hg hgi hgl (hε1 n)).aestronglyMeasurable) hgl.norm
    (fun n ↦ ?_) ?_
  · filter_upwards [hg] with x hx
    simpa only [Real.norm_eq_abs] using abs_mul_log_max_le hx (hε1 n)
  · filter_upwards [hg] with x hx
    rcases hx.eq_or_lt with h0 | hpos
    · simp [← h0]
    -- Once `εₙ ≤ g x`, the truncation does nothing.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hε.eventually (ge_mem_nhds hpos)] with n hn
    rw [max_eq_left hn]

/-- For truncation levels `εₙ ≤ 1` tending to `0`, the integrals of `max g εₙ` tend to the
integral of `g`, for an a.e. nonnegative integrable `g` under a probability measure. -/
private theorem tendsto_integral_max {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg : 0 ≤ᵐ[μ] g) (hgi : Integrable g μ) {ε : ℕ → ℝ} (hε1 : ∀ n, ε n ≤ 1)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, max (g x) (ε n) ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ max (g x) 1)
    (fun n ↦ (hgi.sup (integrable_const _)).aestronglyMeasurable)
    (hgi.sup (integrable_const _)) (fun n ↦ ?_) ?_
  · filter_upwards [hg] with x hx
    rw [Pi.zero_apply] at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.trans (le_max_left _ _))]
    exact max_le_max le_rfl (hε1 n)
  · filter_upwards [hg] with x hx
    rw [Pi.zero_apply] at hx
    have h : Tendsto (fun n ↦ max (g x) (ε n)) atTop (𝓝 (max (g x) 0)) :=
      tendsto_const_nhds.max hε
    rwa [max_eq_left hx] at h

/-- **The duality formula for entropy.** For an a.e. nonnegative `g` with `g` and `g log g`
integrable under a probability measure, `Ent_μ(g)` is the least upper bound of `∫ U g dμ` over the
functions `U` with `exp U` integrable, `∫ exp U dμ = 1` and `U g` integrable. -/
theorem isLUB_entropy (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g)
    (hgi : Integrable g μ) (hgl : Integrable (fun x ↦ g x * log (g x)) μ) :
    IsLUB {r | ∃ U : α → ℝ, Integrable (fun x ↦ exp (U x)) μ ∧
        ∫ x, exp (U x) ∂μ = 1 ∧ Integrable (fun x ↦ U x * g x) μ ∧
          r = ∫ x, U x * g x ∂μ}
      (entropy μ g) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨U, hU, hU1, hUg, rfl⟩
    simpa [hU1] using integral_mul_le_entropy_add_mul_log_integral_exp μ hg hgi hgl hU hUg
  -- The functions `U_n = log (max g εₙ) - log ∫ max g εₙ`, with `εₙ = 1 / (n + 1)`, are
  -- admissible, and `∫ U_n g dμ` tends to `Ent_μ(g)`.
  set m := ∫ x, g x ∂μ with hm_def
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  set c : ℕ → ℝ := fun n ↦ ∫ x, max (g x) (ε n) ∂μ
  have hε (n : ℕ) : 0 < ε n := by positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by
    positivity)
  have hmax (n : ℕ) : Integrable (fun x ↦ max (g x) (ε n)) μ := hgi.sup (integrable_const _)
  have hc (n : ℕ) : 0 < c n := by
    refine (hε n).trans_le ?_
    calc ε n = ∫ _, ε n ∂μ := by simp
      _ ≤ c n := integral_mono (integrable_const _) (hmax n) fun x ↦ le_max_right _ _
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hL (n : ℕ) := integrable_mul_log_max hg hgi hgl (hε1 n)
  have hUg (n : ℕ) : Integrable (fun x ↦ (log (max (g x) (ε n)) - log (c n)) * g x) μ := by
    refine ((hL n).sub (hgi.const_mul (log (c n)))).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  have hint (n : ℕ) : ∫ x, (log (max (g x) (ε n)) - log (c n)) * g x ∂μ =
      ∫ x, g x * log (max (g x) (ε n)) ∂μ - log (c n) * m := by
    simp only [sub_mul, mul_comm (log (max _ _)) (g _)]
    rw [integral_sub (hL n) (hgi.const_mul _), integral_const_mul]
  have hexp (n : ℕ) (x : α) : exp (log (max (g x) (ε n)) - log (c n)) = max (g x) (ε n) / c n := by
    rw [exp_sub, exp_log ((hε n).trans_le (le_max_right _ _)), exp_log (hc n)]
  have hmem (n : ℕ) : ∫ x, (log (max (g x) (ε n)) - log (c n)) * g x ∂μ ≤ b := by
    refine hb ⟨fun x ↦ log (max (g x) (ε n)) - log (c n), ?_, ?_, hUg n, rfl⟩
    · simpa only [hexp] using (hmax n).div_const (c n)
    · simp only [hexp]
      rw [integral_div, div_self (hc n).ne']
  have hlog : Tendsto (fun n ↦ log (c n) * m) atTop (𝓝 (log m * m)) := by
    rcases (integral_nonneg_of_ae hg).eq_or_lt with hm | hm
    · rw [hm_def, ← hm]
      simp only [mul_zero]
      exact tendsto_const_nhds
    exact ((continuousAt_log hm.ne').tendsto.comp (tendsto_integral_max hg hgi hε1 hε0)).mul_const m
  have htend : Tendsto (fun n ↦ ∫ x, (log (max (g x) (ε n)) - log (c n)) * g x ∂μ) atTop
      (𝓝 (entropy μ g)) := by
    simp only [hint]
    rw [entropy_def, ← hm_def, mul_comm m]
    exact (tendsto_integral_mul_log_max hg hgi hgl hε1 hε0).sub hlog
  exact le_of_tendsto' htend hmem

/-- **The variational formula for entropy.** For an a.e. nonnegative `g` with `g` and `g log g`
integrable under a probability measure, and every constant `u > 0`,
`Ent_μ(g) ≤ ∫ (g (log g - log u) - (g - u)) dμ`, the integral of the Bregman divergence of
`x log x` from `u` to `g`. At `u = ∫ g dμ > 0` the right side is `Ent_μ(g)`. -/
theorem entropy_le_integral_mul_log_sub (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg : 0 ≤ᵐ[μ] g) (hgi : Integrable g μ) (hgl : Integrable (fun x ↦ g x * log (g x)) μ)
    {u : ℝ} (hu : 0 < u) :
    entropy μ g ≤ ∫ x, (g x * (log (g x) - log u) - (g x - u)) ∂μ := by
  have hfun : (fun x ↦ g x * (log (g x) - log u) - (g x - u)) =
      fun x ↦ g x * log (g x) - (log u + 1) * g x + u := by
    ext x
    ring
  have h1 : Integrable (fun x ↦ (log u + 1) * g x) μ := hgi.const_mul _
  have h2 : Integrable (fun x ↦ g x * log (g x) - (log u + 1) * g x) μ := hgl.sub h1
  rw [hfun, integral_add h2 (integrable_const u), integral_sub hgl h1, integral_const_mul,
    integral_const, probReal_univ, one_smul, entropy_def]
  -- The supporting line of `x log x` at `u`, evaluated at the mean.
  have h := mul_log_sub_mul_log_ge hu (integral_nonneg_of_ae hg)
  linarith [h]

end MeasureTheory.Measure
