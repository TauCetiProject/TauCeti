/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Reproducing
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Scheffe

/-!
# Density of the `L¹` entire functions in the Gaussian `L²` space of entire functions

Write `N = Fintype.card ι`, `|w|² = ∑ i, ‖w i‖²` on `ι → ℂ`, and let `μ = π^(-N) dw` be Lebesgue
measure divided by `π^N`. Let `ℬ` be the space of entire functions `F` on `ι → ℂ` with
`‖F‖²_ℬ = ∫ |F(w)|² exp (-|w|²) dμ < ∞`, and `ℬ¹ ⊆ ℬ` the space of those with
`‖F‖₁ = ∫ |F(w)| exp (-|w|²/2) dμ < ∞`. This file shows that `ℬ¹` is dense in `ℬ`: the dilations
`F_r = F (r • ·)` with `|r| < 1` lie in `ℬ¹`, and `‖F - F_r‖_ℬ → 0` as `r → 1` from below.

For the first statement, `|F(r z)| exp (-|z|²/2) = a b` with
`a = |F(r z)| exp (-r²|z|²/2)`, whose square is integrable after the substitution `w = r • z`,
and the Gaussian `b = exp (-(1 - r²)|z|²/2)`; both lie in `L²`, so their product is integrable
(`MeasureTheory.MemLp.integrable_mul`). For the second, `|F - F_r|² exp (-|z|²)` is bounded
by `2 (|F|² + |F_r|²) exp (-|z|²)`, and
`∫ |F_r(z)|² exp (-|z|²) dμ = |r|^(-2N) ∫ |F(w)|² exp (-|w|²/r²) dμ`, which tends to `‖F‖²_ℬ` by
dominated convergence. Dominated convergence with these moving bounds
(`MeasureTheory.tendsto_integral_norm_of_norm_le_of_tendsto_integral`, a consequence of
Scheffé's lemma) concludes. The inclusion
`ℬ¹ ⊆ ℬ` with `‖F‖_ℬ ≤ ‖F‖₁` is `TauCeti.integral_norm_sq_mul_exp_neg_sum_norm_sq_le`, and the
Gaussian integrability used here is `TauCeti.integrable_exp_neg_mul_sum_norm_sq`.

The statements below about dilations hold for any `F` with `|F|² exp (-|w|²)` integrable (and
continuous, for the convergence); only the density theorem asks `F` to be entire.

## Main results

* `TauCeti.integrable_norm_comp_smul_sq_mul_exp_neg_sum_norm_sq`: for `F` with
  `|F|² exp (-|w|²)` integrable and `|s| ≤ 1`, so is `|F(s • w)|² exp (-|w|²)`.
* `TauCeti.integrable_norm_comp_smul_mul_exp_neg_sum_norm_sq_div_two`: for such `F` and
  `|r| < 1`, the function `|F(r • w)| exp (-|w|²/2)` is integrable.
* `TauCeti.tendsto_integral_norm_comp_smul_sq_mul_exp`: for such `F`,
  `∫ |F(s • z)|² exp (-|z|²) dz → ∫ |F(w)|² exp (-|w|²) dw` as `s → 1` from below.
* `TauCeti.tendsto_integral_norm_sub_comp_smul_sq_mul_exp`: for such `F` that is moreover
  continuous, `∫ |F(z) - F(r • z)|² exp (-|z|²) d(c • volume) → 0` as `r → 1` from below.
* `TauCeti.exists_integrable_norm_mul_exp_and_integral_norm_sub_sq_lt`: density of `ℬ¹` in `ℬ`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- Dilation scales the norm square: `|s • z|² = s² |z|²`, where `|z|² = ∑ i, ‖z i‖²`. -/
private theorem sum_norm_smul_sq (s : ℝ) (z : ι → ℂ) :
    ∑ i, ‖(s • z) i‖ ^ 2 = s ^ 2 * ∑ i, ‖z i‖ ^ 2 := by
  simp [mul_pow, Finset.mul_sum]

/-- After the substitution `w = r • z`, the weight `exp (-|w|²)` becomes `exp (-r² |z|²)`. -/
private theorem integrable_norm_comp_smul_sq_mul_exp {F : (ι → ℂ) → ℂ}
    (h2 : Integrable fun w ↦ ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)) {r : ℝ} (hr : r ≠ 0) :
    Integrable fun z ↦ ‖F (r • z)‖ ^ 2 * Real.exp (-(r ^ 2 * ∑ i, ‖z i‖ ^ 2)) :=
  (h2.comp_smul hr).congr (.of_forall fun z ↦ by simp only [sum_norm_smul_sq])

/-- **Dilations have finite Gaussian-weighted `L¹` norm.** Let `F` be a function on `ι → ℂ` with
`|F(w)|² exp (-|w|²)` integrable, where `|w|² = ∑ i, ‖w i‖²`. Then for `|r| < 1` the function
`|F(r • z)| exp (-|z|²/2)` is integrable. -/
theorem integrable_norm_comp_smul_mul_exp_neg_sum_norm_sq_div_two {F : (ι → ℂ) → ℂ}
    (h2 : Integrable fun w ↦ ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2))
    {r : ℝ} (hr : |r| < 1) :
    Integrable fun z ↦ ‖F (r • z)‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simpa [neg_div, div_eq_inv_mul] using
      (integrable_exp_neg_mul_sum_norm_sq (ι := ι) (c := 2⁻¹) (by norm_num)).const_mul ‖F 0‖
  have hs : 0 < 1 - r ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
  have hi := integrable_norm_comp_smul_sq_mul_exp h2 hr0
  -- `|F(r z)|` is the square root of `|F(r z)|² exp (-r²|z|²) exp (r²|z|²)`, so is measurable.
  have hm : AEStronglyMeasurable fun z ↦ ‖F (r • z)‖ := by
    have h := (hi.aemeasurable.mul (by fun_prop : Measurable fun z : ι → ℂ ↦
      Real.exp (r ^ 2 * ∑ i, ‖z i‖ ^ 2)).aemeasurable).sqrt
    refine (h.congr (.of_forall fun z ↦ ?_)).aestronglyMeasurable
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← Real.exp_add]
    simp
  have hhalf (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add, add_halves]
  -- `|F(r z)| exp (-|z|²/2) = a b` with `a = |F(r z)| exp (-r²|z|²/2)`, `b = exp (-(1-r²)|z|²/2)`,
  -- and both `a` and `b` are square integrable.
  have ha : MemLp (fun z ↦ ‖F (r • z)‖ * Real.exp (-(r ^ 2 * ∑ i, ‖z i‖ ^ 2) / 2)) 2 :=
    (memLp_two_iff_integrable_sq (hm.mul (by fun_prop : Continuous fun z : ι → ℂ ↦
      Real.exp (-(r ^ 2 * ∑ i, ‖z i‖ ^ 2) / 2)).aestronglyMeasurable)).2
      (hi.congr (.of_forall fun z ↦ by simp only [Pi.mul_apply, mul_pow, hhalf]))
  have hb : MemLp (fun z : ι → ℂ ↦ Real.exp (-((1 - r ^ 2) * ∑ i, ‖z i‖ ^ 2) / 2)) 2 :=
    (memLp_two_iff_integrable_sq (by fun_prop : Continuous fun z : ι → ℂ ↦
      Real.exp (-((1 - r ^ 2) * ∑ i, ‖z i‖ ^ 2) / 2)).aestronglyMeasurable).2
      ((integrable_exp_neg_mul_sum_norm_sq hs).congr (.of_forall fun z ↦ by simp only [hhalf]))
  refine (ha.integrable_mul hb).congr (.of_forall fun z ↦ ?_)
  simp only [Pi.mul_apply]
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- **The weighted `L²` norms of the dilations converge.** Let `F` be a function on `ι → ℂ` with
`|F(w)|² exp (-|w|²)` integrable, where `|w|² = ∑ i, ‖w i‖²`. Then
`∫ |F(s • z)|² exp (-|z|²) dz` tends to `∫ |F(w)|² exp (-|w|²) dw` as `s → 1` from below. -/
theorem tendsto_integral_norm_comp_smul_sq_mul_exp {F : (ι → ℂ) → ℂ}
    (h2 : Integrable fun w ↦ ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)) :
    Tendsto (fun s : ℝ ↦ ∫ z, ‖F (s • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) (𝓝[<] 1)
      (𝓝 (∫ w, ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2))) := by
  have h01 : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
  -- After `w = s • z`, the integrand is `|F(w)|² exp (-|w|²)` times `exp (|w|² - |w|²/s²)`.
  have hcov (s : ℝ) (hs : s ≠ 0) : ∫ z, ‖F (s • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) =
      |(s ^ Module.finrank ℝ (ι → ℂ))⁻¹| • ∫ w, Real.exp (∑ i, ‖w i‖ ^ 2 -
        (∑ i, ‖w i‖ ^ 2) / s ^ 2) • (‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)) := by
    rw [← Measure.integral_comp_smul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [sum_norm_smul_sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hs), smul_eq_mul,
      mul_left_comm, ← Real.exp_add]
    ring_nf
  -- The multipliers `exp (|w|² - |w|²/s²)` lie in `(0, 1]` for `0 < s < 1` and tend to `1`.
  have hlim : Tendsto (fun s : ℝ ↦ ∫ w, Real.exp (∑ i, ‖w i‖ ^ 2 - (∑ i, ‖w i‖ ^ 2) / s ^ 2) •
      (‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2))) (𝓝[<] 1)
      (𝓝 (∫ w, (1 : ℝ) • (‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)))) := by
    refine tendsto_integral_smul_of_tendsto_ae (K := 1) h2 (.of_forall fun s ↦
      (by fun_prop : Continuous fun w : ι → ℂ ↦
        Real.exp (∑ i, ‖w i‖ ^ 2 - (∑ i, ‖w i‖ ^ 2) / s ^ 2)).aestronglyMeasurable)
      (eventually_of_mem h01 fun s hs ↦ .of_forall fun w ↦ ?_) (.of_forall fun w ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, sub_nonpos]
      exact le_div_self (by positivity) (by have := hs.1; positivity)
        (pow_le_one₀ hs.1.le hs.2.le)
    · have h : ContinuousAt (fun s : ℝ ↦
          Real.exp (∑ i, ‖w i‖ ^ 2 - (∑ i, ‖w i‖ ^ 2) / s ^ 2)) 1 := by
        fun_prop (disch := norm_num)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun s : ℝ ↦ |(s ^ Module.finrank ℝ (ι → ℂ))⁻¹|) (𝓝[<] 1) (𝓝 1) := by
    have h : ContinuousAt (fun s : ℝ ↦ |(s ^ Module.finrank ℝ (ι → ℂ))⁻¹|) 1 := by
      fun_prop (disch := norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  simpa using (hpow.smul hlim).congr' (eventually_of_mem h01 fun s hs ↦ (hcov s hs.1.ne').symm)

/-- **Dilations keep the Gaussian-weighted `L²` integrability.** Let `F` be a function on
`ι → ℂ` with `|F(w)|² exp (-|w|²)` integrable, where `|w|² = ∑ i, ‖w i‖²`. Then for `|s| ≤ 1`
the function `|F(s • z)|² exp (-|z|²)` is integrable. -/
theorem integrable_norm_comp_smul_sq_mul_exp_neg_sum_norm_sq {F : (ι → ℂ) → ℂ}
    (h2 : Integrable fun w ↦ ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)) {s : ℝ} (hs : |s| ≤ 1) :
    Integrable fun z ↦ ‖F (s • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simpa using (integrable_exp_neg_mul_sum_norm_sq (ι := ι) one_pos).const_mul (‖F 0‖ ^ 2)
  -- The integrand is `|F(s z)|² exp (-s²|z|²)` times `exp ((s² - 1)|z|²) ≤ 1`.
  refine ((integrable_norm_comp_smul_sq_mul_exp h2 hs0).mul_bdd (c := 1)
    (by fun_prop : Continuous fun z : ι → ℂ ↦
      Real.exp ((s ^ 2 - 1) * ∑ i, ‖z i‖ ^ 2)).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)).congr (.of_forall fun z ↦ ?_)
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_nonneg s, sq_abs s]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · dsimp only
    rw [mul_assoc, ← Real.exp_add]
    ring_nf

/-- The weighted difference `|F(z) - F(s • z)|² exp (-|z|²)` is at most
`2 |F(z)|² exp (-|z|²) + 2 |F(s • z)|² exp (-|z|²)`. -/
private theorem norm_norm_sub_comp_smul_sq_mul_exp_le (F : (ι → ℂ) → ℂ) (s : ℝ) (z : ι → ℂ) :
    ‖‖F z - F (s • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)‖ ≤
      2 * (‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) +
        2 * (‖F (s • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) := by
  have hsq := norm_sub_sq_le_two_mul (F z) (F (s • z)) 0
  rw [sub_zero, sub_zero] at hsq
  rw [Real.norm_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-∑ i, ‖z i‖ ^ 2)).le]

/-- The convergence of the dilations in the Gaussian-weighted `L²` norm, for Lebesgue measure. -/
private theorem tendsto_integral_norm_sub_comp_smul_sq_mul_exp_volume {F : (ι → ℂ) → ℂ}
    (hF : Continuous F) (h2 : Integrable fun w ↦ ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)) :
    Tendsto (fun r : ℝ ↦ ∫ z, ‖F z - F (r • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) (𝓝[<] 1)
      (𝓝 0) := by
  have hV : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      Integrable fun z ↦ ‖F (r • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) :=
    eventually_of_mem (Ioo_mem_nhdsLT one_pos) fun r hr ↦
      integrable_norm_comp_smul_sq_mul_exp_neg_sum_norm_sq h2
        (abs_le.2 ⟨by linarith [hr.1], hr.2.le⟩)
  have hlim (z : ι → ℂ) : Tendsto (fun r : ℝ ↦ F (r • z)) (𝓝[<] 1) (𝓝 (F z)) :=
    ((hF.comp (continuous_id.smul continuous_const)).tendsto' 1 (F z) (by simp)).mono_left
      nhdsWithin_le_nhds
  -- The bounds `2 |F|² e + 2 |F(r ·)|² e` have converging integrals.
  have hint : Tendsto (fun r : ℝ ↦ ∫ z, 2 * (‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) +
      2 * (‖F (r • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2))) (𝓝[<] 1)
      (𝓝 (∫ z, 2 * (‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) +
        2 * (‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)))) := by
    rw [integral_add (h2.const_mul 2) (h2.const_mul 2), integral_const_mul]
    refine (((tendsto_integral_norm_comp_smul_sq_mul_exp h2).const_mul 2).const_add _).congr'
      (hV.mono fun r hr ↦ ?_)
    dsimp only
    rw [integral_add (h2.const_mul 2) (hr.const_mul 2), integral_const_mul, integral_const_mul]
  simpa only [norm_mul, norm_pow, Real.norm_eq_abs, Real.abs_exp, abs_norm] using
    tendsto_integral_norm_of_norm_le_of_tendsto_integral
      (f := fun r z ↦ ‖F z - F (r • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2))
      (.of_forall fun r ↦ (by have := hF; fun_prop : Continuous _).aestronglyMeasurable)
      (hV.mono fun r hr ↦ (h2.const_mul 2).add (hr.const_mul 2))
      ((h2.const_mul 2).add (h2.const_mul 2))
      (.of_forall fun r ↦ .of_forall (norm_norm_sub_comp_smul_sq_mul_exp_le F r))
      (.of_forall fun z ↦ by
        simpa using (((tendsto_const_nhds (x := F z)).sub (hlim z)).norm.pow 2).mul_const
          (Real.exp (-∑ i, ‖z i‖ ^ 2)))
      (.of_forall fun z ↦ (((hlim z).norm.pow 2).mul_const _ |>.const_mul 2).const_add _) hint

/-- **Dilations converge in the Gaussian-weighted `L²` norm.** Let `F` be continuous on `ι → ℂ`
with `|F(w)|² exp (-|w|²)` integrable, where `|w|² = ∑ i, ‖w i‖²`. Then for every constant
`c : ℝ≥0∞`, `∫ |F(z) - F(r • z)|² exp (-|z|²) d(c • volume) → 0` as `r → 1` from below. -/
theorem tendsto_integral_norm_sub_comp_smul_sq_mul_exp {F : (ι → ℂ) → ℂ}
    (hF : Continuous F) (h2 : Integrable fun w ↦ ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2))
    (c : ℝ≥0∞) :
    Tendsto (fun r : ℝ ↦ ∫ z, ‖F z - F (r • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)
      ∂(c • volume)) (𝓝[<] 1) (𝓝 0) := by
  simp only [integral_smul_measure]
  simpa using (tendsto_integral_norm_sub_comp_smul_sq_mul_exp_volume hF h2).const_smul c.toReal

/-- **Entire functions with finite Gaussian-weighted `L¹` norm are dense.** Let `F` be an entire
function on `ι → ℂ` with `|F(w)|² exp (-|w|²)` integrable, where `|w|² = ∑ i, ‖w i‖²`. For every
`ε > 0` there is an entire function `G` with `∫ |G(w)| exp (-|w|²/2) dw < ∞`,
`|F(w) - G(w)|² exp (-|w|²)` integrable and `∫ |F(w) - G(w)|² exp (-|w|²) dμ < ε`, for the
measure `μ = π^(-N) dw` with `N = Fintype.card ι`. One can take `G = F (r • ·)` with `r < 1`
close to `1`. -/
theorem exists_integrable_norm_mul_exp_and_integral_norm_sub_sq_lt {F : (ι → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (h2 : Integrable fun w ↦ ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : (ι → ℂ) → ℂ, Differentiable ℂ G ∧
      Integrable (fun w ↦ ‖G w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)) ∧
      Integrable (fun w ↦ ‖F w - G w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)) ∧
      ∫ w, ‖F w - G w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)
        ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume) < ε := by
  obtain ⟨r, hr, hr01⟩ := (((tendsto_integral_norm_sub_comp_smul_sq_mul_exp hF.continuous
    h2 _).eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsLT one_pos)).exists
  have hr1 : |r| < 1 := abs_lt.2 ⟨by linarith [hr01.1], hr01.2⟩
  refine ⟨fun z ↦ F (r • z), hF.comp (differentiable_id.const_smul r),
    integrable_norm_comp_smul_mul_exp_neg_sum_norm_sq_div_two h2 hr1, ?_, hr⟩
  -- `|F - F_r|² ≤ 2 |F|² + 2 |F_r|²`, and both are Gaussian-weighted `L²` integrable.
  have := hF.continuous
  refine ((h2.const_mul 2).add ((integrable_norm_comp_smul_sq_mul_exp_neg_sum_norm_sq h2
    hr1.le).const_mul 2)).mono' (by fun_prop)
    (.of_forall (norm_norm_sub_comp_smul_sq_mul_exp_le F r))

end TauCeti
