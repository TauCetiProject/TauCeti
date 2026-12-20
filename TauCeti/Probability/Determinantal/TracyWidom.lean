/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Kernel
public import TauCeti.Probability.Determinantal.Kernel.Fredholm
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The Tracy–Widom distribution function `F₂`

The GUE Tracy–Widom distribution function is the Fredholm determinant `F₂(s) = det(I - K_Ai)` of
the Airy kernel `TauCeti.airyKernel`, `K_Ai(x, y) = ∫₀^∞ Ai(x + t) Ai(y + t) dt`, on `L²(s, ∞)`.
It is defined here as Fredholm's series
`F₂(s) = ∑ₙ (-1)ⁿ / n! ∫_{(s, ∞)ⁿ} det [K_Ai(xᵢ, xⱼ)] dx` (`TauCeti.tracyWidomTwo`). By the
theorem of Tracy and Widom (Anderson–Guionnet–Zeitouni, Theorem 3.1.4), it is the limit of the
distribution functions of the rescaled largest eigenvalue `n^(2/3) (λ_max - 2)` of the GUE, which
are the Fredholm determinants on `L²(s, ∞)` of the rescaled Hermite kernels
(`TauCeti.Probability.measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_eq_fredholmDet`).
That limit theorem, and with it the monotonicity of `F₂` and its limit `0` at `-∞`, are not
proved here.

The half-line `(s, ∞)` has infinite Lebesgue measure, so the convergence and continuity results
for bounded kernels and finite measures of `TauCeti.Probability.Determinantal.Kernel.Fredholm` do
not apply to the Airy kernel directly. Instead, the Airy kernel decays like `e^{-x-y}` on every
quadrant `x, y ≥ t` (`TauCeti.exists_abs_airyKernel_le`). A weighted bound
`‖K(x, y)‖ ≤ c w(x) w(y)` with `∫ w² < ∞` gives the convergence of Fredholm's series
(`TauCeti.hasSum_fredholmDet_of_norm_le_mul`) and dominated convergence
(`TauCeti.tendsto_fredholmDet_of_norm_le_mul`). With `w(x) = e^{-x}` this gives:

* the diagonal `K_Ai(x, x)` is integrable on `(s, ∞)`, so the Airy kernel has finite trace there
  (`TauCeti.integrableOn_airyKernel_self_Ioi`);
* the series defining `F₂(s)` converges (`TauCeti.hasSum_tracyWidomTwo`);
* `F₂` is continuous (`TauCeti.continuous_tracyWidomTwo`). For `t ≤ s`, `F₂(s)` is the Fredholm
  determinant on `(t, ∞)` of the cut-off kernel `1_{(s, ∞)}(x) K_Ai(x, y) 1_{(s, ∞)}(y)`
  (`TauCeti.fredholmDet_restrict_eq_indicator`). As `s → s₀`, the cut-off kernels converge
  except on the null set where `x = s₀` or `y = s₀`;
* `F₂(s) → 1` as `s → ∞` (`TauCeti.tendsto_tracyWidomTwo_atTop`), since the cut-off kernels then
  tend to `0` pointwise and `det(I - 0) = 1`.

## Main definitions

* `TauCeti.tracyWidomTwo s`: the Tracy–Widom distribution function `F₂(s) = det(I - K_Ai)` on
  `L²(s, ∞)`.

## Main results

* `TauCeti.hasSum_tracyWidomTwo`: convergence of Fredholm's series for `F₂(s)`.
* `TauCeti.continuous_tracyWidomTwo`: `F₂` is continuous.
* `TauCeti.tendsto_tracyWidomTwo_atTop`: `F₂(s) → 1` as `s → ∞`.

## References

* C. A. Tracy and H. Widom, *Level-spacing distributions and the Airy kernel*, Comm. Math. Phys.
  159 (1994), 151–174.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, (3.1.6), Theorem 3.1.4 and §3.4.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Real Function
open scoped ENNReal NNReal

namespace TauCeti

/-- The **GUE Tracy–Widom distribution function** `F₂(s) = det(I - K_Ai)` on `L²(s, ∞)`:
Fredholm's series `∑ₙ (-1)ⁿ / n! ∫_{(s, ∞)ⁿ} det [K_Ai(xᵢ, xⱼ)] dx` of the Airy kernel
(Anderson–Guionnet–Zeitouni, (3.1.6) and Theorem 3.1.4). The series converges
(`TauCeti.hasSum_tracyWidomTwo`). -/
def tracyWidomTwo (s : ℝ) : ℝ := fredholmDet airyKernel (volume.restrict (Ioi s))

theorem tracyWidomTwo_def (s : ℝ) :
    tracyWidomTwo s = fredholmDet airyKernel (volume.restrict (Ioi s)) :=
  (rfl)

/-- The weight `e^{-x}` dominating the Airy kernel. -/
private def airyWeight (x : ℝ) : ℝ≥0 := (exp (-x)).toNNReal

private theorem coe_airyWeight (x : ℝ) : (airyWeight x : ℝ) = exp (-x) :=
  Real.coe_toNNReal _ (exp_pos _).le

private theorem measurable_airyWeight : Measurable airyWeight :=
  (measurable_exp.comp measurable_neg).real_toNNReal

private theorem lintegral_airyWeight_sq_ne_top (t : ℝ) :
    ∫⁻ x, (airyWeight x : ℝ≥0∞) ^ 2 ∂volume.restrict (Ioi t) ≠ ∞ := by
  have h (x : ℝ) : (airyWeight x : ℝ≥0∞) ^ 2 = ENNReal.ofReal (exp (-2 * x)) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_airyWeight, ← ENNReal.ofReal_pow (exp_pos _).le,
      ← exp_natCast_mul]
    congr 2
    push_cast
    ring
  simp_rw [h]
  exact (exp_neg_integrableOn_Ioi t two_pos).lintegral_lt_top.ne

/-- On a quadrant `x, y > t` the Airy kernel is dominated by `C e^{-x} e^{-y}`. -/
private theorem exists_norm_airyKernel_le_mul (t : ℝ) :
    ∃ C, ∀ x ∈ Ioi t, ∀ y ∈ Ioi t, ‖airyKernel x y‖ ≤ C * airyWeight x * airyWeight y := by
  obtain ⟨C, hC⟩ := exists_abs_airyKernel_le t
  refine ⟨C, fun x hx y hy ↦ ?_⟩
  have h := hC x y (le_of_lt hx) (le_of_lt hy)
  rw [sub_eq_add_neg, exp_add, ← mul_assoc] at h
  rwa [Real.norm_eq_abs, coe_airyWeight, coe_airyWeight]

/-- **Convergence of Fredholm's series for `F₂`**: the series
`∑ₙ (-1)ⁿ / n! ∫_{(s, ∞)ⁿ} det [K_Ai(xᵢ, xⱼ)] dx` converges to `F₂(s)`. -/
theorem hasSum_tracyWidomTwo (s : ℝ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / n.factorial *
      ∫ x in univ.pi fun _ : Fin n ↦ Ioi s, ((Matrix.of airyKernel).submatrix x x).det
        ∂(Measure.pi fun _ ↦ volume))
      (tracyWidomTwo s) := by
  obtain ⟨C, hC⟩ := exists_norm_airyKernel_le_mul s
  rw [tracyWidomTwo_def]
  simpa only [Measure.restrict_pi_pi] using hasSum_fredholmDet_of_norm_le_mul
    measurable_airyWeight.aemeasurable (lintegral_airyWeight_sq_ne_top s)
    (ae_restrict_mem measurableSet_Ioi) hC

/-- The Airy kernel cut off by `1_{(s, ∞)}` in both variables. -/
private def airyKernelCut (s x y : ℝ) : ℝ :=
  (Ioi s).indicator 1 x * airyKernel x y * (Ioi s).indicator 1 y

/-- For `t ≤ s`, `F₂(s)` is the Fredholm determinant on `(t, ∞)` of the cut-off Airy kernel. -/
private theorem tracyWidomTwo_eq_fredholmDet_airyKernelCut {t s : ℝ} (h : t ≤ s) :
    tracyWidomTwo s = fredholmDet (airyKernelCut s) (volume.restrict (Ioi t)) := by
  rw [tracyWidomTwo, ← inter_eq_left.2 (Ioi_subset_Ioi h),
    ← Measure.restrict_restrict measurableSet_Ioi,
    fredholmDet_restrict_eq_indicator _ measurableSet_Ioi]
  -- The kernel on the left is `airyKernelCut s` unfolded.
  rfl

private theorem measurable_airyKernelCut (s : ℝ) : Measurable (uncurry (airyKernelCut s)) :=
  (((measurable_one.indicator measurableSet_Ioi).comp measurable_fst).mul
    continuous_airyKernel.measurable).mul
    ((measurable_one.indicator measurableSet_Ioi).comp measurable_snd)

private theorem norm_airyKernelCut_le (s x y : ℝ) : ‖airyKernelCut s x y‖ ≤ ‖airyKernel x y‖ := by
  rw [airyKernelCut]
  exact norm_indicator_mul_mul_indicator_le airyKernel (Ioi s) x y

/-- Away from `s₀`, the indicator of `(s, ∞)` at `x` is eventually constant as `s → s₀`. -/
private theorem eventually_indicator_Ioi_eq {s₀ x : ℝ} (hx : x ≠ s₀) :
    ∀ᶠ s in 𝓝 s₀, (Ioi s).indicator (1 : ℝ → ℝ) x = (Ioi s₀).indicator 1 x := by
  rcases hx.lt_or_gt with hx | hx
  · filter_upwards [Ioi_mem_nhds hx] with s hs
    rw [indicator_of_notMem (notMem_Ioi.2 (mem_Ioi.1 hs).le),
      indicator_of_notMem (notMem_Ioi.2 hx.le)]
  · filter_upwards [Iio_mem_nhds hx] with s hs
    rw [indicator_of_mem (mem_Ioi.2 hs), indicator_of_mem (mem_Ioi.2 hx)]

/-- **Continuity of the Tracy–Widom distribution function** `F₂`. -/
theorem continuous_tracyWidomTwo : Continuous tracyWidomTwo := by
  refine continuous_iff_continuousAt.2 fun s₀ ↦ ?_
  have ht : s₀ - 1 < s₀ := by linarith
  obtain ⟨C, hC⟩ := exists_norm_airyKernel_le_mul (s₀ - 1)
  -- The cut-off kernels converge off the null set where a coordinate is `s₀`.
  have hs : ∀ᵐ x ∂volume.restrict (Ioi (s₀ - 1)), x ∈ Ioi (s₀ - 1) \ {s₀} :=
    ((ae_restrict_mem measurableSet_Ioi).and (ae_restrict_of_ae (volume.ae_ne s₀))).mono
      fun x hx ↦ ⟨hx.1, hx.2⟩
  have hlim : ∀ x ∈ Ioi (s₀ - 1) \ {s₀}, ∀ y ∈ Ioi (s₀ - 1) \ {s₀},
      Tendsto (fun s ↦ airyKernelCut s x y) (𝓝 s₀) (𝓝 (airyKernelCut s₀ x y)) := by
    intro x hx y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_indicator_Ioi_eq hx.2, eventually_indicator_Ioi_eq hy.2]
      with s h1 h2
    simp only [airyKernelCut, h1, h2]
  have h := tendsto_fredholmDet_of_norm_le_mul measurable_airyWeight
    (lintegral_airyWeight_sq_ne_top _) hs
    (Eventually.of_forall fun s ↦ measurable_airyKernelCut s)
    (Eventually.of_forall fun s x hx y hy ↦ (norm_airyKernelCut_le s x y).trans (hC x hx.1 y hy.1))
    hlim
  rw [ContinuousAt, tracyWidomTwo_eq_fredholmDet_airyKernelCut ht.le]
  exact h.congr' ((eventually_gt_nhds ht).mono fun s hs ↦
    (tracyWidomTwo_eq_fredholmDet_airyKernelCut (le_of_lt hs)).symm)

/-- **The Tracy–Widom distribution function tends to `1` at `+∞`**: `F₂(s) → 1` as `s → ∞`. -/
theorem tendsto_tracyWidomTwo_atTop : Tendsto tracyWidomTwo atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := exists_norm_airyKernel_le_mul 0
  -- For `s ≥ x`, the cut-off kernel vanishes at `(x, y)`.
  have hlim : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      Tendsto (fun s ↦ airyKernelCut s x y) atTop (𝓝 ((0 : ℝ → ℝ → ℝ) x y)) := by
    intro x _ y _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop x] with s hs
    rw [airyKernelCut, indicator_of_notMem (notMem_Ioi.2 hs), zero_mul, zero_mul, Pi.zero_apply,
      Pi.zero_apply]
  have h := tendsto_fredholmDet_of_norm_le_mul measurable_airyWeight
    (lintegral_airyWeight_sq_ne_top 0) (ae_restrict_mem measurableSet_Ioi)
    (Eventually.of_forall fun s ↦ measurable_airyKernelCut s)
    (Eventually.of_forall fun s x hx y hy ↦ (norm_airyKernelCut_le s x y).trans (hC x hx y hy))
    hlim
  rw [fredholmDet_zero] at h
  exact h.congr' ((eventually_ge_atTop 0).mono fun s hs ↦
    (tracyWidomTwo_eq_fredholmDet_airyKernelCut hs).symm)

end TauCeti
