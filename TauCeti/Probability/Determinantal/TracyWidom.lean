/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Kernel
public import TauCeti.Probability.Determinantal.Kernel.Fredholm
import TauCeti.MeasureTheory.Integral.Exp.TailL2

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
That limit theorem, and with it the monotonicity of `F₂` and its limit `0` at `-∞`, are proved in
`TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.TracyWidom`.

The half-line `(s, ∞)` has infinite Lebesgue measure, so the convergence and continuity results
for bounded kernels and finite measures of `TauCeti.Probability.Determinantal.Kernel.Fredholm` do
not apply to the Airy kernel directly. Instead, the Airy kernel decays like `e^{-x-y}` on every
quadrant `x, y ≥ t` (`TauCeti.exists_abs_airyKernel_le`). A weighted bound
`‖K(x, y)‖ ≤ c w(x) w(y)` with `∫ w² < ∞` gives the convergence of Fredholm's series
(`TauCeti.hasSum_fredholmDet_of_norm_le_mul`) and the continuity of the Fredholm determinant in
the domain (`TauCeti.tendsto_fredholmDet_restrict_of_norm_le_mul`). With `w(x) = e^{-x}`, which is
square-integrable on every half-line (`TauCeti.lintegral_Ioi_toNNReal_exp_neg_mul_sq_ne_top`),
this gives:

* the diagonal `K_Ai(x, x)` is integrable on `(s, ∞)`, so the Airy kernel has finite trace there
  (`TauCeti.integrableOn_airyKernel_self_Ioi`);
* the series defining `F₂(s)` converges (`TauCeti.hasSum_tracyWidomTwo`);
* `F₂` is continuous (`TauCeti.continuous_tracyWidomTwo`). For `t ≤ s`, `F₂(s)` is the Fredholm
  determinant of the Airy kernel on `(s, ∞)` with respect to Lebesgue measure on `(t, ∞)`, and as
  `s → s₀` membership in `(s, ∞)` is eventually constant off the null set `{s₀}`;
* `F₂(s) → 1` as `s → ∞` (`TauCeti.tendsto_tracyWidomTwo_atTop`), since the half-lines `(s, ∞)`
  then shrink to `∅` and `det(I - K) = 1` for the zero measure.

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

/-- On a quadrant `x, y > t` the Airy kernel is dominated by `C e^{-x} e^{-y}`. -/
private theorem exists_norm_airyKernel_le_mul (t : ℝ) :
    ∃ C, ∀ x ∈ Ioi t, ∀ y ∈ Ioi t,
      ‖airyKernel x y‖ ≤ C * (exp (-x)).toNNReal * (exp (-y)).toNNReal := by
  obtain ⟨C, hC⟩ := exists_abs_airyKernel_le t
  refine ⟨C, fun x hx y hy ↦ ?_⟩
  have h := hC x y (le_of_lt hx) (le_of_lt hy)
  rw [sub_eq_add_neg, exp_add, ← mul_assoc] at h
  rwa [Real.norm_eq_abs, Real.coe_toNNReal _ (exp_pos _).le, Real.coe_toNNReal _ (exp_pos _).le]

/-- **Convergence of Fredholm's series for `F₂`**: the series
`∑ₙ (-1)ⁿ / n! ∫_{(s, ∞)ⁿ} det [K_Ai(xᵢ, xⱼ)] dx` converges to `F₂(s)`. -/
theorem hasSum_tracyWidomTwo (s : ℝ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / n.factorial *
      ∫ x in univ.pi fun _ : Fin n ↦ Ioi s, ((Matrix.of airyKernel).submatrix x x).det
        ∂(Measure.pi fun _ ↦ volume))
      (tracyWidomTwo s) := by
  obtain ⟨C, hC⟩ := exists_norm_airyKernel_le_mul s
  rw [tracyWidomTwo_def]
  simpa only [Measure.restrict_pi_pi] using hasSum_fredholmDet_of_norm_le_mul (by fun_prop)
    (by simpa only [neg_mul, one_mul] using lintegral_Ioi_toNNReal_exp_neg_mul_sq_ne_top one_pos s)
    (ae_restrict_mem measurableSet_Ioi) hC

/-- For `t ≤ s`, `F₂(s)` is the Fredholm determinant of the Airy kernel on `(s, ∞)` with respect to
Lebesgue measure restricted to `(t, ∞)`. -/
private theorem tracyWidomTwo_eq_fredholmDet_restrict_Ioi {t s : ℝ} (h : t ≤ s) :
    tracyWidomTwo s = fredholmDet airyKernel ((volume.restrict (Ioi t)).restrict (Ioi s)) := by
  rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi h),
    tracyWidomTwo_def]

/-- **Continuity of the Tracy–Widom distribution function** `F₂`. -/
theorem continuous_tracyWidomTwo : Continuous tracyWidomTwo := by
  refine continuous_iff_continuousAt.2 fun s₀ ↦ ?_
  have ht : s₀ - 1 < s₀ := by linarith
  obtain ⟨C, hC⟩ := exists_norm_airyKernel_le_mul (s₀ - 1)
  -- Off the null set `{s₀}`, membership in `(s, ∞)` is eventually constant as `s → s₀`.
  have hlim : ∀ᵐ x ∂volume.restrict (Ioi (s₀ - 1)), ∀ᶠ s in 𝓝 s₀, x ∈ Ioi s ↔ x ∈ Ioi s₀ := by
    refine ae_restrict_of_ae ((volume.ae_ne s₀).mono fun x hx ↦ ?_)
    simp only [mem_Ioi]
    rcases hx.lt_or_gt with hx | hx
    · filter_upwards [eventually_gt_nhds hx] with s hs
      exact iff_of_false (not_lt.2 hs.le) (not_lt.2 hx.le)
    · filter_upwards [eventually_lt_nhds hx] with s hs
      exact iff_of_true hs hx
  have h := tendsto_fredholmDet_restrict_of_norm_le_mul (.of_forall fun s ↦ measurableSet_Ioi)
    measurableSet_Ioi continuous_airyKernel.measurable (by fun_prop)
    (by simpa only [neg_mul, one_mul] using
      lintegral_Ioi_toNNReal_exp_neg_mul_sq_ne_top one_pos (s₀ - 1))
    (ae_restrict_mem measurableSet_Ioi) hC hlim
  rw [ContinuousAt, tracyWidomTwo_eq_fredholmDet_restrict_Ioi ht.le]
  exact h.congr' ((eventually_gt_nhds ht).mono fun s hs ↦
    (tracyWidomTwo_eq_fredholmDet_restrict_Ioi hs.le).symm)

/-- **The Tracy–Widom distribution function tends to `1` at `+∞`**: `F₂(s) → 1` as `s → ∞`. -/
theorem tendsto_tracyWidomTwo_atTop : Tendsto tracyWidomTwo atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := exists_norm_airyKernel_le_mul 0
  -- Every point eventually leaves `(s, ∞)`, so the windows shrink to `∅`.
  have hlim : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ∀ᶠ s in atTop, x ∈ Ioi s ↔ x ∈ (∅ : Set ℝ) :=
    ae_of_all _ fun x ↦ (eventually_ge_atTop x).mono fun s hs ↦
      iff_of_false (notMem_Ioi.2 hs) (notMem_empty x)
  have h := tendsto_fredholmDet_restrict_of_norm_le_mul (.of_forall fun s ↦ measurableSet_Ioi)
    MeasurableSet.empty continuous_airyKernel.measurable (by fun_prop)
    (by simpa only [neg_mul, one_mul] using lintegral_Ioi_toNNReal_exp_neg_mul_sq_ne_top one_pos 0)
    (ae_restrict_mem measurableSet_Ioi) hC hlim
  rw [Measure.restrict_empty, fredholmDet_zero_measure] at h
  exact h.congr' ((eventually_ge_atTop 0).mono fun s hs ↦
    (tracyWidomTwo_eq_fredholmDet_restrict_Ioi hs).symm)

end TauCeti
