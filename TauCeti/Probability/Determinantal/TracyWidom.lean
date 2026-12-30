/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.HastingsMcLeod.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Kernel
public import TauCeti.Probability.Determinantal.Kernel.Fredholm
public import TauCeti.Probability.Determinantal.PointProcess
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Integral.Exp.TailL2
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Determinantal.GeneratingFunction
import TauCeti.Probability.Determinantal.Kernel.HalfLine

/-!
# The Tracy–Widom distribution functions `F₂` and `F₁`

The GUE Tracy–Widom distribution function is the Fredholm determinant `F₂(s) = det(I - K_Ai)` of
the Airy kernel `TauCeti.airyKernel`, `K_Ai(x, y) = ∫₀^∞ Ai(x + t) Ai(y + t) dt`, on `L²(s, ∞)`.
It is defined here as Fredholm's series
`F₂(s) = ∑ₙ (-1)ⁿ / n! ∫_{(s, ∞)ⁿ} det [K_Ai(xᵢ, xⱼ)] dx` (`TauCeti.tracyWidomTwo`). By the
theorem of Tracy and Widom (Anderson–Guionnet–Zeitouni, Theorem 3.1.4), it is the limit of the
distribution functions of the rescaled largest eigenvalue `n^(2/3) (λ_max - 2)` of the GUE, which
are the Fredholm determinants on `L²(s, ∞)` of the rescaled Hermite kernels
(`TauCeti.Probability.measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_eq_fredholmDet`).
That limit theorem, and with it the limit `0` of `F₂` at `-∞`, are proved in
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

The Tracy–Widom formula `F₂(s) = exp(-∫ₛ^∞ (x - s) q(x)² dx)` expresses `F₂` through the
Hastings–McLeod solution `q` of the Painlevé II equation, `TauCeti.hastingsMcLeod`. Its proof is in
two steps. The Airy kernel is the Gram kernel of the translates `Ai(· + x)` in `L²(0, ∞)`, so
`F₂(s) = exp(-∫ₛ^∞ R_t(t, t) dt)` for the resolvent kernels `R_t` of the Airy kernel on `L²(t, ∞)`
(`TauCeti.fredholmDet_inner_restrict_Ioi`). Then `R_t(t, t) = ∫ₜ^∞ q(x)² dx`
(`TauCeti.airyResolventDiag_eq_integral`).

The GOE Tracy–Widom distribution function is defined by `F₁(s) = √F₂(s) exp(-½ ∫ₛ^∞ q(x) dx)`
(`TauCeti.tracyWidomOne`). It is the limiting distribution function of the rescaled largest
eigenvalue `N^{2/3} (λ_max - 2)` of the `N × N` GOE along even `N → ∞`, as proved in
`TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Orthogonal.EvenSize`.

## Main definitions

* `TauCeti.tracyWidomTwo s`: the Tracy–Widom distribution function `F₂(s) = det(I - K_Ai)` on
  `L²(s, ∞)`.
* `TauCeti.tracyWidomOne s`: the GOE Tracy–Widom distribution function `F₁(s)`.

## Main results

* `TauCeti.hasSum_tracyWidomTwo`: convergence of Fredholm's series for `F₂(s)`.
* `TauCeti.continuous_tracyWidomTwo`: `F₂` is continuous.
* `TauCeti.tendsto_tracyWidomTwo_atTop`: `F₂(s) → 1` as `s → ∞`.
* `TauCeti.tendsto_fredholmDet_airyKernel_Ioc`: `F₂(s)` is the limit of the Fredholm determinants
  of the Airy kernel on `(s, R]` as `R → ∞`.
* `TauCeti.IsDeterminantal.measureReal_count_Ioi_eq_zero_eq_tracyWidomTwo`: `F₂(s)` is the
  probability that a determinantal point process with the Airy kernel has no point in `(s, ∞)`.
* `TauCeti.tracyWidomTwo_eq_exp`: the Tracy–Widom formula
  `F₂(s) = exp(-∫ₛ^∞ (x - s) q(x)² dx)`.
* `TauCeti.hasDerivAt_tracyWidomTwo`: `F₂` has the density `F₂(s) ∫ₛ^∞ q(x)² dx`.
* `TauCeti.tracyWidomTwo_pos`, `TauCeti.tracyWidomTwo_lt_one`, `TauCeti.strictMono_tracyWidomTwo`:
  `F₂` is strictly increasing with values in `(0, 1)`.
* `TauCeti.tracyWidomOne_sq`, `TauCeti.tracyWidomOne_eq_exp`: `F₁² = F₂ exp(-∫ₛ^∞ q)`, and the
  representation `F₁(s) = exp(-½ ∫ₛ^∞ (q(x) + (x - s) q(x)²) dx)`.
* `TauCeti.hasDerivAt_tracyWidomOne`: `F₁` has the density `½ F₁(s) (∫ₛ^∞ q(x)² dx + q(s))`.

## References

* C. A. Tracy and H. Widom, *Level-spacing distributions and the Airy kernel*, Comm. Math. Phys.
  159 (1994), 151–174.
* C. A. Tracy and H. Widom, *On orthogonal and symplectic matrix ensembles*, Comm. Math. Phys. 177
  (1996), 727–754.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, (3.1.6), (3.1.13), Theorems 3.1.4 and 3.1.5, §3.4 and §3.8.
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

/-- **`F₂` as a limit of Fredholm determinants on bounded windows**: the Fredholm determinant of
the Airy kernel on `(s, R]` tends to `F₂(s)` as `R → ∞`. -/
theorem tendsto_fredholmDet_airyKernel_Ioc (s : ℝ) :
    Tendsto (fun R ↦ fredholmDet airyKernel (volume.restrict (Ioc s R))) atTop
      (𝓝 (tracyWidomTwo s)) := by
  obtain ⟨C, hC⟩ := exists_norm_airyKernel_le_mul s
  -- Every point of `(s, ∞)` eventually lies in `(s, R]`.
  have hlim : ∀ᵐ x ∂volume.restrict (Ioi s), ∀ᶠ R in atTop, x ∈ Ioc s R ↔ x ∈ Ioi s :=
    ae_of_all _ fun x ↦ (eventually_ge_atTop x).mono fun R hR ↦ and_iff_left hR
  have h := tendsto_fredholmDet_restrict_of_norm_le_mul (.of_forall fun R ↦ measurableSet_Ioc)
    measurableSet_Ioi continuous_airyKernel.measurable (by fun_prop)
    (by simpa only [neg_mul, one_mul] using lintegral_Ioi_toNNReal_exp_neg_mul_sq_ne_top one_pos s)
    (ae_restrict_mem measurableSet_Ioi) hC hlim
  simpa only [Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_restrict
    measurableSet_Ioi, inter_self, inter_eq_left.2 Ioc_subset_Ioi_self, ← tracyWidomTwo_def] using h

/-- **The gap probability of the Airy point process on a half-line**: a determinantal point
process with the Airy kernel and Lebesgue reference measure has no point in `(s, ∞)` with
probability `F₂(s)`. -/
theorem IsDeterminantal.measureReal_count_Ioi_eq_zero_eq_tracyWidomTwo {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → PointMeasure ℝ}
    (h : IsDeterminantal P N airyKernel volume) (s : ℝ) :
    P.real {ω | (N ω).count (Ioi s) = 0} = tracyWidomTwo s := by
  have := h.isProbabilityMeasure
  have hK : IsAEPSDKernel airyKernel volume := isAEPSDKernel_iff.2 fun n ↦
    ae_of_all _ fun x ↦ posSemidef_airyKernel.submatrix x
  have hgap (R : ℝ) : P.real {ω | (N ω).count (Ioc s R) = 0} =
      fredholmDet airyKernel (volume.restrict (Ioc s R)) := by
    have hc : IsCompact (closure (Ioc s R)) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure
        (closure_minimal Ioc_subset_Icc_self isClosed_Icc)
    refine h.measureReal_count_eq_zero_eq_fredholmDet (𝕜 := ℝ) hK measurableSet_Ioc hc ?_
    exact ((integrableOn_airyKernel_self_Ioi s).mono_set Ioc_subset_Ioi_self).lintegral_lt_top.ne
  -- `N` has no point in `(s, ∞)` exactly when it has none in any `(s, R]`.
  have hinter : {ω | (N ω).count (Ioi s) = 0} = ⋂ R : ℝ, {ω | (N ω).count (Ioc s R) = 0} := by
    ext ω
    have hU : Ioi s = ⋃ n : ℕ, Ioc s (n : ℝ) := by
      ext x
      simp [exists_nat_ge x]
    simp only [mem_ofPred_eq, mem_iInter, PointMeasure.count_eq_zero_iff]
    refine ⟨fun h R ↦ measure_mono_null Ioc_subset_Ioi_self h, fun h ↦ ?_⟩
    rw [hU]
    exact measure_iUnion_null fun n ↦ h n
  have hanti : Antitone fun R : ℝ ↦ {ω | (N ω).count (Ioc s R) = 0} := fun R R' hR ω hω ↦ by
    simp only [mem_ofPred_eq, PointMeasure.count_eq_zero_iff] at hω ⊢
    exact measure_mono_null (Ioc_subset_Ioc_right hR) hω
  have hmeas (R : ℝ) : MeasurableSet {ω | (N ω).count (Ioc s R) = 0} :=
    measurableSet_eq_fun ((PointMeasure.measurable_count measurableSet_Ioc).comp h.measurable)
      measurable_const
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iInter_atTop (fun R ↦ (hmeas R).nullMeasurableSet) hanti
      ⟨0, measure_ne_top P _⟩)
  rw [← hinter] at hlim
  exact tendsto_nhds_unique hlim
    ((tendsto_fredholmDet_airyKernel_Ioc s).congr fun R ↦ (hgap R).symm)

/-! ### The Painlevé II representation -/

/-- The Tracy–Widom distribution function is `F₂(s) = exp(-∫ₛ^∞ R_t(t, t) dt)`, where `R_t` is the
resolvent kernel of the Airy kernel on `L²(t, ∞)`. -/
theorem tracyWidomTwo_eq_exp_neg_integral_airyResolventDiag (s : ℝ) :
    tracyWidomTwo s = exp (-∫ t in Ioi s, airyResolventDiag t) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  rw [tracyWidomTwo_def, funext₂ airyKernel_eq_inner_tailTranslate, fredholmDet_inner_restrict_Ioi
    continuous_tailTranslate_airyAi (memLp_tailTranslate_airyAi s)
    (by simpa only [← airyGram_def] using norm_airyGram_lt_one s)]
  simp only [← airyGram_def, ← airyResolventDiag_def]

/-- **The Tracy–Widom formula**: `F₂(s) = exp(-∫ₛ^∞ (x - s) q(x)² dx)`, where `q` is the
Hastings–McLeod solution of the Painlevé II equation (Anderson–Guionnet–Zeitouni,
Theorem 3.1.5). -/
theorem tracyWidomTwo_eq_exp (s : ℝ) :
    tracyWidomTwo s = exp (-∫ x in Ioi s, (x - s) * hastingsMcLeod x ^ 2) := by
  rw [tracyWidomTwo_eq_exp_neg_integral_airyResolventDiag, integral_airyResolventDiag]

/-- The Tracy–Widom distribution function `F₂` is everywhere positive. -/
theorem tracyWidomTwo_pos (s : ℝ) : 0 < tracyWidomTwo s := by
  rw [tracyWidomTwo_eq_exp]
  exact exp_pos _

/-- The logarithmic derivative of the Tracy–Widom distribution function: `(log F₂)'(s)` is the
diagonal value `R_s(s, s) = ∫ₛ^∞ q(x)² dx` of the resolvent kernel. Since the derivative of the
latter is `-q(s)²` (`TauCeti.hasDerivAt_airyResolventDiag`), this gives `(log F₂)'' = -q²`. -/
theorem hasDerivAt_log_tracyWidomTwo (s : ℝ) :
    HasDerivAt (fun s ↦ log (tracyWidomTwo s)) (airyResolventDiag s) s := by
  simp only [tracyWidomTwo_eq_exp_neg_integral_airyResolventDiag, log_exp]
  have hint := superexponentialDecay_airyResolventDiag.integrableOn_Ioi (s - 1)
  have h := hint.hasDerivAt_integral_Ioi continuous_airyResolventDiag.continuousAt (sub_one_lt s)
  simpa using h.fun_neg

/-- The Tracy–Widom distribution function has the density `F₂'(s) = F₂(s) ∫ₛ^∞ q(x)² dx`, where `q`
is the Hastings–McLeod solution of the Painlevé II equation. -/
theorem hasDerivAt_tracyWidomTwo (s : ℝ) :
    HasDerivAt tracyWidomTwo (tracyWidomTwo s * ∫ x in Ioi s, hastingsMcLeod x ^ 2) s := by
  have h := (hasDerivAt_log_tracyWidomTwo s).exp
  simp only [exp_log (tracyWidomTwo_pos _), airyResolventDiag_eq_integral] at h
  exact h

/-- The Tracy–Widom distribution function is strictly increasing. -/
theorem strictMono_tracyWidomTwo : StrictMono tracyWidomTwo :=
  strictMono_of_deriv_pos fun s ↦ by
    rw [(hasDerivAt_tracyWidomTwo s).deriv, ← airyResolventDiag_eq_integral]
    exact mul_pos (tracyWidomTwo_pos s) (airyResolventDiag_pos s)

/-- The Tracy–Widom distribution function is less than `1`. -/
theorem tracyWidomTwo_lt_one (s : ℝ) : tracyWidomTwo s < 1 :=
  (strictMono_tracyWidomTwo (lt_add_one s)).trans_le
    (strictMono_tracyWidomTwo.monotone.ge_of_tendsto tendsto_tracyWidomTwo_atTop _)

/-! ### The distribution function `F₁` of the GOE -/

/-- The **GOE Tracy–Widom distribution function** `F₁(s) = √F₂(s) exp(-½ ∫ₛ^∞ q(x) dx)`, where `F₂`
is the GUE Tracy–Widom distribution function and `q` is the Hastings–McLeod solution of the
Painlevé II equation (Anderson–Guionnet–Zeitouni, (3.1.13)). -/
def tracyWidomOne (s : ℝ) : ℝ :=
  √(tracyWidomTwo s) * exp (-(1 / 2) * ∫ x in Ioi s, hastingsMcLeod x)

/-- The defining formula of `tracyWidomOne`. -/
theorem tracyWidomOne_def (s : ℝ) : tracyWidomOne s =
    √(tracyWidomTwo s) * exp (-(1 / 2) * ∫ x in Ioi s, hastingsMcLeod x) := (rfl)

/-- `F₁(s)² = F₂(s) exp(-∫ₛ^∞ q(x) dx)`. -/
theorem tracyWidomOne_sq (s : ℝ) :
    tracyWidomOne s ^ 2 = tracyWidomTwo s * exp (-∫ x in Ioi s, hastingsMcLeod x) := by
  rw [tracyWidomOne, mul_pow, sq_sqrt (tracyWidomTwo_pos s).le, ← exp_natCast_mul]
  simp

/-- **The Painlevé II representation of `F₁`** (Tracy–Widom): `F₁` is the exponential of
`-½ ∫ₛ^∞ (q(x) + (x - s) q(x)²) dx`, for the Hastings–McLeod solution `q`. -/
theorem tracyWidomOne_eq_exp (s : ℝ) : tracyWidomOne s = exp
    (-(1 / 2) * ∫ x in Ioi s, (hastingsMcLeod x + (x - s) * hastingsMcLeod x ^ 2)) := by
  rw [integral_add (superexponentialDecay_hastingsMcLeod.integrableOn_Ioi s)
    (integrableOn_sub_mul_hastingsMcLeod_sq s), tracyWidomOne, tracyWidomTwo_eq_exp,
    sqrt_eq_rpow, ← exp_mul, ← exp_add]
  congr 1
  ring

/-- The GOE Tracy–Widom distribution function is everywhere positive. -/
theorem tracyWidomOne_pos (s : ℝ) : 0 < tracyWidomOne s :=
  mul_pos (sqrt_pos.2 (tracyWidomTwo_pos s)) (exp_pos _)

/-- The logarithmic derivative of `F₁` is `½ (∫ₛ^∞ q(x)² dx + q(s))`. -/
theorem hasDerivAt_log_tracyWidomOne (s : ℝ) : HasDerivAt (fun s ↦ log (tracyWidomOne s))
    ((airyResolventDiag s + hastingsMcLeod s) / 2) s := by
  have h : (fun s ↦ log (tracyWidomOne s)) = fun s ↦
      log (tracyWidomTwo s) / 2 + -(1 / 2) * ∫ x in Ioi s, hastingsMcLeod x := by
    funext s
    rw [tracyWidomOne, log_mul (sqrt_pos.2 (tracyWidomTwo_pos s)).ne'
      (exp_pos _).ne', log_exp, log_sqrt (tracyWidomTwo_pos s).le]
  rw [h]
  exact (((hasDerivAt_log_tracyWidomTwo s).div_const 2).add
    ((hasDerivAt_integral_hastingsMcLeod s).const_mul _)).congr_deriv (by ring)

/-- The GOE Tracy–Widom distribution function has the density
`F₁'(s) = ½ F₁(s) (∫ₛ^∞ q(x)² dx + q(s))`. -/
theorem hasDerivAt_tracyWidomOne (s : ℝ) : HasDerivAt tracyWidomOne
    (tracyWidomOne s * (((∫ x in Ioi s, hastingsMcLeod x ^ 2) + hastingsMcLeod s) / 2)) s := by
  simpa only [exp_log (tracyWidomOne_pos _), airyResolventDiag_eq_integral] using
    (hasDerivAt_log_tracyWidomOne s).exp

/-- The GOE Tracy–Widom distribution function is continuous. -/
theorem continuous_tracyWidomOne : Continuous tracyWidomOne :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_tracyWidomOne s).continuousAt

/-- `F₁(s) → 1` as `s → ∞`. -/
theorem tendsto_tracyWidomOne_atTop : Tendsto tracyWidomOne atTop (𝓝 1) := by
  have h := tendsto_tracyWidomTwo_atTop.sqrt.mul ((continuous_exp.tendsto _).comp
    (superexponentialDecay_hastingsMcLeod.integral_Ioi.tendsto_zero.const_mul (-(1 / 2))))
  simpa only [Function.comp_def, ← tracyWidomOne_def, mul_zero, exp_zero, sqrt_one, mul_one] using h

end TauCeti
