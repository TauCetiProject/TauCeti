/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.LogLogTraceExample
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.InvLog
import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Local.SmoothCoefficients
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Dilation
import TauCeti.Analysis.Sobolev.W1p.Translation
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto
import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# An unbounded function in the borderline Sobolev class `W^{1,d}`

Let `E` be a real inner product space of finite dimension `d`. On the ball `ball 0 4 ⊆ E` let

`u(x) = log log (4 / ‖x‖)`

(`TauCeti.logLogInterior`). With `r = ‖x‖ ∈ (0, 4)` the inner logarithm is positive, so on the
punctured ball `u` is smooth (`TauCeti.contDiffOn_logLogInterior`,
`TauCeti.hasFDerivAt_logLogInterior`) and its gradient has size `1 / (r log (4 / r))`
(`TauCeti.norm_fderiv_logLogInterior`). In polar coordinates `‖∇u‖ᵈ` has the radial profile
`r ^ (d - 1) / (r log (4 / r)) ^ d = 1 / (r log (4 / r) ^ d)`, integrable on `(0, R)` for `R < 4`
as soon as `d ≥ 2`, and so has every power of `u`. Hence for `d ≥ 2` the classical derivative lies
in `Lᵖ(ball 0 R)` for every `p ≤ d` (`TauCeti.memLp_fderiv_logLogInterior`), and `u` lies in
`Lᵖ(ball 0 R)` for every finite `p` (`TauCeti.memLp_logLogInterior`).

The classical derivative is also the weak derivative across the singularity at the origin
(`TauCeti.hasWeakFDerivOn_logLogInterior`). Near the origin `0 ≤ u(x) ≤ 4 ‖x‖ ^ (-1/2)`, so the
mean `r⁻¹ ∫_{B(0, r)} |u|` is of order `r ^ (d - 3/2)` and tends to `0` when `d ≥ 2`; this makes
the origin removable (`TauCeti.HasWeakFDerivOn.of_diff_singleton`). Hence `u` lies in the local
class `W^{1,p}` of `ball 0 4` for every `p ≤ d` (`TauCeti.memW1pLoc_logLogInterior`).

On the other hand `u(x) → ∞` as `x → 0` (`TauCeti.tendsto_logLogInterior`), so no function equal
to `u` almost everywhere near the origin is continuous at the origin
(`TauCeti.not_continuousAt_of_ae_eq_logLogInterior`), or essentially bounded
(`TauCeti.not_memLp_top_of_ae_eq_log_log`). So `u` is the borderline example of the Sobolev
embedding: it lies in `W^{1,d}` and in every finite `Lᵖ`, as the embedding predicts, but not in
`L^∞`. Cut off and extended by zero, it gives for every `p ≤ d` an element of `W^{1,p}(E)` that is
not essentially bounded (`TauCeti.exists_w1p_value_eq_log_log_not_memLp_top`). So in the critical
case `p = d` of the embedding `W^{1,p} → L^q`, which holds for every finite `q`, there is no bound
in `L^∞`.

More generally, for `p ≤ d`, the product of `u` with a smooth compactly supported function
supported in a ball `ball 0 R`, `R < 4`, lies in `W^{1,p}(E)`
(`TauCeti.exists_w1p_value_ae_eq_mul_logLogInterior`). Dilated and translated, such a cutoff gives,
for every ball `closedBall y r`, an element of `W^{1,p}(E)` vanishing outside it and not
essentially bounded on any neighbourhood of `y`
(`TauCeti.exists_w1p_value_eq_zero_not_memLp_top`). Read in a chart, this shows that `W^{1,d}` of
a vector bundle over a compact manifold of dimension `d` is not contained in `L^∞` either
(`TauCeti.SobolevSection.not_forall_exists_chartValueL_top_ae_eq`).

## The plane

In the plane `ℂ`, `u` lies in the local class `W^{1,p}` of `ball 0 4` for every `p ≤ 2`
(`TauCeti.memWkpLoc_logLogInterior`). Translating, the boundary profile
`TauCeti.logLogTraceExample`, `log log (4 / ‖1 - z‖)`, lies in the local class `W^{1,p}` of
every subset of `ball 1 4` for `p ≤ 2` (`TauCeti.memWkpLoc_logLogTraceExample`). Cutting `u` off
with a bump function and translating it, every planar set `U` with nonempty interior carries, for
`p ≤ 2`, a member of the local class `W^{1,p}` of `U` with no continuous representative on `U`
(`TauCeti.exists_memWkpLoc_one_forall_ae_eq_not_continuousOn`). For `p > 2` and `U` open there is
always one, by Morrey's inequality `TauCeti.MemWkpLoc.continuousOn_preciseRepresentative`. So
continuity of `W^{1,p}_loc` functions, needed to define Sobolev maps into a manifold through
charts, requires `p > 2`.

## Implementation notes

The derivative and limit of `log log (4 / r)`, `Real.hasDerivAt_log_log_const_div` and
`Real.tendsto_log_log_const_div_nhdsNE_zero`, are shared with `TauCeti.logLogTraceExample`, the
same profile placed at a boundary point of the unit disc. The radial integrability in dimension
`d` uses the general `TauCeti.integrableOn_log_log_const_div_pow` and
`TauCeti.integrableOn_inv_mul_log_const_div_rpow`, all with `c = 4`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B
  (Sobolev spaces, the borderline case `kp = n` of the Sobolev embedding).
* L. C. Evans, *Partial Differential Equations*, §5.6.3 (the example `log log (1 / |x|)` of an
  unbounded `W^{1,n}` function).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- The function `u(x) = log log (4 / ‖x‖)`. On the ball `ball 0 4` of a space of dimension
`d ≥ 2` it lies in the local class `W^{1,d}`, but it tends to `∞` at the origin. -/
def logLogInterior (x : E) : ℝ :=
  Real.log (Real.log (4 / ‖x‖))

/-- The defining formula of `TauCeti.logLogInterior`. -/
theorem logLogInterior_def (x : E) :
    logLogInterior x = Real.log (Real.log (4 / ‖x‖)) := (rfl)

/-- The function `u(x) = log log (4 / ‖x‖)` is measurable. -/
@[fun_prop]
theorem measurable_logLogInterior [MeasurableSpace E] [OpensMeasurableSpace E] :
    Measurable (logLogInterior : E → ℝ) := by
  unfold logLogInterior
  fun_prop

/-- The function `u(x) = log log (4 / ‖x‖)` tends to `∞` at the origin. -/
theorem tendsto_logLogInterior : Tendsto (logLogInterior : E → ℝ) (𝓝[≠] 0) atTop :=
  (Real.tendsto_log_log_const_div_nhdsNE_zero four_ne_zero).comp
    ((tendsto_norm_nhdsNE_zero (E := E)).mono_right (nhdsGT_le_nhdsNE 0))

/-- No function equal almost everywhere on a neighbourhood `s` of the origin to
`u(x) = log log (4 / ‖x‖)` is continuous at the origin. -/
theorem not_continuousAt_of_ae_eq_logLogInterior [MeasurableSpace E] {μ : Measure E}
    [μ.IsOpenPosMeasure] [NullSingletonClass μ] {s : Set E} {g : E → ℝ} (hs : s ∈ 𝓝 0)
    (hg : g =ᵐ[μ.restrict s] logLogInterior) :
    ¬ ContinuousAt g 0 :=
  not_continuousAt_of_tendsto_of_ae_eq tendsto_logLogInterior (disjoint_nhds_atTop _) hs hg

/-- Near the origin, `0 ≤ log log (4 / ‖x‖) ≤ 4 ‖x‖ ^ (-1/2)`. -/
private theorem norm_logLogInterior_le {x : E} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1) :
    ‖logLogInterior x‖ ≤ 4 * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
  have ht : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hL : Real.log (4 / ‖x‖) = Real.log 4 - Real.log ‖x‖ :=
    Real.log_div four_ne_zero ht.ne'
  have h4 : 1 ≤ Real.log 4 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_gt_d9]
  have h1 : 1 ≤ Real.log (4 / ‖x‖) := by
    linarith [Real.log_nonpos ht.le hx]
  -- `-log ‖x‖ ≤ 2 ‖x‖ ^ (-1/2)`, and `‖x‖ ^ (-1/2) ≥ 1`.
  have hlog : -(2 * ‖x‖ ^ (-(1 / 2 : ℝ))) ≤ Real.log ‖x‖ := by
    linarith [Real.neg_rpow_div_le_log ht.le (by norm_num : (0 : ℝ) < 1 / 2)]
  have hone : 1 ≤ ‖x‖ ^ (-(1 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht hx (by norm_num)
  rw [logLogInterior_def, Real.norm_of_nonneg (Real.log_nonneg h1)]
  calc Real.log (Real.log (4 / ‖x‖)) ≤ Real.log (4 / ‖x‖) - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
    _ ≤ 4 * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
        rw [hL]
        linarith [Real.log_four_le_two]

end Normed

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The function `u(x) = log log (4 / ‖x‖)` is smooth on the punctured ball `ball 0 4`, where its
inner logarithm is positive. -/
theorem contDiffOn_logLogInterior :
    ContDiffOn ℝ ∞ (logLogInterior : E → ℝ) (ball (0 : E) 4 \ {0}) := by
  rintro x ⟨hx, hx0⟩
  rw [mem_ball_zero_iff] at hx
  have h0 := norm_pos_iff.2 hx0
  have hd : ContDiffAt ℝ ∞ (fun y : E => 4 / ‖y‖) x :=
    contDiffAt_const.div (contDiffAt_norm ℝ hx0) h0.ne'
  exact ((hd.log (by positivity)).log (Real.log_div_pos h0 hx).ne').contDiffWithinAt

/-- On the punctured ball `ball 0 4` the function `u(x) = log log (4 / ‖x‖)` has derivative
`-(‖x‖ log (4 / ‖x‖))⁻¹` times the derivative of the norm. -/
theorem hasFDerivAt_logLogInterior {x : E} (hx : x ∈ ball (0 : E) 4) (hx0 : x ≠ 0) :
    HasFDerivAt logLogInterior
      (-(‖x‖ * Real.log (4 / ‖x‖))⁻¹ • fderiv ℝ (fun y : E => ‖y‖) x) x := by
  rw [mem_ball_zero_iff] at hx
  have hn : HasFDerivAt (fun y : E => ‖y‖) (fderiv ℝ (fun y : E => ‖y‖) x) x :=
    ((contDiffAt_norm ℝ hx0 (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  exact (Real.hasDerivAt_log_log_const_div (norm_ne_zero_iff.2 hx0) hx.ne
    (by linarith [norm_nonneg x])).comp_hasFDerivAt x hn

/-- On the punctured ball `ball 0 4` the classical derivative of `u(x) = log log (4 / ‖x‖)` has
norm `(‖x‖ log (4 / ‖x‖))⁻¹`. -/
theorem norm_fderiv_logLogInterior {x : E} (hx : x ∈ ball (0 : E) 4) (hx0 : x ≠ 0) :
    ‖fderiv ℝ logLogInterior x‖ = (‖x‖ * Real.log (4 / ‖x‖))⁻¹ := by
  have : Nontrivial E := ⟨⟨x, 0, hx0⟩⟩
  have hn : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    (contDiffAt_norm ℝ hx0 (n := 1)).differentiableAt one_ne_zero
  have := Real.log_div_pos (norm_pos_iff.2 hx0) (mem_ball_zero_iff.1 hx)
  rw [(hasFDerivAt_logLogInterior hx hx0).fderiv, norm_smul, norm_fderiv_norm hn, mul_one,
    norm_neg, Real.norm_of_nonneg (by positivity)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **`log log (4 / ‖x‖)` lies in every finite `Lᵖ`.** The function `u(x) = log log (4 / ‖x‖)`,
although not essentially bounded near the origin, lies in `Lᵖ` of the ball `ball 0 R` for every
`R < 4` and every finite exponent `p`. -/
theorem memLp_logLogInterior {R : ℝ} (hR : R < 4) {p : ℝ≥0∞} (hp : p ≠ (∞ : ℝ≥0∞)) :
    MemLp logLogInterior p (μ.restrict (ball (0 : E) R)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero `u` is the constant `log log (4 / 0) = 0`.
    have h0 : (logLogInterior : E → ℝ) = 0 := funext fun x => by
      simp [logLogInterior_def, Subsingleton.elim x 0]
    rw [h0]
    exact MemLp.zero
  -- Every power `u ^ k` is integrable on the ball, by its radial profile.
  have hint (k : ℕ) :
      Integrable (fun x : E => logLogInterior x ^ k) (μ.restrict (ball (0 : E) R)) := by
    refine (integrableOn_fun_norm_addHaar μ
      (f := fun r => Real.log (Real.log (4 / r)) ^ k)).2 ?_
    simpa only [smul_eq_mul] using
      (integrableOn_log_log_const_div_pow k hR).continuousOn_mul_of_subset (continuousOn_pow _)
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  simpa using memLp_pow_of_forall_integrable_pow (fun x _ _ => norm_pow x _) hp hint 1

/-- **The classical derivative of `log log (4 / ‖x‖)` lies in `Lᵈ`.** In dimension `d ≥ 2`, the
classical derivative of `u(x) = log log (4 / ‖x‖)` lies in `Lᵖ` of the ball `ball 0 R` for every
`R < 4` and every `p ≤ d`, although it is unbounded near the origin. -/
theorem memLp_fderiv_logLogInterior {R : ℝ} (hR : R < 4) (hd : 2 ≤ finrank ℝ E)
    {p : ℝ≥0∞} (hp : p ≤ finrank ℝ E) :
    MemLp (fderiv ℝ (logLogInterior : E → ℝ)) p (μ.restrict (ball (0 : E) R)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : IsFiniteMeasure (μ.restrict (ball (0 : E) R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨m, hm⟩ : ∃ m : ℕ, finrank ℝ E = m + 1 := ⟨finrank ℝ E - 1, by omega⟩
  have hm1 : (1 : ℝ) < (m + 1 : ℕ) := by
    norm_cast
    omega
  have hmeas := (measurable_fderiv ℝ (logLogInterior : E → ℝ)).aestronglyMeasurable
    (μ := μ.restrict (ball (0 : E) R))
  refine MemLp.mono_exponent ?_ hp
  rw [← integrable_norm_rpow_iff hmeas (Nat.cast_ne_zero.2 (by omega)) (by simp),
    ENNReal.toReal_natCast, hm]
  simp_rw [Real.rpow_natCast]
  -- The radial profile of `‖∇u‖ᵈ` is `r ^ (d - 1) (r log (4 / r))⁻ᵈ = (r log (4 / r) ^ d)⁻¹`.
  have hrad : IntegrableOn (fun x : E => ((‖x‖ * Real.log (4 / ‖x‖))⁻¹) ^ (m + 1))
      (ball (0 : E) R) μ := by
    refine (integrableOn_fun_norm_addHaar μ
      (f := fun r => ((r * Real.log (4 / r))⁻¹) ^ (m + 1))).2 ?_
    refine (integrableOn_inv_mul_log_const_div_rpow hR hm1).congr_fun (fun r hr => ?_)
      measurableSet_Ioo
    have h0 : r ≠ 0 := hr.1.ne'
    have hL : Real.log (4 / r) ≠ 0 := (Real.log_div_pos hr.1 (hr.2.trans hR)).ne'
    dsimp only
    simp only [hm, Nat.add_sub_cancel, smul_eq_mul, Real.rpow_natCast, inv_pow, mul_pow]
    field_simp
    ring
  refine hrad.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (μ.ae_ne 0)] with x hx hx0
  rw [norm_fderiv_logLogInterior (ball_subset_ball hR.le hx) hx0]

/-- In dimension `d ≥ 2` the mean `r⁻¹ ∫_{B(0, r)} |log log (4 / ‖x‖)|` tends to `0` as `r → 0⁺`:
by `norm_logLogInterior_le` it is at most a multiple of `r ^ (d - 3/2)`. -/
private theorem tendsto_inv_mul_integral_norm_logLogInterior (hd : 2 ≤ finrank ℝ E) :
    Tendsto (fun r ↦ r⁻¹ * ∫ x in ball (0 : E) r, ‖logLogInterior x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd2 : (2 : ℝ) ≤ d := by
    simp only [d]
    exact_mod_cast hd
  have hs : -d < -(1 / 2 : ℝ) := by linarith
  set C : ℝ := 4 * (d * μ.real (ball (0 : E) 1) / (d + -(1 / 2 : ℝ))) with hC
  have hbound : ∀ r ∈ Ioc (0 : ℝ) 1,
      r⁻¹ * ∫ x in ball (0 : E) r, ‖logLogInterior x‖ ∂μ ≤ C * r ^ (d - 3 / 2) := by
    rintro r ⟨hr0, hr1⟩
    have hint : IntegrableOn (fun x => ‖logLogInterior x‖) (ball (0 : E) r) μ :=
      (memLp_one_iff_integrable.1 (memLp_logLogInterior (μ := μ) (by linarith)
        ENNReal.one_ne_top)).norm
    -- Compare with `∫_{B(0, r)} 4 ‖x‖ ^ (-1/2) = 4 d |B(0, 1)| r ^ (d - 1/2) / (d - 1/2)`.
    have hle : ∫ x in ball (0 : E) r, ‖logLogInterior x‖ ∂μ ≤
        ∫ x in ball (0 : E) r, 4 * ‖x‖ ^ (-(1 / 2 : ℝ)) ∂μ := by
      refine setIntegral_mono_on hint ((integrableOn_norm_rpow_ball hs).const_mul 4)
        measurableSet_ball fun x hx => ?_
      rcases eq_or_ne x 0 with rfl | hx0
      · simp [logLogInterior_def]
      · exact norm_logLogInterior_le hx0 ((mem_ball_zero_iff.1 hx).le.trans hr1)
    rw [integral_const_mul, integral_norm_rpow_ball hs hr0.le] at hle
    calc r⁻¹ * ∫ x in ball (0 : E) r, ‖logLogInterior x‖ ∂μ
        ≤ r⁻¹ * (4 * (d * μ.real (ball (0 : E) 1) *
            (r ^ (d + -(1 / 2 : ℝ)) / (d + -(1 / 2 : ℝ))))) := by gcongr
      _ = C * r ^ (d - 3 / 2) := by
          have h1 : r ^ (d + -(1 / 2 : ℝ)) = r ^ (d - 3 / 2) * r := by
            rw [← Real.rpow_add_one hr0.ne']
            ring_nf
          rw [h1, hC]
          field_simp
  have hlim : Tendsto (fun r : ℝ => C * r ^ (d - 3 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun r : ℝ => C * r ^ (d - 3 / 2) :=
      continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by linarith))
    simpa [Real.zero_rpow (by linarith : d - 3 / 2 ≠ 0)] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_nonneg (inv_nonneg.2 (le_of_lt hr)) (integral_nonneg fun _ => norm_nonneg _)
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr using hbound r hr

/-- **The classical derivative of `log log (4 / ‖x‖)` is its weak derivative across the
origin.** In dimension `d ≥ 2`, on the ball `ball 0 4` the function `u(x) = log log (4 / ‖x‖)`,
which is unbounded at the origin, has its classical derivative as weak derivative. -/
theorem hasWeakFDerivOn_logLogInterior (hd : 2 ≤ finrank ℝ E) :
    HasWeakFDerivOn μ ⟨ball (0 : E) 4, isOpen_ball⟩ logLogInterior
      (fderiv ℝ logLogInterior) := by
  -- Off the origin `u` is smooth, so its classical derivative is its weak derivative there.
  have hpunct := (contDiffOn_logLogInterior.of_le (by simp)).hasWeakFDerivOn_fderiv (μ := μ)
    (Ω := ⟨ball (0 : E) 4 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩)
  -- The origin is removable, since `u` is small there in mean.
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hlc : IsLocallyClosed (ball (0 : E) 4) := isOpen_ball.isLocallyClosed
  exact hpunct.of_diff_singleton subset_rfl
    ((memLpLoc_ball_iff.2 fun _ hR => memLp_logLogInterior hR ENNReal.one_ne_top)
      |>.locallyIntegrableOn le_rfl hlc)
    ((memLpLoc_ball_iff.2 fun _ hR => memLp_fderiv_logLogInterior hR hd
      (by exact_mod_cast (show 1 ≤ finrank ℝ E by omega))) |>.locallyIntegrableOn le_rfl hlc)
    (tendsto_inv_mul_integral_norm_logLogInterior hd)

/-- **`log log (4 / ‖x‖)` is in the local class `W^{1,p}` for `p ≤ d`.** In dimension `d ≥ 2`,
on the ball `ball 0 4` the function `u(x) = log log (4 / ‖x‖)`, unbounded at the origin, lies in
the local Sobolev class `W^{1,p}` for every exponent `p ≤ d`. -/
theorem memW1pLoc_logLogInterior (hd : 2 ≤ finrank ℝ E) {p : ℝ≥0∞} (hp : p ≤ finrank ℝ E) :
    MemW1pLoc p ⟨ball (0 : E) 4, isOpen_ball⟩ logLogInterior μ :=
  memW1pLoc_iff.2 ⟨memLpLoc_ball_iff.2 fun _ hR =>
      memLp_logLogInterior hR (ne_top_of_le_ne_top (by simp) hp),
    _, hasWeakFDerivOn_logLogInterior hd,
    memLpLoc_ball_iff.2 fun _ hR => memLp_fderiv_logLogInterior hR hd hp⟩

/-- **In dimension `d ≥ 2`, `W^{1,p}` is not contained in `L^∞` for `p ≤ d`.** For every
exponent `1 ≤ p ≤ d`, some `u ∈ W^{1,p}(E)` equals `log log (4 / ‖x‖)` almost everywhere on the
closed unit ball and is not essentially bounded. At the critical exponent `p = d`, where
`W^{1,d}` embeds into every finite `L^q` locally, this shows that it does not embed into
`L^∞`. -/
theorem exists_w1p_value_eq_log_log_not_memLp_top (hd : 2 ≤ finrank ℝ E) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≤ finrank ℝ E) :
    ∃ u : W1p μ ⊤ p, (∀ᵐ x ∂μ, ‖x‖ ≤ 1 → W1p.value u x = Real.log (Real.log (4 / ‖x‖))) ∧
      ¬ MemLp (W1p.value u) ∞ μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hptop : p ≠ (∞ : ℝ≥0∞) := ne_top_of_le_ne_top (by simp) hp
  -- On the ball of radius `2`, `u` is the value of an element of `W^{1,p}`.
  obtain ⟨v, hv, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (Omega := ⟨ball (0 : E) 2, isOpen_ball⟩)
    (memLp_logLogInterior (μ := μ) (by norm_num) hptop)
    (memLp_fderiv_logLogInterior (by norm_num) hd hp)
    ((hasWeakFDerivOn_logLogInterior hd).mono fun x hx ↦ ball_subset_ball (by norm_num) hx)
  -- Cut off and extended by zero, it lies in `W^{1,p}(E)`.
  obtain ⟨w, hw, -⟩ := W1p.exists_top_value_gradient_ae_eq_on_of_isCompact hptop v
    (isCompact_closedBall (0 : E) 1) (closedBall_subset_ball (by norm_num))
  have hv' := (ae_restrict_iff' measurableSet_ball).1 hv
  have hu : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 → W1p.value w x = Real.log (Real.log (4 / ‖x‖)) := by
    filter_upwards [hw, hv'] with x h1 h2 hx
    have hx' : x ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.2 hx
    rw [h1 hx', h2 (closedBall_subset_ball (by norm_num) hx'), logLogInterior_def]
  exact ⟨w, hu, not_memLp_top_of_ae_eq_log_log four_ne_zero (closedBall_mem_nhds 0 one_pos)
    (by simpa only [mem_closedBall_zero_iff] using hu)⟩

/-- **Cutoffs of `log log (4 / ‖x‖)` lie in `W^{1,p}(E)` for `p ≤ d`.** In dimension `d ≥ 2`, for
every exponent `1 ≤ p ≤ d` and every smooth `χ` with compact support inside a ball
`ball 0 R`, `R < 4`, the product `χ(x) log log (4 / ‖x‖)`, extended by zero, is the value of an
element of `W^{1,p}(E)`. -/
theorem exists_w1p_value_ae_eq_mul_logLogInterior (hd : 2 ≤ finrank ℝ E) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≤ finrank ℝ E) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {R : ℝ} (hR : R < 4) (hts : tsupport χ ⊆ ball 0 R) :
    ∃ w : W1p μ ⊤ p, W1p.value w =ᵐ[μ] fun x ↦ χ x * logLogInterior x := by
  have hptop : p ≠ (∞ : ℝ≥0∞) := ne_top_of_le_ne_top (by simp) hp
  have hcpt : HasCompactSupport χ := HasCompactSupport.intro' (isCompact_closedBall 0 R)
    isClosed_closedBall fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦
      hx (ball_subset_closedBall (hts h))
  -- On `ball 0 R`, `log log (4 / ‖x‖)` is the value of an element of `W^{1,p}`.
  obtain ⟨v, hv, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (Omega := ⟨ball (0 : E) R, isOpen_ball⟩)
    (memLp_logLogInterior (μ := μ) hR hptop) (memLp_fderiv_logLogInterior hR hd hp)
    ((hasWeakFDerivOn_logLogInterior hd).mono fun x hx ↦ ball_subset_ball hR.le hx)
  obtain ⟨w, hw, -⟩ := W1p.exists_top_value_gradient_ae_eq_mul_sub_const hptop v hχ hcpt hts 0
  refine ⟨w, ?_⟩
  filter_upwards [hw, (ae_restrict_iff' measurableSet_ball).1 hv] with x h₁ h₂
  rw [h₁, sub_zero]
  by_cases hx : x ∈ ball (0 : E) R
  · rw [h₂ hx]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h), zero_mul, zero_mul]

/-- **An unbounded element of `W^{1,p}(E)` supported in a given ball.** In dimension `d ≥ 2`, for
every exponent `1 ≤ p ≤ d`, every point `y` and every radius `r > 0`, some `u ∈ W^{1,p}(E)`
vanishes almost everywhere outside `closedBall y r` and is not essentially bounded on any
neighbourhood of `y`. One example is `u(x) = χ(c (x - y)) log log (4 / ‖c (x - y)‖)` with
`c = 2 / r`, for a bump function `χ` equal to `1` on the closed unit ball and supported in the ball
of radius `2`. -/
theorem exists_w1p_value_eq_zero_not_memLp_top (hd : 2 ≤ finrank ℝ E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≤ finrank ℝ E) (y : E) {r : ℝ} (hr : 0 < r) :
    ∃ u : W1p μ ⊤ p, (∀ᵐ x ∂μ, x ∉ closedBall y r → W1p.value u x = 0) ∧
      ∀ s ∈ 𝓝 y, ¬ MemLp (W1p.value u) ∞ (μ.restrict s) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  -- A bump `χ`, equal to `1` on `closedBall 0 1` and vanishing off `ball 0 2`, times
  -- `log log (4 / ‖·‖)` is the value `G` of some `w ∈ W^{1,p}(E)`.
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨w, hwG⟩ := exists_w1p_value_ae_eq_mul_logLogInterior (μ := μ) hd hp χ.contDiff
    (by norm_num : (3 : ℝ) < 4)
    (by simpa [χ.tsupport_eq] using closedBall_subset_ball (by norm_num : (2 : ℝ) < 3))
  set G : E → ℝ := fun x ↦ χ x * logLogInterior x
  -- Dilating by `c = 2 / r` and translating by `y` gives `u` with value `G (c • (x - y))`.
  set c : ℝ := 2 / r
  have hc : c ≠ 0 := by positivity
  let u₁ : W1p μ ⊤ p := W1p.compSMulL μ hc (U := ⊤) (V := ⊤) (by simp) w
  let u : W1p μ ⊤ p := W1p.translate (Omega := ⊤) (V := ⊤) (h := -y) (by simp [MapsTo]) u₁
  have hu₁ : W1p.value u₁ =ᵐ[μ] fun x ↦ G (c • x) := by
    have h := W1p.value_compSMulL_ae hc (U := ⊤) (V := ⊤) (by simp) w
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    exact h.trans ((Measure.quasiMeasurePreserving_smul μ hc).ae_eq_comp hwG)
  have hval : W1p.value u =ᵐ[μ] fun x ↦ G (c • (x + -y)) := by
    have h := W1p.value_translate_ae (Omega := ⊤) (V := ⊤) (h := -y) (by simp [MapsTo]) u₁
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    exact h.trans ((measurePreserving_add_right μ (-y)).quasiMeasurePreserving.ae_eq_comp hu₁)
  -- The norm of `c • (x - y)` is `c` times the distance from `x` to `y`.
  have hnorm (x : E) : ‖c • (x + -y)‖ = c * dist x y := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← sub_eq_add_neg, ← dist_eq_norm]
  refine ⟨u, ?_, fun s hs hmem ↦ ?_⟩
  · -- Outside `closedBall y r`, the dilated point `c • (x - y)` lies outside `ball 0 2`.
    filter_upwards [hval] with x hx hxr
    rw [mem_closedBall, not_le] at hxr
    have hχ0 : χ (c • (x + -y)) = 0 := Function.notMem_support.1 fun h ↦ by
      rw [χ.support_eq, mem_ball_zero_iff, hnorm] at h
      exact h.not_ge ((div_mul_cancel₀ 2 hr.ne').symm.le.trans (by gcongr))
    rw [hx]
    simp only [G, hχ0, zero_mul]
  -- Near `y`, the value of `u` is `log log (4 / ‖c • (x - y)‖)`, which tends to `∞` at `y`.
  have hdil : Tendsto (fun x ↦ c • (x + -y)) (𝓝[≠] y) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.smul (continuous_id.add continuous_const)).tendsto'
      y 0 (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx ↦
        smul_ne_zero hc (by rwa [← sub_eq_add_neg, sub_ne_zero])⟩
  have htend : Tendsto (fun x ↦ ‖G (c • (x + -y))‖) (𝓝[≠] y) atTop := by
    refine (tendsto_norm_atTop_atTop.comp (tendsto_logLogInterior.comp hdil)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds y (half_pos hr))] with x hx
    have hx1 : c • (x + -y) ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, hnorm]
      calc c * dist x y ≤ c * (r / 2) := by gcongr; exact (mem_ball.1 hx).le
        _ = 1 := by simp only [c]; field_simp
    simp only [Function.comp_apply, G, χ.one_of_mem_closedBall hx1, one_mul]
  exact not_memLp_top_of_tendsto_norm_nhdsNE_atTop hs htend (hmem.ae_eq (ae_restrict_of_ae hval))

end InnerProductSpace

/-! ### The plane -/

section Plane

/-- **`log log (4 / ‖z‖)` is in the local class `W^{1,p}` for `p ≤ 2`.** On every subset of the
disc `ball 0 4` the function `u(z) = log log (4 / ‖z‖)`, unbounded at the origin, lies in the
local Sobolev class `W^{1,p}` for every exponent `p ≤ 2`. -/
theorem memWkpLoc_logLogInterior {p : ℝ≥0∞} {U : Set ℂ} (hp : p ≤ 2)
    (hU : U ⊆ ball (0 : ℂ) 4) : MemWkpLoc p U 1 logLogInterior := by
  have h2 : MemWkpLoc 2 (ball (0 : ℂ) 4) 1 logLogInterior :=
    (memWkpLoc_succ_iff_of_isOpen (Ω := ⟨ball (0 : ℂ) 4, isOpen_ball⟩)).2
      ⟨memLpLoc_ball_iff.2 fun _ hR => memLp_logLogInterior hR ENNReal.ofNat_ne_top, _,
        hasWeakFDerivOn_logLogInterior (by simp),
        memWkpLoc_zero_iff.2 (memLpLoc_ball_iff.2 fun _ hR =>
          memLp_fderiv_logLogInterior hR (by simp) (by simp))⟩
  exact (h2.mono_exponent hp).mono hU

/-- **The translated profile `log log (4 / ‖1 - z‖)` is in the local class `W^{1,p}` for
`p ≤ 2`** on every subset of the disc `ball 1 4`, by translating `memWkpLoc_logLogInterior`. -/
theorem memWkpLoc_logLogTraceExample {p : ℝ≥0∞} {U : Set ℂ} (hp : p ≤ 2)
    (hU : U ⊆ ball (1 : ℂ) 4) : MemWkpLoc p U 1 logLogTraceExample := by
  refine MemWkpLoc.mono ?_ hU
  have hmaps : MapsTo (fun z : ℂ ↦ (ContinuousLinearEquiv.refl ℝ ℂ) z + -1)
      (ball (1 : ℂ) 4) (ball (0 : ℂ) 4) := by
    intro z hz
    simpa only [ContinuousLinearEquiv.refl_apply, mem_ball, dist_zero_right, ← sub_eq_add_neg,
      dist_eq_norm, sub_zero] using hz
  have h := (memWkpLoc_logLogInterior (p := p) (U := ball (0 : ℂ) 4) hp Subset.rfl)
    |>.comp_continuousLinearEquiv_add (ContinuousLinearEquiv.refl ℝ ℂ) (-1) hmaps
  convert h using 1
  funext z
  rw [logLogTraceExample_def, logLogInterior_def, ContinuousLinearEquiv.refl_apply,
    ← sub_eq_add_neg, norm_sub_rev]

/-- **For `p ≤ 2` some member of the local class `W^{1,p}` has no continuous representative.**
For every `p ≤ 2` and every planar set `U` with nonempty interior, some function in the local
class `W^{1,p}` of `U` agrees almost everywhere on `U` with no function continuous on `U`; one
example is `u(z - z₀) = log log (4 / ‖z - z₀‖)`, cut off by a bump function about a point `z₀` of
the interior of `U`. For `p > 2` and `U` open, Morrey's inequality
`TauCeti.MemWkpLoc.continuousOn_preciseRepresentative` gives a continuous representative. -/
theorem exists_memWkpLoc_one_forall_ae_eq_not_continuousOn {p : ℝ≥0∞} {U : Set ℂ} (hp : p ≤ 2)
    (hU : (interior U).Nonempty) :
    ∃ f : ℂ → ℝ, MemWkpLoc p U 1 f ∧
      ∀ g : ℂ → ℝ, g =ᵐ[volume.restrict U] f → ¬ ContinuousOn g U := by
  obtain ⟨z₀, hz₀⟩ := hU
  -- The translate `u(z - z₀)` lies in the local class of `ball z₀ 4`.
  have htr : MemWkpLoc p (ball z₀ 4) 1 fun z => logLogInterior (z - z₀) := by
    have h := (memWkpLoc_logLogInterior hp subset_rfl).comp_continuousLinearEquiv_add
      (ContinuousLinearEquiv.refl ℝ ℂ) (-z₀) (U := ball z₀ 4) fun z hz => by
        simpa [← sub_eq_add_neg, mem_ball, dist_eq_norm] using hz
    simpa only [ContinuousLinearEquiv.coe_refl', id, ← sub_eq_add_neg] using h
  -- Cut it off by a bump function equal to `1` on `closedBall z₀ 1`, supported in `ball z₀ 4`.
  let χ : ContDiffBump z₀ := ⟨1, 2, one_pos, one_lt_two⟩
  have hsupp : tsupport χ ⊆ interior (ball z₀ 4) := by
    rw [χ.tsupport_eq, isOpen_ball.interior_eq]
    exact closedBall_subset_ball (by norm_num [χ])
  have hf := htr.contDiff_smul_of_tsupport_subset (χ.contDiff (n := 1)) (by simp) hsupp
  refine ⟨fun z => χ z • logLogInterior (z - z₀), hf.mono (subset_univ U), fun g hg hc => ?_⟩
  have hU0 : U ∈ 𝓝 z₀ := mem_interior_iff_mem_nhds.1 hz₀
  refine not_continuousAt_of_tendsto_of_ae_eq ?_ (disjoint_nhds_atTop _) hU0 hg
    (hc.continuousAt hU0)
  have hsub : Tendsto (fun z => z - z₀) (𝓝[≠] z₀) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto' z₀ 0
      (sub_self z₀)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz => sub_ne_zero.2 hz⟩
  refine (tendsto_logLogInterior.comp hsub).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z₀ one_pos)] with z hz
  rw [Function.comp_apply, χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]

end Plane

end TauCeti
