/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Convexity of moment-generating functions

The moment-generating function is strictly convex on its domain of exponential integrability
unless the random variable vanishes almost everywhere. This includes nonzero constant random
variables. Restricting to the integrability domain avoids the zero value assigned by the Bochner
integral outside that domain. The cumulant-generating function is convex on the same domain, by
Hölder's inequality. These shape properties control solutions of exponential-moment equations.

We also prove continuity on closed intervals of exponential integrability, so that under a
probability measure a negative exponential moment makes the cumulant-generating function tend to
`0` at `0⁻`, and identify the right derivative at zero with the mean. The latter requires only a
positive exponential moment, so it applies when zero is a boundary point of the integrability
domain. Under a nonzero measure, the cumulant-generating function of an almost surely positive
variable has positive derivative at every interior point of the integrability domain.

Two further results concern derivatives on this domain.

* `TauCeti.monotoneOn_deriv_cgf` gives monotonicity of the derivative of the cumulant
  generating function, by the second derivative formula for the tilted variance.
* `Filter.Frequently.integrable_of_le_deriv_mgf` recovers integrability of the variable from
  a lower bound on the derivative of the moment-generating function along a sequence of
  positive rates in its integrability domain tending to zero.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- A moment-generating function is strictly convex on its integrability domain whenever the
random variable is not almost surely zero. No finiteness assumption on the measure is needed. -/
theorem strictConvexOn_mgf (hX : ¬ X =ᵐ[μ] 0) :
    StrictConvexOn ℝ (integrableExpSet X μ) (mgf X μ) := by
  refine ⟨convex_integrableExpSet, ?_⟩
  intro s hs t ht hst a b ha hb hab
  have hi := convex_integrableExpSet hs ht ha.le hb.le hab
  have hj := (hs.const_mul a).add (ht.const_mul b)
  have hle : (fun ω ↦ exp ((a • s + b • t) * X ω)) ≤ᵐ[μ]
      (fun ω ↦ a * exp (s * X ω) + b * exp (t * X ω)) := by
    filter_upwards with ω
    simpa only [smul_eq_mul, add_mul, mul_assoc] using
      convexOn_exp.2 (mem_univ (s * X ω)) (mem_univ (t * X ω)) ha.le hb.le hab
  have hne : (∫ ω, exp ((a • s + b • t) * X ω) ∂μ) ≠
      ∫ ω, (a * exp (s * X ω) + b * exp (t * X ω)) ∂μ := by
    intro heq
    have heqae := (integral_eq_iff_of_ae_le hi hj hle).mp heq
    apply hX
    filter_upwards [heqae] with ω hω
    by_contra hx
    have hst' : s * X ω ≠ t * X ω := fun h ↦ hst (mul_right_cancel₀ hx h)
    have hlt := strictConvexOn_exp.2 (mem_univ (s * X ω)) (mem_univ (t * X ω))
      hst' ha hb hab
    simp only [smul_eq_mul, ← mul_assoc, ← add_mul] at hlt
    exact hlt.ne hω
  have hlt := lt_of_le_of_ne (integral_mono_ae hi hj hle) hne
  simp only [Pi.add_apply] at hlt
  rw [integral_add (hs.const_mul a) (ht.const_mul b), integral_const_mul,
    integral_const_mul] at hlt
  exact hlt

/-- The cumulant-generating function is convex on the domain of exponential integrability. This is
Hölder's inequality `M(a s + b t) ≤ M(s)^a M(t)^b` for the moment-generating function `M`. No
finiteness assumption on the measure is needed. -/
theorem convexOn_cgf : ConvexOn ℝ (integrableExpSet X μ) (cgf X μ) := by
  refine ⟨convex_integrableExpSet, fun s hs t ht a b ha hb hab ↦ ?_⟩
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have hu := convex_integrableExpSet hs ht ha hb hab
  have hofReal {u : ℝ} (hu : u ∈ integrableExpSet X μ) :
      ENNReal.ofReal (mgf X μ u) = ∫⁻ ω, ENNReal.ofReal (exp (u * X ω)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hu (.of_forall fun _ ↦ (exp_pos _).le)
  have heq (ω : Ω) : ENNReal.ofReal (exp (s * X ω)) ^ a * ENNReal.ofReal (exp (t * X ω)) ^ b =
      ENNReal.ofReal (exp ((a • s + b • t) * X ω)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le ha,
      ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hb, ← ENNReal.ofReal_mul (by positivity),
      ← exp_mul, ← exp_mul, ← exp_add, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hholder : ENNReal.ofReal (mgf X μ (a • s + b • t)) ≤
      ENNReal.ofReal (mgf X μ s ^ a * mgf X μ t ^ b) :=
    calc ENNReal.ofReal (mgf X μ (a • s + b • t))
        = ∫⁻ ω, ENNReal.ofReal (exp (s * X ω)) ^ a * ENNReal.ofReal (exp (t * X ω)) ^ b ∂μ := by
          rw [hofReal hu]
          exact lintegral_congr fun ω ↦ (heq ω).symm
      _ ≤ (∫⁻ ω, ENNReal.ofReal (exp (s * X ω)) ∂μ) ^ a *
            (∫⁻ ω, ENNReal.ofReal (exp (t * X ω)) ∂μ) ^ b :=
          ENNReal.lintegral_mul_norm_pow_le hs.aemeasurable.ennreal_ofReal
            ht.aemeasurable.ennreal_ofReal ha hb hab
      _ = ENNReal.ofReal (mgf X μ s ^ a * mgf X μ t ^ b) := by
          rw [← hofReal hs, ← hofReal ht, ENNReal.ofReal_rpow_of_nonneg mgf_nonneg ha,
            ENNReal.ofReal_rpow_of_nonneg mgf_nonneg hb,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg mgf_nonneg a)]
  have hps := mgf_pos' hμ.out hs
  have hpt := mgf_pos' hμ.out ht
  simp only [cgf, smul_eq_mul]
  rw [← Real.log_rpow hps, ← Real.log_rpow hpt, ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (mgf_pos' hμ.out hu)
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hholder)

/-- The derivative of the cumulant generating function is nondecreasing in the interior
of the domain of exponential integrability. -/
theorem monotoneOn_deriv_cgf :
    MonotoneOn (deriv (cgf X μ)) (interior (integrableExpSet X μ)) := by
  have hd : DifferentiableOn ℝ (deriv (cgf X μ)) (interior (integrableExpSet X μ)) :=
    fun _ hx ↦ (analyticAt_cgf hx).deriv.differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg convex_integrableExpSet.interior hd.continuousOn
    (hd.mono interior_subset) fun x hx ↦ ?_
  rw [← iteratedDeriv_one (f := cgf X μ), ← iteratedDeriv_succ,
    iteratedDeriv_two_cgf_eq_integral (interior_subset hx)]
  exact div_nonneg (integral_nonneg fun _ ↦ by positivity) mgf_nonneg

/-- A lower bound on the derivative of the MGF at rates in its integrability domain
arbitrarily close to zero from the right forces the variable to be integrable, even without
a negative exponential moment. -/
theorem _root_.Filter.Frequently.integrable_of_le_deriv_mgf {b : ℝ}
    (h : ∃ᶠ s in 𝓝[>] (0 : ℝ), s ∈ integrableExpSet X μ ∧ b ≤ deriv (mgf X μ) s) :
    Integrable X μ := by
  have hnear {t : ℝ} (ht : 0 < t) : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 t :=
    eventually_mem_set.2 (Ioo_mem_nhdsGT ht)
  obtain ⟨t, ⟨ht, _⟩, ht₀⟩ := (h.and_eventually eventually_mem_nhdsWithin).exists
  obtain ⟨u, hu, hb⟩ := exists_seq_forall_of_frequently (h.and_eventually (hnear (mem_Ioi.1 ht₀)))
  -- Each chosen rate lies strictly between two rates with exponential moments.
  have hi (n : ℕ) : u n ∈ interior (integrableExpSet X μ) := by
    obtain ⟨s, ⟨hs, _⟩, _, hsu⟩ := (h.and_eventually (hnear (hb n).2.1)).exists
    exact (integrable_of_mem_integrableExpSet hs).Ioo_subset_interior_integrableExpSet
      (integrable_of_mem_integrableExpSet ht) ⟨hsu, (hb n).2.2⟩
  let D (s : ℝ) (x : Ω) := X x * exp (s * X x)
  have hD (n : ℕ) : Integrable (D (u n)) μ := by
    simpa only [D, pow_one] using
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet (hi n) 1
  -- The integrands of the derivatives decrease to X as the rate decreases to zero.
  have hlim : Integrable (D (u 0) - X) μ := by
    refine integrable_of_tendsto_of_integral_le (l := atTop)
      (F := fun n ↦ D (u 0) - D (u n)) (D := (∫ x, D (u 0) x ∂μ) - b)
      (.of_forall fun n ↦ (hD 0).sub (hD n)) ?_ ?_ ?_
    · filter_upwards [hu.eventually (hnear (hb 0).2.1)] with n hn
      filter_upwards with x
      simp only [Pi.zero_apply, Pi.sub_apply, sub_nonneg, D]
      rcases le_total 0 (X x) with hx | hx
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.2
          (mul_le_mul_of_nonneg_right hn.2.le hx)) hx
      · exact mul_le_mul_of_nonpos_left (exp_le_exp.2
          (mul_le_mul_of_nonpos_right hn.2.le hx)) hx
    · filter_upwards with x
      have hc : Continuous (fun s ↦ D (u 0) x - D s x) := by unfold D; fun_prop
      simpa only [Pi.sub_apply, Function.comp_def, D, zero_mul, exp_zero, mul_one] using
        (hc.tendsto 0).comp (hu.mono_right nhdsWithin_le_nhds)
    · refine Frequently.of_forall fun n ↦ ?_
      rw [integral_sub' (hD 0) (hD n), sub_le_sub_iff_left]
      simpa only [deriv_mgf (hi n), D] using (hb n).1.2
  simpa only [sub_sub_cancel] using (hD 0).sub hlim

/-- Exponential integrability at the endpoints gives continuity of the moment-generating
function on the entire closed interval, including its boundary. -/
theorem continuousOn_mgf_Icc {a b : ℝ}
    (ha : Integrable (fun ω ↦ exp (a * X ω)) μ)
    (hb : Integrable (fun ω ↦ exp (b * X ω)) μ) :
    ContinuousOn (mgf X μ) (Icc a b) := by
  intro t _
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ exp (a * X ω) + exp (b * X ω))
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (integrable_exp_mul_of_le_of_le ha hb hu.1 hu.2).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards with ω
    simp only [norm_eq_abs, abs_exp]
    by_cases hω : 0 ≤ X ω
    · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu.2 hω)).trans
        (le_add_of_nonneg_left (exp_nonneg _))
    · exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_right hu.1 (le_of_not_ge hω))).trans
        (le_add_of_nonneg_right (exp_nonneg _))
  · exact ha.add hb
  · filter_upwards with ω using (by fun_prop :
      ContinuousWithinAt (fun u : ℝ ↦ exp (u * X ω)) (Icc a b) t)

/-- Under a probability measure, a single negative exponential moment makes the
cumulant-generating function tend to `cgf X μ 0 = 0` from the left, even when `0` is a boundary
point of the integrability domain. -/
theorem tendsto_cgf_nhdsLT_zero [IsProbabilityMeasure μ] {a : ℝ} (ha : a < 0)
    (hX : Integrable (fun ω ↦ exp (a * X ω)) μ) :
    Tendsto (cgf X μ) (𝓝[<] 0) (𝓝 0) := by
  have hm : ContinuousWithinAt (mgf X μ) (Iio 0) 0 :=
    (continuousOn_mgf_Icc hX (by simp) 0 ⟨ha.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT ha) Ioo_subset_Icc_self)
  have hcgf : cgf X μ = fun t ↦ log (mgf X μ t) := funext fun t ↦ by rw [cgf]
  simpa [hcgf] using hm.tendsto.log (by simp)

/-- Under a nonzero measure, the cumulant-generating function of an almost surely positive
variable has positive derivative at every interior point of the exponential-integrability domain:
the derivative is the mean of the exponentially tilted law. -/
theorem deriv_cgf_pos [NeZero μ] (hX : ∀ᵐ ω ∂μ, 0 < X ω) {t : ℝ}
    (ht : t ∈ interior (integrableExpSet X μ)) : 0 < deriv (cgf X μ) t := by
  have hint := integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 1
  simp only [pow_one] at hint
  rw [deriv_cgf ht]
  refine div_pos ?_ (mgf_pos_iff.2 (interior_subset ht))
  have hpos : ∀ᵐ ω ∂μ, 0 < X ω * exp (t * X ω) := hX.mono fun _ h ↦ mul_pos h (exp_pos _)
  refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hint).2 ?_
  refine (measure_mono_ae (s := univ) (hpos.mono fun _ h _ ↦ h.ne')).trans_lt' ?_
  rw [Measure.measure_univ_pos]
  exact NeZero.ne μ

/-- If the random variable is integrable and has an exponential moment at a positive rate,
the right derivative of its moment-generating function at zero is its mean. This does not
require exponential integrability at any negative rate. -/
theorem hasDerivWithinAt_mgf_zero [IsFiniteMeasure μ] (hX : Integrable X μ)
    {r : ℝ} (hr : 0 < r) (hexp : Integrable (fun ω ↦ exp (r * X ω)) μ) :
    HasDerivWithinAt (mgf X μ) (∫ ω, X ω ∂μ) (Ici 0) 0 := by
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr)] with t ht htr
    exact ⟨ht, htr.le⟩
  have hlim : Tendsto (fun t : ℝ ↦ ∫ ω, (exp (t * X ω) - 1) / t ∂μ)
      (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ |X ω| + |(exp (r * X ω) - 1) / r|)
    · filter_upwards [hevent] with t ht
      exact (((integrable_exp_mul_of_nonneg_of_le hexp ht.1.le ht.2).sub
        (integrable_const 1)).div_const t).aestronglyMeasurable
    · filter_upwards [hevent] with t ht
      filter_upwards with ω
      have hc : ConvexOn ℝ univ (fun t : ℝ ↦ exp (t * X ω)) := by
        simpa only [preimage_univ, Function.comp_def, LinearMap.mul_apply', mul_comm] using
          convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (X ω))
      have hu := hc.monotoneOn_slope_gt (mem_univ 0) ⟨mem_univ t, ht.1⟩
        ⟨mem_univ r, hr⟩ ht.2
      simp only [slope_def_field, zero_mul, exp_zero, sub_zero] at hu
      have hl : X ω ≤ (exp (t * X ω) - 1) / t :=
        (le_div_iff₀ ht.1).mpr (by nlinarith [add_one_le_exp (t * X ω)])
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [neg_abs_le (X ω), abs_nonneg ((exp (r * X ω) - 1) / r)]
      · linarith [le_abs_self ((exp (r * X ω) - 1) / r), abs_nonneg (X ω)]
    · exact hX.abs.add (((hexp.sub (integrable_const 1)).div_const r).abs)
    · filter_upwards with ω
      have hd := ((hasDerivAt_id (0 : ℝ)).mul_const (X ω)).exp
      simpa [div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have heq : (fun t : ℝ ↦ ∫ ω, (exp (t * X ω) - 1) / t ∂μ) =ᶠ[𝓝[>] 0]
      slope (mgf X μ) 0 := by
    filter_upwards [hevent] with t ht
    rw [integral_div, integral_sub
      (integrable_exp_mul_of_nonneg_of_le hexp ht.1.le ht.2) (integrable_const 1)]
    simp [slope_def_field, mgf]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simpa only [Ici_sdiff_left] using hlim.congr' heq

end TauCeti
