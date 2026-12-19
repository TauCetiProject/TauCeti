/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Telegraph.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistribIndep
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# The first-switch equation of the telegraph process

Let the holding times `T 0, T 1, …` be independent with the exponential law of rate `a`, and let
`X^c` be the position of the telegraph process with speed `c` and initial sign `1`
(`TauCeti.Probability.telegraphPosition c (fun _ ↦ 1) T`). Conditioning on the first switch time
`T 0` gives, for a bounded measurable `f`, real `c`, `x` and a time `t ≥ 0`,

`E f(x + X^c_t) = e^(-at) f(x + ct) + ∫₀ᵗ a e^(-as) E f(x + cs + X^(-c)_(t-s)) ds`.

Before the first switch the particle moves at velocity `c`, which gives the first term, the
contribution of the event `{T 0 > t}` of probability `e^(-at)`. If the first switch happens at a
time `s ≤ t`, the particle is at `cs` and then moves as the telegraph process with speed `-c`
driven by the remaining holding times `T 1, T 2, …`
(`TauCeti.Probability.telegraphPosition_eq_add_telegraphPosition_sub`). These are independent of
`T 0` and have the law of the whole sequence, and `T 0` has density `a e^(-as)`, which gives the
second term.

This renewal equation in the time variable is the starting point of Kac's derivation of the
telegraph equation: differentiating it in `t` gives the first-order system satisfied by
`u_(±c)(t, x) = E f(x + X^(±c)_t)` (`TauCeti.Probability.Process.Telegraph.KacSystem`).

## Main statements

* `TauCeti.Probability.integral_comp_telegraphPosition_eq`: the first-switch equation.
* `TauCeti.Probability.integral_comp_telegraphPosition_eq_of_continuous`: the same equation for a
  continuous `f`, which need not be bounded, since only its values on the bounded interval
  `[x - |c| t, x + |c| t]` enter.

## References

* Mark Kac, *A stochastic model related to the telegrapher's equation*, Rocky Mountain J. Math.
  4 (1974), no. 3, 497–510.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {a : ℝ≥0}

/-- The value of `f (x + X^c_t)` on a path whose first switch happens at time `p.1` and whose
remaining holding times are `p.2`. -/
private def firstSwitchValue (f : ℝ → ℝ) (c x t : ℝ) (p : ℝ × (ℕ → ℝ≥0)) : ℝ :=
  if t < p.1 then f (x + c * t) else
    f (x + c * p.1 + telegraphPosition (-c) (fun _ ↦ 1) (fun n w ↦ w n) (t - p.1) p.2)

private theorem measurable_firstSwitchValue {f : ℝ → ℝ} (hf : Measurable f) (c x t : ℝ) :
    Measurable (firstSwitchValue f c x t) := by
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
    (hf.comp ((measurable_const.add (measurable_const.mul measurable_fst)).add ?_))
  exact (measurable_uncurry_telegraphPosition (fun n ↦ measurable_pi_apply n)
    measurable_const).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)

private theorem norm_firstSwitchValue_le {f : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) (c x t : ℝ)
    (p : ℝ × (ℕ → ℝ≥0)) : ‖firstSwitchValue f c x t p‖ ≤ M := by
  simp only [firstSwitchValue, Real.norm_eq_abs]
  split_ifs <;> exact hM _

/-- Averaging over the holding times after a first switch at time `y`: for `y > t` the value is
`f (x + c t)`, and for `y ≤ t` it is the expectation of `f` at the position of the telegraph
process with speed `-c`, shifted by `x + c y`, at time `t - y`. -/
private theorem integral_firstSwitchValue [IsProbabilityMeasure P] (hT : ∀ n, Measurable (T n))
    {f : ℝ → ℝ}
    (hf : Measurable f) (c x t y : ℝ) :
    ∫ w, firstSwitchValue f c x t (y, w) ∂P.map (fun ω n ↦ T n ω) =
      if t < y then f (x + c * t) else
        ∫ ω, f (x + c * y + telegraphPosition (-c) (fun _ ↦ 1) T (t - y) ω) ∂P := by
  rw [integral_map (f := fun w ↦ firstSwitchValue f c x t (y, w))
    (Measurable.of_eval hT).aemeasurable
    ((measurable_firstSwitchValue hf c x t).comp measurable_prodMk_left).aestronglyMeasurable]
  simp only [firstSwitchValue]
  split_ifs
  · simp
  · simp_rw [← telegraphPosition_comp (-c) (fun _ ↦ 1) (fun n (w : ℕ → ℝ≥0) ↦ w n)
      (fun ω n ↦ T n ω)]

/-- Conditioning on the first switch: `E f(x + X^c_t)` is the integral of `firstSwitchValue`
against the law of the first holding time times the law of the whole sequence. -/
private theorem integral_comp_telegraphPosition_eq_integral_integral (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (c x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ ω, f (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P =
      ∫ y, ∫ w, firstSwitchValue f c x t (y, w) ∂P.map (fun ω n ↦ T n ω) ∂expMeasure a := by
  have := hindep.isProbabilityMeasure
  have hid (n : ℕ) : IdentDistrib (T n) (T 0) P P := (hlaw n).identDistrib_nnreal (hlaw 0)
  have hind := (hindep.indepFun_zero_succ hT).comp measurable_coe_nnreal_real measurable_id
  have hmap : P.map (fun ω n ↦ T (n + 1) ω) = P.map (fun ω n ↦ T n ω) :=
    (IdentDistrib.pi (fun n ↦ (hid (n + 1)).trans (hid n).symm)
      (hindep.precomp (add_left_injective 1)) hindep).map_eq
  have hU : AEMeasurable (fun ω n ↦ T (n + 1) ω) P :=
    (Measurable.of_eval fun n ↦ hT (n + 1)).aemeasurable
  -- Pathwise, `f (x + X^c_t)` is determined by the first holding time and the remaining ones.
  have hpath : ∀ᵐ ω ∂P, f (x + telegraphPosition c (fun _ ↦ 1) T t ω) =
      firstSwitchValue f c x t ((T 0 ω : ℝ), fun n ↦ T (n + 1) ω) := by
    filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw] with ω hω
    simp only [firstSwitchValue]
    split_ifs with h
    · rw [telegraphPosition_of_nonneg_of_le c _ T ht h.le, mul_one]
    · rw [telegraphPosition_eq_add_telegraphPosition_sub c _ T hω (not_lt.1 h),
        telegraphPosition_comp (-c) (fun _ ↦ 1) (fun n (w : ℕ → ℝ≥0) ↦ w n)
          (fun ω n ↦ T (n + 1) ω)]
      ring_nf
  have hm := measurable_firstSwitchValue hf c x t
  rw [integral_congr_ae hpath, ← (hlaw 0).map_eq, ← hmap,
    ← integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ (norm_firstSwitchValue_le hM c x t))),
    ← (indepFun_iff_map_prod_eq_prod_map_map (hlaw 0).aemeasurable hU).1 hind,
    integral_map ((hlaw 0).aemeasurable.prodMk hU) hm.aestronglyMeasurable]

/-- **The first-switch equation.** For independent exponential holding times of rate `a`, the
initial sign `1`, a bounded measurable `f`, real `c`, `x` and a time `t ≥ 0`,
`E f(x + X^c_t) = e^(-at) f(x + ct) + ∫₀ᵗ a e^(-as) E f(x + cs + X^(-c)_(t-s)) ds`, where `X^c`
is the position with speed `c`. -/
theorem integral_comp_telegraphPosition_eq (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    {f : ℝ → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ y, |f y| ≤ M) (c x t : ℝ) (ht : 0 ≤ t) :
    ∫ ω, f (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P =
      Real.exp (-(a * t)) * f (x + c * t) +
        ∫ s in (0 : ℝ)..t, a * Real.exp (-(a * s)) *
          ∫ ω, f (x + c * s + telegraphPosition (-c) (fun _ ↦ 1) T (t - s) ω) ∂P := by
  have := hindep.isProbabilityMeasure
  have ha : (0 : ℝ) < a := by exact_mod_cast pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_expMeasure ha
  obtain ⟨M, hM⟩ := hfb
  have hm := measurable_firstSwitchValue hf c x t
  have hK : Integrable (fun y ↦ ∫ w, firstSwitchValue f c x t (y, w) ∂P.map (fun ω n ↦ T n ω))
      (expMeasure a) :=
    Integrable.of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable M
      (ae_of_all _ fun y ↦ by
        simpa using norm_integral_le_of_norm_le_const (μ := P.map (fun ω n ↦ T n ω))
          (ae_of_all _ fun w ↦ norm_firstSwitchValue_le hM c x t (y, w)))
  -- If the first switch happens after time `t`, the particle has moved at velocity `c`.
  have hIoi : ∫ y in Ioi t, ∫ w, firstSwitchValue f c x t (y, w) ∂P.map (fun ω n ↦ T n ω)
      ∂expMeasure a = Real.exp (-(a * t)) * f (x + c * t) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ f (x + c * t))
        fun y hy ↦ by simp [integral_firstSwitchValue hT hf, mem_Ioi.1 hy],
      setIntegral_const, measureReal_Ioi_expMeasure ha, ite_eq_left ht, smul_eq_mul]
  -- If it happens at time `s ≤ t`, average the restarted process against the density of `T 0`.
  have hIic : ∫ y in Iic t, ∫ w, firstSwitchValue f c x t (y, w) ∂P.map (fun ω n ↦ T n ω)
      ∂expMeasure a = ∫ s in (0 : ℝ)..t, a * Real.exp (-(a * s)) *
        ∫ ω, f (x + c * s + telegraphPosition (-c) (fun _ ↦ 1) T (t - s) ω) ∂P := by
    rw [setIntegral_congr_fun measurableSet_Iic
        (g := fun y ↦ ∫ ω, f (x + c * y + telegraphPosition (-c) (fun _ ↦ 1) T (t - y) ω) ∂P)
        fun y hy ↦ by simp [integral_firstSwitchValue hT hf, not_lt.2 (mem_Iic.1 hy)],
      ← integral_indicator measurableSet_Iic, integral_expMeasure_eq_integral_Ioi ha]
    simp_rw [← indicator_smul_apply _ fun s ↦ (a : ℝ) * Real.exp (-(a * s)), smul_eq_mul]
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le ht]
  rw [integral_comp_telegraphPosition_eq_integral_integral hT hindep hlaw hf hM c x ht,
    ← integral_add_compl (measurableSet_Ioi (a := t)) hK, compl_Ioi, hIoi, hIic]

/-- **The first-switch equation for a continuous function.** For independent exponential holding
times of rate `a`, the initial sign `1`, a continuous `f`, real `c`, `x` and a time `t ≥ 0`,
`E f(x + X^c_t) = e^(-at) f(x + ct) + ∫₀ᵗ a e^(-as) E f(x + cs + X^(-c)_(t-s)) ds`. Every value of
`f` in this equation is taken in `[x - |c| t, x + |c| t]`, on which `f` is bounded. -/
theorem integral_comp_telegraphPosition_eq_of_continuous (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    {f : ℝ → ℝ} (hf : Continuous f) (c x t : ℝ) (ht : 0 ≤ t) :
    ∫ ω, f (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P =
      Real.exp (-(a * t)) * f (x + c * t) +
        ∫ s in (0 : ℝ)..t, a * Real.exp (-(a * s)) *
          ∫ ω, f (x + c * s + telegraphPosition (-c) (fun _ ↦ 1) T (t - s) ω) ∂P := by
  -- Replace `f` by the bounded function `f ∘ clamp`, equal to `f` on `[-R, R]`.
  set R := |x| + |c| * t
  have hR : 0 ≤ R := by positivity
  let clamp : ℝ → ℝ := fun y ↦ max (-R) (min R y)
  have hclamp (y : ℝ) (hy : |y| ≤ R) : f (clamp y) = f y := by
    rw [abs_le] at hy
    simp only [clamp, min_eq_right hy.2, max_eq_right hy.1]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) R).exists_bound_of_continuousOn hf.continuousOn
  have hbound (y : ℝ) : |f (clamp y)| ≤ M :=
    hM _ (mem_closedBall_zero_iff.2 (abs_le.2 ⟨le_max_left _ _, max_le (by linarith)
      (min_le_left _ _)⟩))
  have hfc : Continuous (f ∘ clamp) := hf.comp (by fun_prop)
  -- The positions stay in `[-R, R]`.
  have hX (c' s : ℝ) (ω : Ω) : |telegraphPosition c' (fun _ ↦ 1) T s ω| ≤ |c'| * |s| := by
    simpa using abs_telegraphPosition_le c' (fun _ ↦ 1) T s ω
  have h₁ (ω : Ω) : |x + telegraphPosition c (fun _ ↦ 1) T t ω| ≤ R := by
    have := hX c t ω
    rw [abs_of_nonneg ht] at this
    exact (abs_add_le _ _).trans (by linarith)
  have h₂ : |x + c * t| ≤ R := by
    have := abs_mul c t
    rw [abs_of_nonneg ht] at this
    exact (abs_add_le _ _).trans (by linarith)
  have h₃ (s : ℝ) (hs : s ∈ Set.uIcc 0 t) (ω : Ω) :
      |x + c * s + telegraphPosition (-c) (fun _ ↦ 1) T (t - s) ω| ≤ R := by
    rw [Set.uIcc_of_le ht] at hs
    have h := hX (-c) (t - s) ω
    rw [abs_neg, abs_of_nonneg (sub_nonneg.2 hs.2)] at h
    have hcs : |c * s| = |c| * s := by rw [abs_mul, abs_of_nonneg hs.1]
    calc _ ≤ |x| + |c * s| + |telegraphPosition (-c) (fun _ ↦ 1) T (t - s) ω| :=
          (abs_add_le _ _).trans (by linarith [abs_add_le x (c * s)])
      _ ≤ R := by rw [hcs]; nlinarith
  have key := integral_comp_telegraphPosition_eq hT hindep hlaw hfc.measurable
    ⟨M, hbound⟩ c x t ht
  simp only [Function.comp_apply] at key
  rw [integral_congr_ae (ae_of_all _ fun ω ↦ (hclamp _ (h₁ ω)).symm), key, hclamp _ h₂]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [integral_congr_ae (ae_of_all _ fun ω ↦ hclamp _ (h₃ s hs ω))]

end TauCeti.Probability
