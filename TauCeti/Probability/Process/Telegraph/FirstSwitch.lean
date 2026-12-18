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
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.HasLaw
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
`u_(±c)(t, x) = E f(x + X^(±c)_t)`.

## Main statements

* `TauCeti.Probability.integral_comp_telegraphPosition_eq`: the first-switch equation.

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

/-- The first holding time is independent of the remaining ones, and the remaining ones have the
law of the whole sequence. -/
private theorem indepFun_identDistrib_succ (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P) :
    IndepFun (fun ω ↦ (T 0 ω : ℝ)) (fun ω n ↦ T (n + 1) ω) P ∧
      P.map (fun ω n ↦ T (n + 1) ω) = P.map (fun ω n ↦ T n ω) := by
  have hid (n : ℕ) : IdentDistrib (T n) (T 0) P P := (hlaw n).identDistrib_nnreal (hlaw 0)
  have hhead : IndepFun (T 0) (fun ω n ↦ T (n + 1) ω) P := by
    have h := hindep.indepFun_set {0} (Ici 1) (by simp) hT
    exact h.comp
      (by fun_prop : Measurable (fun z : ({0} : Set ℕ) → ℝ≥0 ↦ z ⟨0, by simp⟩))
      (by fun_prop : Measurable (fun z : Ici (1 : ℕ) → ℝ≥0 ↦
        fun n ↦ z ⟨n + 1, Nat.le_add_left 1 n⟩))
  have hall : HasLaw (fun ω n ↦ T n ω) (Measure.infinitePi fun _ : ℕ ↦ P.map (T 0)) P :=
    iIndepFun.hasLaw_infinitePi (fun n ↦ (hid n).symm.hasLaw (hasLaw_map (hT 0).aemeasurable))
      hindep (Measurable.of_eval hT).aemeasurable
  have htail : HasLaw (fun ω n ↦ T (n + 1) ω)
      (Measure.infinitePi fun _ : ℕ ↦ P.map (T 0)) P :=
    iIndepFun.hasLaw_infinitePi
      (fun n ↦ (hid (n + 1)).symm.hasLaw (hasLaw_map (hT 0).aemeasurable))
      (hindep.precomp (add_left_injective 1)) (Measurable.of_eval fun n ↦ hT (n + 1)).aemeasurable
  exact ⟨hhead.comp measurable_coe_nnreal_real measurable_id, htail.map_eq.trans hall.map_eq.symm⟩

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
  obtain ⟨hind, hmap⟩ := indepFun_identDistrib_succ hT hindep hlaw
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
  -- Split according to whether the first switch happens after time `t`.
  rw [integral_comp_telegraphPosition_eq_integral_integral hT hindep hlaw hf hM c x ht,
    ← integral_add_compl (measurableSet_Ioi (a := t)) hK, compl_Ioi,
    setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ f (x + c * t))
      fun y hy ↦ by simp [integral_firstSwitchValue hT hf, mem_Ioi.1 hy],
    setIntegral_congr_fun measurableSet_Iic
      (g := fun y ↦ ∫ ω, f (x + c * y + telegraphPosition (-c) (fun _ ↦ 1) T (t - y) ω) ∂P)
      fun y hy ↦ by simp [integral_firstSwitchValue hT hf, not_lt.2 (mem_Iic.1 hy)],
    setIntegral_const, measureReal_Ioi_expMeasure ha, smul_eq_mul,
    ← integral_indicator measurableSet_Iic, integral_expMeasure_eq_integral_Ioi ha,
    intervalIntegral.integral_of_le ht, ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  simp only [ht, ↓reduceIte]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  by_cases hy : y ∈ Iic t <;> simp [hy]

end TauCeti.Probability
