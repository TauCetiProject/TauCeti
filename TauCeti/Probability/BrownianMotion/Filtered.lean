/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Probability.Process.Filtration.Comp
import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Topology.MetricSpace.Pseudo.Constructions

/-!
# Pre-Brownian motion relative to a filtration

Mathlib's `ProbabilityTheory.IsPreBrownianReal` prescribes only the finite-dimensional laws of
`W`. A martingale statement needs a filtration, and the law of `W` alone does not say how `W`
interacts with it: `TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P` adds that `W` is adapted
to `ℱ` and that every increment `W_t - W_s`, `s ≤ t`, is independent of `ℱ_s`. A pre-Brownian
motion is a pre-Brownian motion relative to its own natural filtration
(`ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownianReal_natural`). Conversely, an adapted
process whose values `W_t` have law `N(0, t)` and whose increments `W_t - W_s` are independent of
`ℱ_s` is a pre-Brownian motion relative to `ℱ`
(`MeasureTheory.Adapted.isFilteredPreBrownianReal`); this is how a change of measure is shown to
produce a new Brownian motion.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal`: a pre-Brownian motion relative to a
  filtration.
* `TauCeti.Probability.IsFilteredPreBrownianReal.hasLaw_shift`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.indep_shift`, and
  `TauCeti.Probability.IsFilteredPreBrownianReal.shift`: deterministic time shifts share the full
  path-space law of `W`, have full future increment path independent of `ℱ s`, and remain filtered
  pre-Brownian relative to `ℱ.comp (monotone_id.const_add s)`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.withDensity`: a filtered
  pre-Brownian motion remains one under a probability density measurable at time `0`.
* `ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownianReal_natural`: the natural
  filtration.
* `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub_of_le`: for `s ≤ t`, the increment
  `W_t - W_s` has law `N(0, t - s)`.
* `ProbabilityTheory.IsPreBrownianReal.memLp_eval`, `ProbabilityTheory.IsPreBrownianReal.memLp_sub`
  and `ProbabilityTheory.IsPreBrownianReal.memLp_pow_sub`: the values, the increments and the powers
  of the increments have every finite `Lᵖ` moment, the latter two in either time order.
* `ProbabilityTheory.IsPreBrownianReal.integral_sq_sub_of_le` and
  `ProbabilityTheory.IsPreBrownianReal.integral_pow_four_sub`: the second moment of an increment
  (for `s ≤ t`) and its fourth moment (in either time order).
* `ProbabilityTheory.IsPreBrownianReal.integral_sq_sub_add_mul_sub`: for `s ≤ u ≤ t`, the
  mean-square error of predicting `W_u` by `W_s + θ (W_t - W_s)`.
* `ProbabilityTheory.IsPreBrownianReal.lintegral_enorm_sub_sq`: the second moment of an increment
  as an integral with values in `ℝ≥0∞`, in either time order.
* `ProbabilityTheory.IsPreBrownianReal.memLp_sq_sub_sub`: the centered square
  `(W_t - W_s)² - (t - s)` has every finite `Lᵖ` moment, in either time order.
* `ProbabilityTheory.IsPreBrownianReal.integral_sq_sub_sub_eq_zero` and
  `ProbabilityTheory.IsPreBrownianReal.integral_sq_sq_sub_sub`: for `s ≤ t`, the centered square
  has mean zero and second moment `2 (t - s)²`.
* `MeasureTheory.Adapted.isFilteredPreBrownianReal`: the characterization by Gaussian marginals
  and increments independent of the past.
* `TauCeti.Probability.isFilteredPreBrownianReal_of_forall_exists`: the criterion on finite
  horizons. It is enough that, for every `t`, the measure agrees on `ℱ t` with a measure under which
  a process equal to `W` up to time `t` is a pre-Brownian motion.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991, §2.1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `W` is a **pre-Brownian motion relative to the filtration `ℱ`** under `P`: its
finite-dimensional laws are those of Brownian motion, it is adapted to `ℱ`, and for `s ≤ t` the
increment `W t - W s` is independent of `ℱ s`. -/
structure IsFilteredPreBrownianReal (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop extends IsPreBrownianReal W P where
  /-- `W t` is `ℱ t`-measurable. -/
  adapted : Adapted ℱ W
  /-- The increment `W t - W s` is independent of `ℱ s`. -/
  indep_sub ⦃s t : ℝ≥0⦄ : s ≤ t → Indep (.comap (W t - W s) inferInstance) (ℱ s) P

/-- A random variable measurable at the left endpoint is independent of the following
Brownian increment. -/
theorem IsFilteredPreBrownianReal.indepFun_sub {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    {s t : ℝ≥0} (hst : s ≤ t) {E : Type*} [MeasurableSpace E] {Y : Ω → E}
    (hY : Measurable[ℱ s] Y) : IndepFun Y (W t - W s) P :=
  (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_left (hW.indep_sub hst).symm hY.comap_le)

namespace IsFilteredPreBrownianReal

/-- A Brownian value is independent of every random variable known at time zero. -/
theorem indepFun_eval_of_measurable_zero {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    {E : Type*} [MeasurableSpace E] {ξ : Ω → E} (hξ : Measurable[ℱ 0] ξ) (t : ℝ≥0) :
    IndepFun (W t) ξ P := by
  have h : IndepFun (W t - W 0) ξ P :=
    indep_of_indep_of_le_right (hW.indep_sub (zero_le (a := t))) hξ.comap_le
  refine h.congr ?_ Filter.EventuallyEq.rfl
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
  simp [hω]

/-- Every deterministic shifted increment path `t ↦ W (s + t) ω - W s ω` has the same full
path-space law `P.map W` as `W`. -/
theorem hasLaw_shift {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (s : ℝ≥0) :
    HasLaw (fun ω t ↦ W (s + t) ω - W s ω) (P.map (fun ω t ↦ W t ω)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hshift_ae : AEMeasurable (fun ω t ↦ W (s + t) ω - W s ω) P :=
    (measurable_pi_iff.2 fun t ↦
      (hW.adapted.measurable (i := s + t)).sub (hW.adapted.measurable (i := s))).aemeasurable
  have hW_ae : AEMeasurable (fun ω t ↦ W t ω) P :=
    (measurable_pi_iff.2 fun _ ↦ hW.adapted.measurable).aemeasurable
  refine ⟨hshift_ae, (map_eq_iff_forall_finset_map_restrict_eq hshift_ae hW_ae).2 fun I ↦ ?_⟩
  exact ((hW.toIsPreBrownianReal.shift s).hasLaw I).map_eq.trans (hW.hasLaw I).map_eq.symm

/-- At a deterministic time `s`, the entire shifted increment process `t ↦ W (s + t) - W s`
is independent of `ℱ s`. -/
theorem indep_shift {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (s : ℝ≥0) :
    Indep (.comap (fun ω t ↦ W (s + t) ω - W s ω) inferInstance) (ℱ s) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact hW.adapted.indep_comap_shift_sub hW.indep_sub s

/-- Shifting time by `s` and recentering at `W s` produces a filtered pre-Brownian motion
relative to the shifted filtration `ℱ.comp (monotone_id.const_add s)`. -/
theorem shift {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (s : ℝ≥0) :
    IsFilteredPreBrownianReal (ℱ.comp (monotone_id.const_add s))
      (fun t ω ↦ W (s + t) ω - W s ω) P where
  toIsPreBrownianReal := hW.toIsPreBrownianReal.shift s
  adapted t := by
    rw [Filtration.measurable_comp_iff]
    exact (hW.adapted (s + t)).sub ((hW.adapted s).mono (ℱ.mono le_self_add) le_rfl)
  indep_sub u v huv := by
    rw [Filtration.comp_apply]
    dsimp only [id_eq]
    have heq : ((fun ω ↦ W (s + v) ω - W s ω) - fun ω ↦ W (s + u) ω - W s ω) =
        W (s + v) - W (s + u) := funext fun ω ↦ sub_sub_sub_cancel_right _ _ _
    rw [heq]
    exact hW.indep_sub (add_le_add_right huv s)

end IsFilteredPreBrownianReal

/-- Fixed-time almost-sure equality preserves the filtered pre-Brownian property, provided
the replacement is adapted to the same filtration. Adaptedness is not inferred from a.e. equality
on a raw filtration. -/
theorem IsFilteredPreBrownianReal.congr {ℱ : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsFilteredPreBrownianReal ℱ B P) (hW : Adapted ℱ W)
    (h : ∀ t, B t =ᵐ[P] W t) : IsFilteredPreBrownianReal ℱ W P where
  toIsPreBrownianReal := hB.toIsPreBrownianReal.congr h
  adapted := hW
  indep_sub s t hst := by
    have hi : @IndepFun Ω ℝ Ω mΩ inferInstance (ℱ s) (B t - B s) id P := by
      simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hB.indep_sub hst
    have hj := hi.congr ((h t).sub (h s)) (Filter.EventuallyEq.refl ..)
    simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hj

end TauCeti.Probability

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A pre-Brownian motion is a pre-Brownian motion relative to its natural filtration: by the weak
Markov property `ProbabilityTheory.IsPreBrownianReal.indepFun_shift`, the increments after time
`s` are independent of `(B u, u ≤ s)`. -/
theorem isFilteredPreBrownianReal_natural (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) :
    IsFilteredPreBrownianReal (Filtration.natural B hmeas) B P where
  toIsPreBrownianReal := hB
  adapted t := (Filtration.stronglyAdapted_natural hmeas t).measurable
  indep_sub s t hst := by
    rw [Filtration.natural_eq_comap]
    refine indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).mp (hB.indepFun_shift s)) ?_
    have : B t - B s = (fun x : ℝ≥0 → ℝ ↦ x (t - s)) ∘ fun ω u ↦ B (s + u) ω - B s ω := by
      ext ω
      simp [add_tsub_cancel_of_le hst]
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

/-- Every natural power of a pre-Brownian increment has every finite `Lᵖ` moment, in either
time order. -/
theorem memLp_pow_sub (hB : IsPreBrownianReal B P) (s t : ℝ≥0) (n : ℕ) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (fun ω ↦ (B t ω - B s ω) ^ n) p P := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := (hB.hasLaw_eval 0).isProbabilityMeasure
    simpa only [pow_zero] using (memLp_const (μ := P) (p := p) (1 : ℝ))
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have h := (hB.hasLaw_sub t s).memLp (memLp_id_gaussianReal' (p * n) (by finiteness))
  have hpow : MemLp (fun ω ↦ ‖(B t - B s) ω‖ ^ n) p P := by
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast,
      ENNReal.mul_div_cancel_right hn' (ENNReal.natCast_ne_top n)] using
      h.norm_rpow_div (q := n) (Or.inr hn') (ENNReal.natCast_ne_top n)
  exact hpow.congr_norm (h.aestronglyMeasurable.pow n)
    (ae_of_all _ fun ω ↦ by simp [norm_pow])

/-- A pre-Brownian increment has every finite `Lᵖ` moment, in either time order. -/
theorem memLp_sub (hB : IsPreBrownianReal B P) (s t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ B t ω - B s ω) p P := by
  simpa using hB.memLp_pow_sub s t 1 hp

/-- Every natural power of a pre-Brownian value has every finite `Lᵖ` moment. -/
theorem memLp_pow_eval (hB : IsPreBrownianReal B P) (t : ℝ≥0) (n : ℕ) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (fun ω ↦ B t ω ^ n) p P := by
  refine (hB.memLp_pow_sub 0 t n hp).ae_eq ?_
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
  simp [hω]

/-- A pre-Brownian value has every finite `Lᵖ` moment. -/
theorem memLp_eval (hB : IsPreBrownianReal B P) (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (B t) p P :=
  (hB.hasLaw_eval t).memLp (memLp_id_gaussianReal' p hp)

/-- Every natural power of a pre-Brownian value is integrable. -/
theorem integrable_pow_eval (hB : IsPreBrownianReal B P) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun ω ↦ B t ω ^ n) P :=
  memLp_one_iff_integrable.mp (hB.memLp_pow_eval t n ENNReal.one_ne_top)

/-- The second moment of a pre-Brownian value is its time. -/
theorem integral_sq_eval (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    ∫ ω, B t ω ^ 2 ∂P = (t : ℝ) := by
  simpa using (hB.hasLaw_eval t).integral_sq_gaussianReal

/-- For `s ≤ t`, the increment `B t - B s` of a pre-Brownian motion has law `N(0, t - s)`. -/
theorem hasLaw_sub_of_le (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (B t - B s) (gaussianReal 0 (t - s)) P := by
  convert hB.hasLaw_sub t s using 2
  ext
  simp [Real.nnDist_eq, hst]

/-- Every natural power of a pre-Brownian increment is integrable, in either time order. -/
theorem integrable_pow_sub (hB : IsPreBrownianReal B P) (s t : ℝ≥0) (n : ℕ) :
    Integrable (fun ω ↦ (B t ω - B s ω) ^ n) P :=
  memLp_one_iff_integrable.mp (hB.memLp_pow_sub s t n ENNReal.one_ne_top)

/-- The second moment of a Brownian increment is the elapsed time. -/
theorem integral_sq_sub_of_le (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (B t ω - B s ω) ^ 2 ∂P = (t : ℝ) - s := by
  simpa [NNReal.coe_sub hst] using (hB.hasLaw_sub_of_le hst).integral_sq_gaussianReal

/-- For `s ≤ u ≤ t`, the mean-square error of predicting `B u` by `B s + θ (B t - B s)`, an affine
combination of the values at the two ends of the interval. -/
theorem integral_sq_sub_add_mul_sub (hB : IsPreBrownianReal B P)
    {s u t : ℝ≥0} (hsu : s ≤ u) (hut : u ≤ t) (θ : ℝ) :
    ∫ ω, (B u ω - (B s ω + θ * (B t ω - B s ω))) ^ 2 ∂P =
      (1 - 2 * θ) * ((u : ℝ) - s) + θ ^ 2 * ((t : ℝ) - s) := by
  have hint (a b : ℝ≥0) := hB.integrable_pow_sub b a 2
  -- The mixed product of two increments is a combination of squares of increments.
  have hsq (ω : Ω) : (B u ω - (B s ω + θ * (B t ω - B s ω))) ^ 2 =
      (1 - θ) * (B u ω - B s ω) ^ 2 + (θ ^ 2 - θ) * (B t ω - B s ω) ^ 2 +
        θ * (B t ω - B u ω) ^ 2 := by ring
  simp_rw [hsq]
  have h₁ : Integrable
      (fun ω ↦ (1 - θ) * (B u ω - B s ω) ^ 2 + (θ ^ 2 - θ) * (B t ω - B s ω) ^ 2) P :=
    ((hint u s).const_mul _).add ((hint t s).const_mul _)
  rw [integral_add h₁ ((hint t u).const_mul _), integral_add ((hint u s).const_mul _)
    ((hint t s).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    hB.integral_sq_sub_of_le hsu, hB.integral_sq_sub_of_le hut,
    hB.integral_sq_sub_of_le (hsu.trans hut)]
  ring

/-- The mean square of a Brownian increment, as an integral with values in `ℝ≥0∞`, is the distance
of the two times. -/
theorem lintegral_enorm_sub_sq (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    ∫⁻ ω, ‖B t ω - B s ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (dist s t) := by
  wlog hst : s ≤ t generalizing s t
  · simpa only [eNorm_sub_rev, dist_comm] using this t s (le_of_not_ge hst)
  rw [NNReal.dist_eq_sub_of_le hst, ← hB.integral_sq_sub_of_le hst,
    ofReal_integral_eq_lintegral_ofReal (hB.integrable_pow_sub s t 2)
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun ω ↦ Real.enorm_sq_eq_ofReal_sq _

/-- The fourth moment of a Brownian increment is three times the squared elapsed time, in either
time order. -/
theorem integral_pow_four_sub (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    ∫ ω, (B t ω - B s ω) ^ 4 ∂P = 3 * ((t : ℝ) - s) ^ 2 := by
  simpa [Real.dist_eq] using (hB.hasLaw_sub t s).integral_sub_pow_four_gaussianReal

/-- The square of a Brownian increment minus the signed time difference has every finite `Lᵖ`
moment, in either time order. This expression is centered when `s ≤ t`. -/
theorem memLp_sq_sub_sub (hB : IsPreBrownianReal B P) {s t : ℝ≥0} {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (B t ω - B s ω) ^ 2 - ((t : ℝ) - s)) p P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact (hB.memLp_pow_sub s t 2 hp).sub (memLp_const _)

/-- The centered square of a Brownian increment has mean zero. -/
theorem integral_sq_sub_sub_eq_zero (hB : IsPreBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, (B t ω - B s ω) ^ 2 - ((t : ℝ) - s) ∂P) = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [integral_sub (hB.integrable_pow_sub s t 2) (integrable_const _),
    hB.integral_sq_sub_of_le hst, integral_const]
  simp

/-- The second moment of a centered squared Brownian increment is twice the squared
length of its time interval. -/
theorem integral_sq_sq_sub_sub (hB : IsPreBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, ((B t ω - B s ω) ^ 2 - ((t : ℝ) - s)) ^ 2 ∂P) =
      2 * ((t : ℝ) - s) ^ 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have h4i := hB.integrable_pow_sub s t 4
  have h2i := hB.integrable_pow_sub s t 2
  have hexp : ∀ ω, ((B t ω - B s ω) ^ 2 - ((t : ℝ) - s)) ^ 2 =
      (B t ω - B s ω) ^ 4 - 2 * ((t : ℝ) - s) * (B t ω - B s ω) ^ 2 +
        ((t : ℝ) - s) ^ 2 := fun ω ↦ by ring
  simp_rw [hexp]
  have hsub : Integrable (fun ω ↦ (B t ω - B s ω) ^ 4 -
      2 * ((t : ℝ) - s) * (B t ω - B s ω) ^ 2) P := by
    simpa only [Pi.sub_def] using h4i.sub (h2i.const_mul (2 * ((t : ℝ) - s)))
  rw [integral_add hsub (integrable_const _),
    integral_sub h4i (h2i.const_mul _), integral_const_mul,
    hB.integral_pow_four_sub s t, hB.integral_sq_sub_of_le hst, integral_const]
  simp only [smul_eq_mul, probReal_univ, one_mul]
  ring

end ProbabilityTheory.IsPreBrownianReal

namespace MeasureTheory.Adapted

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ}

/-- An adapted process whose values `X t` have law `N(0, t)` and whose increments `X t - X s`,
`s ≤ t`, are independent of `ℱ s` is a pre-Brownian motion relative to `ℱ`. The increment laws
`N(0, t - s)` and the start at `0` follow and need not be assumed. -/
theorem isFilteredPreBrownianReal (hX : Adapted ℱ X)
    (hlaw : ∀ t, HasLaw (X t) (gaussianReal 0 t) P)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P) :
    IsFilteredPreBrownianReal ℱ X P := by
  have := (hlaw 0).isProbabilityMeasure
  exact ⟨(hX.hasIndepIncrements hindep).isPreBrownianReal_of_hasLaw hlaw, hX, hindep⟩

end MeasureTheory.Adapted

namespace TauCeti.Probability

/-- **Filtered pre-Brownian motion is a property of the finite horizons.** Suppose that for every
`t` the measure `P` agrees on `ℱ t` with a measure `Q` under which some process equal to `W` up to
time `t` is a pre-Brownian motion relative to `ℱ`. Then `W` is a pre-Brownian motion relative to `ℱ`
under `P`. -/
theorem isFilteredPreBrownianReal_of_forall_exists {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 m} {W : ℝ≥0 → Ω → ℝ}
    (h : ∀ t, ∃ (Q : Measure Ω) (V : ℝ≥0 → Ω → ℝ), IsFilteredPreBrownianReal ℱ V Q ∧
      (∀ s ≤ t, V s = W s) ∧ ∀ A, MeasurableSet[ℱ t] A → P A = Q A) :
    IsFilteredPreBrownianReal ℱ W P := by
  have hW : Adapted ℱ W := fun t ↦ by
    obtain ⟨Q, V, hV, hVW, -⟩ := h t
    exact hVW t le_rfl ▸ hV.adapted t
  refine hW.isFilteredPreBrownianReal (fun t ↦ ⟨hW.measurable.aemeasurable, ?_⟩) fun s t hst ↦ ?_
  · obtain ⟨Q, V, hV, hVW, hPQ⟩ := h t
    rw [← (hV.hasLaw_eval t).map_eq, hVW t le_rfl]
    ext S hS
    rw [Measure.map_apply hW.measurable hS, Measure.map_apply hW.measurable hS, hPQ _ (hW t hS)]
  · obtain ⟨Q, V, hV, hVW, hPQ⟩ := h t
    have hind := hV.indep_sub hst
    rw [hVW t le_rfl, hVW s hst] at hind
    have hle : MeasurableSpace.comap (W t - W s) inferInstance ≤ ℱ t :=
      ((hW t).sub ((hW s).mono (ℱ.mono hst) le_rfl)).comap_le
    rw [Indep_iff] at hind ⊢
    intro A B hA hB
    rw [hPQ _ ((hle A hA).inter (ℱ.mono hst B hB)), hPQ _ (hle A hA), hPQ _ (ℱ.mono hst B hB)]
    exact hind A B hA hB

/-- A pre-Brownian motion relative to `ℱ` remains one under every probability density which is
measurable at time `0`: such a density is independent of all increments. -/
theorem IsFilteredPreBrownianReal.withDensity {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : Ω → ℝ≥0∞} (hf : Measurable[ℱ 0] f) [IsProbabilityMeasure (P.withDensity f)] :
    IsFilteredPreBrownianReal ℱ W (P.withDensity f) := by
  have hf' (s : ℝ≥0) : Measurable[ℱ s] f := hf.mono (ℱ.mono zero_le) le_rfl
  have hle (s t : ℝ≥0) : MeasurableSpace.comap (W t - W s) inferInstance ≤ mΩ :=
    (hW.adapted.measurable.sub hW.adapted.measurable).comap_le
  refine hW.adapted.isFilteredPreBrownianReal (fun t ↦ ⟨hW.adapted.measurable.aemeasurable, ?_⟩)
    fun s t hst ↦ (hW.indep_sub hst).withDensity (hle s t) (ℱ.le s) (hf' s)
  have hind := (IndepFun_iff_Indep _ _ _).1 (hW.indepFun_eval_of_measurable_zero hf t)
  rw [← (hW.hasLaw_eval t).map_eq]
  ext S hS
  rw [Measure.map_apply hW.adapted.measurable hS, Measure.map_apply hW.adapted.measurable hS]
  exact hind.withDensity_apply hW.adapted.measurable.comap_le (hf.mono (ℱ.le 0) le_rfl).comap_le
    (comap_measurable f) ⟨S, hS, rfl⟩

end TauCeti.Probability
