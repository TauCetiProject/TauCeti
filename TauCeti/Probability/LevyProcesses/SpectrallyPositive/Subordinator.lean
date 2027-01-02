/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.RightInverse
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected
import TauCeti.Data.ENNReal.Operations
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.InfinitelyDivisible.HalfLine
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.FirstPassage
import TauCeti.Probability.Process.Filtration.StoppingTimes

/-!
# The first-passage subordinator of a spectrally positive Lévy process

Let the coordinate process on the space of real càdlàg paths be a spectrally positive Lévy process
under the law `Q`, and let `T_a` be its first-passage time strictly below `-a`. Let `Φ` be the right
inverse of its Laplace exponent (`TauCeti.logLaplaceRightInv`). Almost surely every `T_a` is finite
if and only if `Φ(0) = 0` (`TauCeti.IsSpectrallyPositive.ae_forall_firstPassageBelow_ne_top_iff`).

In this case `a ↦ T_a`, `a ≥ 0`, is a **subordinator**, a Lévy process with almost surely
nondecreasing paths (`TauCeti.IsSpectrallyPositive.isLevyProcess_firstPassageBelow`), and its
Laplace exponent is `Φ` (`TauCeti.IsSpectrallyPositive.laplaceExponent_firstPassageBelow`). Without
negative jumps the process is at `-a` at time `T_a`, so the time it needs after `T_a` to pass below
`-(a + b)` is the first-passage time below `-b` of the path restarted at `T_a`. By the strong Markov
property this time has the law of `T_b` and is independent of the past at `T_a`
(`TauCeti.IsSpectrallyPositive.strongMarkov_firstPassageBelow`).

If `Φ(0) > 0`, the time `T_a`, `a ≥ 0`, is infinite with probability `1 - e^{-a Φ(0)}`, which is
positive for `a > 0`, and the last three results do not apply.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, Corollary 3.14 and §8.1 (for the dual process `-X`).
* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, Theorem VII.1 (for the dual process `-X`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.IsSpectrallyPositive

variable {Q : Measure (Cadlag ℝ)}

/-- **Passage below every level.** Almost surely, a spectrally positive Lévy process passes strictly
below every level if and only if `Φ(0) = 0`, where `Φ(0)` is the largest zero on `[0, ∞)` of its
Laplace exponent. -/
theorem ae_forall_firstPassageBelow_ne_top_iff
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) :
    (∀ᵐ x ∂Q, ∀ a, Cadlag.firstPassageBelow a x ≠ ⊤) ↔
      logLaplaceRightInv (Q.map fun x ↦ x 1) 0 = 0 := by
  have := hQ.isLevyProcess.isProbabilityMeasure
  have hmeas (a : ℝ) : MeasurableSet {x : Cadlag ℝ | Cadlag.firstPassageBelow a x ≠ ⊤} :=
    (Cadlag.measurable_firstPassageBelow a (measurableSet_singleton ⊤)).compl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := (mem_ae_iff_prob_eq_one (hmeas 1)).1 (h.mono fun _ hx ↦ hx 1)
    rw [hQ.measure_firstPassageBelow_ne_top zero_le_one] at h1
    simpa using h1
  · have hn : ∀ᵐ x ∂Q, ∀ n : ℕ, Cadlag.firstPassageBelow n x ≠ ⊤ := ae_all_iff.2 fun n ↦
      (mem_ae_iff_prob_eq_one (hmeas n)).2 <| by
        rw [hQ.measure_firstPassageBelow_ne_top n.cast_nonneg, h, mul_zero, neg_zero, Real.exp_zero,
          ENNReal.ofReal_one]
    filter_upwards [hn] with x hx a
    obtain ⟨n, han⟩ := exists_nat_ge a
    exact ne_top_of_le_ne_top (hx n) (Cadlag.monotone_firstPassageBelow x han)

/-- **The strong Markov property at first passage below a level.** Let the coordinate process be a
spectrally positive Lévy process whose Laplace exponent has the largest zero `Φ(0) = 0`. For
`a, b ≥ 0`, the time between its first passages below `-a` and below `-(a + b)` has the law of its
first-passage time below `-b`, and it is independent of the past at the first of the two passages.
The past is taken in the right-continuous hull of any filtration `ℱ` to which the coordinate process
is adapted and such that every increment `x t - x s`, `s ≤ t`, is independent of `ℱ s`. -/
theorem strongMarkov_firstPassageBelow
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q)
    (h0 : logLaplaceRightInv (Q.map fun x ↦ x 1) 0 = 0)
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Cadlag ℝ))}
    (hℱ : StronglyAdapted ℱ fun t (x : Cadlag ℝ) ↦ x t)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun x : Cadlag ℝ ↦ x t - x s) inferInstance) (ℱ s) Q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IdentDistrib (fun x ↦ (Cadlag.firstPassageBelow (a + b) x).toReal -
        (Cadlag.firstPassageBelow a x).toReal)
      (fun x ↦ (Cadlag.firstPassageBelow b x).toReal) Q Q ∧
    Indep (.comap (fun x ↦ (Cadlag.firstPassageBelow (a + b) x).toReal -
        (Cadlag.firstPassageBelow a x).toReal) inferInstance)
      (hℱ.adapted.isStoppingTime_firstPassageBelow a).measurableSpace Q := by
  have hfin := hQ.ae_forall_firstPassageBelow_ne_top_iff.2 h0
  have hT := hℱ.adapted.isStoppingTime_firstPassageBelow a
  obtain ⟨hlaw, hind⟩ := hQ.isLevyProcess.toIsLevyProcessInLaw.strongMarkov_restart
    (Y := fun x ↦ x) hℱ hindep hT (hfin.mono fun x hx ↦ hx a)
  have hm : Measurable fun x : Cadlag ℝ ↦ (Cadlag.firstPassageBelow b x).toReal :=
    (Cadlag.measurable_firstPassageBelow b).ennreal_toReal
  have hae : (fun x ↦ (Cadlag.firstPassageBelow b (Cadlag.restart
      (WithTop.untopA (Cadlag.firstPassageBelow a x)) x)).toReal) =ᵐ[Q]
        fun x ↦ (Cadlag.firstPassageBelow (a + b) x).toReal -
          (Cadlag.firstPassageBelow a x).toReal := by
    filter_upwards [hfin, hQ.ae_apply_firstPassageBelow] with x hx hpass
    have hadd := Cadlag.firstPassageBelow_add hb fun h ↦ (hpass a ha h).1
    have hrest := (ENNReal.add_ne_top.1 (hadd ▸ hx (a + b))).2
    rw [ENNReal.untopA_eq_toNNReal (hx a), hadd, ENNReal.toReal_add (hx a) hrest,
      add_sub_cancel_left]
  exact ⟨(IdentDistrib.of_ae_eq (hm.comp_aemeasurable hlaw.aemeasurable_fst) hae).symm.trans
    (hlaw.comp hm), Indep.comap_congr_left (indep_of_indep_of_le_left hind
      (MeasurableSpace.comap_le_comap_of_eq_comp _ hm rfl)) hae⟩

/-- **First passage is a subordinator.** Let the coordinate process be a spectrally positive Lévy
process whose Laplace exponent has the largest zero `Φ(0) = 0`. Then its first-passage times
strictly below the levels `-a`, `a ≥ 0`, which are almost surely finite, form a Lévy process indexed
by `a` with almost surely nondecreasing paths. -/
theorem isLevyProcess_firstPassageBelow
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q)
    (h0 : logLaplaceRightInv (Q.map fun x ↦ x 1) 0 = 0) :
    IsLevyProcess (fun (a : ℝ≥0) (x : Cadlag ℝ) ↦ (Cadlag.firstPassageBelow a x).toReal) Q ∧
      ∀ᵐ x ∂Q, Monotone fun a : ℝ≥0 ↦ (Cadlag.firstPassageBelow a x).toReal := by
  have := hQ.isLevyProcess.isProbabilityMeasure
  have hfin := hQ.ae_forall_firstPassageBelow_ne_top_iff.2 h0
  have hℱ := (Cadlag.adapted_canonicalFiltration ℝ).stronglyAdapted
  -- Stopping times take values in `WithTop ℝ≥0`, which is `ℝ≥0∞` by definition.
  let τ : ℝ≥0 → Cadlag ℝ → WithTop ℝ≥0 := fun a x ↦ Cadlag.firstPassageBelow a x
  have hτ (a : ℝ≥0) : IsStoppingTime (Cadlag.canonicalFiltration ℝ).rightCont (τ a) :=
    hℱ.adapted.isStoppingTime_firstPassageBelow a
  have hτm : Monotone τ := fun a b hab x ↦
    Cadlag.monotone_firstPassageBelow x (NNReal.coe_le_coe.2 hab)
  have hmono : ∀ᵐ x ∂Q, Monotone fun a : ℝ≥0 ↦ (Cadlag.firstPassageBelow a x).toReal :=
    hfin.mono fun x hx a b hab ↦ ENNReal.toReal_mono (hx b) <|
      Cadlag.monotone_firstPassageBelow x (NNReal.coe_le_coe.2 hab)
  have hinc (a b : ℝ≥0) := hQ.strongMarkov_firstPassageBelow h0 hℱ
    (fun _ _ ↦ hQ.isLevyProcess.hasIndepIncrements.indep_comap_sub_canonicalFiltration
      hQ.isLevyProcess.ae_eval_zero) a.coe_nonneg b.coe_nonneg
  refine ⟨.of_ae_isCadlag (fun a ↦ (Cadlag.measurable_firstPassageBelow a).ennreal_toReal) ?_
    (fun a b ↦ by simpa only [NNReal.coe_add] using (hinc a b).1) ?_, hmono⟩
  · -- The first-passage times are adapted to the filtration of the events known at them.
    have hX : Adapted ((Cadlag.canonicalFiltration ℝ).rightCont.ofStoppingTimes τ hτ hτm)
        fun (a : ℝ≥0) (x : Cadlag ℝ) ↦ (Cadlag.firstPassageBelow a x).toReal := fun a ↦
      (Filtration.measurable_ofStoppingTimes_iff _ τ hτ hτm).2
        (ENNReal.measurable_toReal.comp (hτ a).measurable)
    refine hX.hasIndepIncrements fun a b hab ↦ ?_
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    rw [Filtration.ofStoppingTimes_apply]
    simpa only [NNReal.coe_add, Pi.sub_def] using (hinc a c).2
  · filter_upwards [hfin, hmono] with x hx hxm
    refine hxm.isCadlag fun a ↦ ?_
    exact (ENNReal.tendsto_toReal (hx a)).comp
      ((Cadlag.isRightContinuous_firstPassageBelow x).comp_monotone NNReal.coe_mono
        NNReal.continuous_coe.isRightContinuous a).tendsto

/-- **The Laplace exponent of the first-passage subordinator.** Let the coordinate process be a
spectrally positive Lévy process whose Laplace exponent has the largest zero `Φ(0) = 0`, and let `T`
be the triplet of the law of its first-passage time below `-1`. Then the subordinator of the
first-passage times has the Laplace exponent `Φ` on `[0, ∞)`, the right inverse of the Laplace
exponent of the process. -/
theorem laplaceExponent_firstPassageBelow
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q)
    (h0 : logLaplaceRightInv (Q.map fun x ↦ x 1) 0 = 0) {T : LevyTriplet}
    (hT : HasLevyTriplet (Q.map fun x ↦ (Cadlag.firstPassageBelow 1 x).toReal) T) {q : ℝ}
    (hq : 0 ≤ q) : laplaceExponent T q = logLaplaceRightInv (Q.map fun x ↦ x 1) q := by
  have hfin := hQ.ae_forall_firstPassageBelow_ne_top_iff.2 h0
  have hm : Measurable fun x : Cadlag ℝ ↦ (Cadlag.firstPassageBelow 1 x).toReal :=
    (Cadlag.measurable_firstPassageBelow 1).ennreal_toReal
  have hneg : Q.map (fun x ↦ (Cadlag.firstPassageBelow 1 x).toReal) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hm measurableSet_Iio, measure_eq_zero_iff_ae_notMem]
    exact .of_forall fun _ ↦ not_lt.2 ENNReal.toReal_nonneg
  have hT1 : ∫ x, Real.exp (-(q * (Cadlag.firstPassageBelow 1 x).toReal)) ∂Q =
      Real.exp (-laplaceExponent T q) := by
    rw [← hT.integral_exp_neg hneg hq, integral_map hm.aemeasurable (by fun_prop)]
  -- The passage time below `-1` is almost surely finite, so its transform is an integral over `Q`.
  have hΦ : ∫ x, Real.exp (-(q * (Cadlag.firstPassageBelow 1 x).toReal)) ∂Q =
      Real.exp (-(1 * logLaplaceRightInv (Q.map fun x ↦ x 1) q)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Measurable.aestronglyMeasurable (by fun_prop)),
      ← ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ← hQ.lintegral_exp_firstPassageBelow zero_le_one hq,
      Measure.restrict_eq_self_of_ae_mem (hfin.mono fun _ hx ↦ hx 1)]
  simpa using hT1.symm.trans hΦ

end TauCeti.IsSpectrallyPositive
