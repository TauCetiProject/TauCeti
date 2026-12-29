/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MixingOfOrder
public import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.Probability.BrownianMotion.Vector.Basic
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Topology.MappingSpace.IncrementShift

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Dynamics.Ergodic.Action.Mixing.TimeMap
import TauCeti.Dynamics.Ergodic.WeakMixing.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.ContinuousMap
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.RandomField.GaussianField.Basic

/-!
# Two-sided Wiener measure and its shift

*Two-sided Wiener measure* is the law of a Brownian path `ω : ℝ → ℝ` with `ω 0 = 0` that runs in
both directions of time. It is defined on the space `BasedMap ℝ ℝ 0 0` of continuous paths starting
at `0` by gluing two independent Wiener paths at time `0`, and it is the only law under which the
values of the path form a centered Gaussian process with covariance `(|s| + |t| - |s - t|) / 2`.

The increment shift `(s +ᵥ ω) t = ω (t + s) - ω s` (`TauCeti.BasedMap.instVAddIncrementShift`)
preserves this measure, since the increments of the path are stationary. With it the path space is
the basic example of a measure-preserving flow that drives a stochastic equation.

The shift is mixing. If `A` depends on the path at the times of a finite set `I`, and `B` on the
path at the times of a finite set `J`, then `A` and `(s +ᵥ ·)⁻¹' B` are independent as soon as `s`
is large, because the increments that they depend on belong to time windows that do not overlap.
Such events form a π-system that generates the σ-algebra. Mixing implies that the shift is ergodic.

## Main definitions

* `TauCeti.twoSidedWienerMeasure`: two-sided Wiener measure.

## Main results

* `ProbabilityTheory.IsGaussianProcess.map_eq_twoSidedWienerMeasure`: two-sided Wiener measure is
  characterized by its Gaussian finite-dimensional laws.
* `TauCeti.isBrownianVector_eval_twoSidedWienerMeasure`: the two halves of the path are independent
  Brownian motions.
* `TauCeti.hasLaw_eval_twoSidedWienerMeasure`: the value of the path at time `t` is a centered
  Gaussian variable with variance `|t|`.
* `TauCeti.hasLaw_eval_sub_twoSidedWienerMeasure`,
  `TauCeti.covariance_eval_sub_twoSidedWienerMeasure`: the laws and the covariances of increments.
* An instance of `VAddInvariantMeasure`: the increment shift preserves two-sided Wiener measure.
* `TauCeti.addMixingAlong_twoSidedWienerMeasure`: the increment shift is mixing. An instance records
  that it is ergodic.
* `TauCeti.isMixingOfOrder_one_vadd_twoSidedWienerMeasure`,
  `TauCeti.ergodic_vadd_twoSidedWienerMeasure`: each time map with a nonzero time is mixing and
  ergodic.

## References

* L. Arnold, *Random Dynamical Systems*, Springer, 1998, Appendix A.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti

/-- Two paths on `[0, ∞)` glued at `0`: the first one runs forwards in time, the second one
backwards, and both are started at `0`. -/
private def gluePaths (p : Bool → C(ℝ≥0, ℝ)) : BasedMap ℝ ℝ 0 0 :=
  ⟨⟨fun t ↦ p true t.toNNReal + p false (-t).toNNReal - (p true 0 + p false 0), by fun_prop⟩,
    by simp⟩

/-- **Two-sided Wiener measure**, on the continuous paths `ω : ℝ → ℝ` with `ω 0 = 0`: the law of two
independent Wiener paths run forwards and backwards from time `0`. -/
def twoSidedWienerMeasure : Measure (BasedMap ℝ ℝ 0 0) :=
  (Measure.pi fun _ : Bool ↦ wienerMeasure).map gluePaths

/-- Gluing two paths is measurable. -/
private theorem measurable_gluePaths : Measurable gluePaths := by
  refine BasedMap.measurable_iff_eval.2 fun t ↦ ?_
  have h (i : Bool) (s : ℝ≥0) : Measurable fun p : Bool → C(ℝ≥0, ℝ) ↦ p i s :=
    (ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)
  exact ((h true _).add (h false _)).sub ((h true 0).add (h false 0))

/-- Two-sided Wiener measure is a probability measure. -/
instance : IsProbabilityMeasure twoSidedWienerMeasure := by
  unfold twoSidedWienerMeasure
  infer_instance

/-- The coordinates of the product of two Wiener measures are independent Brownian motions. -/
private theorem isPreBrownianVector_eval_pi_wienerMeasure :
    IsPreBrownianVector (fun (i : Bool) (t : ℝ≥0) (p : Bool → C(ℝ≥0, ℝ)) ↦ p i t)
      (Measure.pi fun _ ↦ wienerMeasure) :=
  isPreBrownianVector_pi fun _ ↦ isPreBrownianReal_eval_wienerMeasure

/-- The values of two glued Wiener paths form a Gaussian process. -/
private theorem isGaussianProcess_gluePaths :
    IsGaussianProcess (fun (t : ℝ) p ↦ (gluePaths p).val t)
      (Measure.pi fun _ : Bool ↦ wienerMeasure) := by
  classical
  refine isPreBrownianVector_eval_pi_wienerMeasure.isGaussianProcess.of_isGaussianProcess fun t ↦
    ⟨{(true, t.toNNReal), (false, (-t).toNNReal), (true, 0), (false, 0)},
      ContinuousLinearMap.proj ⟨(true, t.toNNReal), by simp⟩ +
        ContinuousLinearMap.proj ⟨(false, (-t).toNNReal), by simp⟩ -
        (ContinuousLinearMap.proj ⟨(true, 0), by simp⟩ +
          ContinuousLinearMap.proj ⟨(false, 0), by simp⟩), by simp [gluePaths, Finset.restrict_def]⟩

/-- Wiener paths start at `0` almost surely, so the starting values can be left out. -/
private theorem gluePaths_ae_eq (t : ℝ) :
    (fun p ↦ (gluePaths p).val t) =ᵐ[Measure.pi fun _ : Bool ↦ wienerMeasure]
      (fun p ↦ p true t.toNNReal) + fun p ↦ p false (-t).toNNReal := by
  filter_upwards [isPreBrownianVector_eval_pi_wienerMeasure.eval_zero_ae_eq_zero true,
    isPreBrownianVector_eval_pi_wienerMeasure.eval_zero_ae_eq_zero false] with p h1 h2
  simp [gluePaths, h1, h2]

/-- Under two-sided Wiener measure the values of the path form a Gaussian process. -/
theorem isGaussianProcess_eval_twoSidedWienerMeasure :
    IsGaussianProcess (fun (t : ℝ) (ω : BasedMap ℝ ℝ 0 0) ↦ ω.val t) twoSidedWienerMeasure where
  hasGaussianLaw I := by
    have hI := BasedMap.measurable_finsetRestrict (t₀ := (0 : ℝ)) (x₀ := (0 : ℝ)) I
    refine ⟨hI.aemeasurable, ?_⟩
    rw [twoSidedWienerMeasure, Measure.map_map hI measurable_gluePaths]
    exact (isGaussianProcess_gluePaths.hasGaussianLaw I).isGaussian_map

/-- Under two-sided Wiener measure the path is centered. -/
@[simp]
theorem integral_eval_twoSidedWienerMeasure (t : ℝ) :
    ∫ ω, ω.val t ∂twoSidedWienerMeasure = 0 := by
  have hv := isPreBrownianVector_eval_pi_wienerMeasure
  have := hv.isProbabilityMeasure
  rw [twoSidedWienerMeasure, integral_map measurable_gluePaths.aemeasurable
    (BasedMap.measurable_eval t).aestronglyMeasurable,
    integral_congr_ae (gluePaths_ae_eq t), integral_add'
      ((hv.memLp_two_eval true _).integrable one_le_two)
      ((hv.memLp_two_eval false _).integrable one_le_two), hv.integral_eval, hv.integral_eval,
    add_zero]

/-- Under two-sided Wiener measure the values at `s` and `t` have covariance
`(|s| + |t| - |s - t|) / 2`. -/
@[simp]
theorem covariance_eval_twoSidedWienerMeasure (s t : ℝ) :
    cov[fun ω : BasedMap ℝ ℝ 0 0 ↦ ω.val s, fun ω ↦ ω.val t; twoSidedWienerMeasure] =
      (|s| + |t| - |s - t|) / 2 := by
  have hv := isPreBrownianVector_eval_pi_wienerMeasure
  have := hv.isProbabilityMeasure
  rw [twoSidedWienerMeasure, covariance_map_fun (BasedMap.measurable_eval s).aestronglyMeasurable
    (BasedMap.measurable_eval t).aestronglyMeasurable measurable_gluePaths.aemeasurable,
    covariance_congr_ae (gluePaths_ae_eq s) (gluePaths_ae_eq t),
    covariance_add_left (hv.memLp_two_eval _ _) (hv.memLp_two_eval _ _)
      ((hv.memLp_two_eval _ _).add (hv.memLp_two_eval _ _)),
    covariance_add_right (hv.memLp_two_eval _ _) (hv.memLp_two_eval _ _) (hv.memLp_two_eval _ _),
    covariance_add_right (hv.memLp_two_eval _ _) (hv.memLp_two_eval _ _) (hv.memLp_two_eval _ _)]
  simp only [hv.covariance_fun_eval, Real.coe_toNNReal']
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht <;>
    rcases le_total s t with hst | hst <;>
    simp [abs_of_nonneg, abs_of_nonpos, hs, ht, hst] <;> linarith

/-- **Uniqueness of two-sided Wiener measure.** A random path `F` with `F 0 = 0` whose values form
a centered Gaussian process with covariance `(|s| + |t| - |s - t|) / 2` has two-sided Wiener measure
as its law. -/
theorem _root_.ProbabilityTheory.IsGaussianProcess.map_eq_twoSidedWienerMeasure {Ω : Type*}
    {_ : MeasurableSpace Ω} {P : Measure Ω} {F : Ω → BasedMap ℝ ℝ 0 0}
    (hF : IsGaussianProcess (fun t ω ↦ (F ω).val t) P) (hmean : ∀ t, ∫ ω, (F ω).val t ∂P = 0)
    (hcov : ∀ s t, cov[fun ω ↦ (F ω).val s, fun ω ↦ (F ω).val t; P] =
      (|s| + |t| - |s - t|) / 2) : P.map F = twoSidedWienerMeasure := by
  have hFm : AEMeasurable F P := BasedMap.aemeasurable_iff_eval.2 hF.aemeasurable
  have hm : Measurable fun (ω : BasedMap ℝ ℝ 0 0) (t : ℝ) ↦ ω.val t :=
    measurable_pi_iff.2 BasedMap.measurable_eval
  have key := map_eq_of_isGaussianProcess (hm.comp_aemeasurable hFm) hm.aemeasurable hF
    isGaussianProcess_eval_twoSidedWienerMeasure (fun t ↦ by simp [hmean])
    (fun s t ↦ by simp [hcov])
  refine basedMap_measure_ext_of_forall_finset_map_restrict_eq fun I ↦ ?_
  have hI := BasedMap.measurable_finsetRestrict (t₀ := (0 : ℝ)) (x₀ := (0 : ℝ)) I
  rw [AEMeasurable.map_map_of_aemeasurable hI.aemeasurable hFm]
  have := congrArg (Measure.map I.restrict) key
  rwa [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable
    (hm.comp_aemeasurable hFm), Measure.map_map (Finset.measurable_restrict I) hm] at this

/-- The covariance of two increments under two-sided Wiener measure. It vanishes when the intervals
from `a` to `b` and from `c` to `d` do not overlap. -/
theorem covariance_eval_sub_twoSidedWienerMeasure (a b c d : ℝ) :
    cov[fun ω : BasedMap ℝ ℝ 0 0 ↦ ω.val b - ω.val a, fun ω ↦ ω.val d - ω.val c;
      twoSidedWienerMeasure] = (|b - c| + |a - d| - |b - d| - |a - c|) / 2 := by
  have h (t : ℝ) : MemLp (fun ω : BasedMap ℝ ℝ 0 0 ↦ ω.val t) 2 twoSidedWienerMeasure :=
    (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval t).memLp_two
  rw [covariance_fun_sub_fun_sub (h b) (h a) (h d) (h c)]
  simp only [covariance_eval_twoSidedWienerMeasure]
  ring

/-- Under two-sided Wiener measure the increment `ω s - ω t` is a centered Gaussian variable with
variance `|s - t|`. -/
theorem hasLaw_eval_sub_twoSidedWienerMeasure (s t : ℝ) :
    HasLaw (fun ω : BasedMap ℝ ℝ 0 0 ↦ ω.val s - ω.val t) (gaussianReal 0 (nnDist s t))
      twoSidedWienerMeasure := by
  have h := isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_fun_sub (s := s) (t := t)
  have hi (r : ℝ) := (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval r).integrable
  refine ⟨h.aemeasurable, ?_⟩
  rw [h.map_eq_gaussianReal, integral_sub (hi s) (hi t), ← covariance_self h.aemeasurable,
    covariance_eval_sub_twoSidedWienerMeasure]
  congr 1
  · simp
  · ext
    simp [abs_sub_comm t s, coe_nnDist, Real.dist_eq]

/-- Under two-sided Wiener measure the variance of the increment `ω s - ω t` is `|s - t|`. -/
@[simp]
theorem variance_eval_sub_twoSidedWienerMeasure (s t : ℝ) :
    Var[fun ω : BasedMap ℝ ℝ 0 0 ↦ ω.val s - ω.val t; twoSidedWienerMeasure] = |s - t| := by
  rw [(hasLaw_eval_sub_twoSidedWienerMeasure s t).variance_eq, variance_id_gaussianReal, coe_nnDist,
    Real.dist_eq]

/-- Under two-sided Wiener measure the value of the path at time `t` is a centered Gaussian variable
with variance `|t|`. -/
theorem hasLaw_eval_twoSidedWienerMeasure (t : ℝ) :
    HasLaw (fun ω : BasedMap ℝ ℝ 0 0 ↦ ω.val t) (gaussianReal 0 ‖t‖₊) twoSidedWienerMeasure := by
  simpa [fun ω : BasedMap ℝ ℝ 0 0 ↦ ω.property] using hasLaw_eval_sub_twoSidedWienerMeasure t 0

/-- Under two-sided Wiener measure the variance of the value of the path at time `t` is `|t|`. -/
@[simp]
theorem variance_eval_twoSidedWienerMeasure (t : ℝ) :
    Var[fun ω : BasedMap ℝ ℝ 0 0 ↦ ω.val t; twoSidedWienerMeasure] = |t| := by
  rw [(hasLaw_eval_twoSidedWienerMeasure t).variance_eq, variance_id_gaussianReal, coe_nnNorm,
    Real.norm_eq_abs]

/-- **The two halves of a two-sided Brownian path.** Under two-sided Wiener measure the paths
`t ↦ ω t` and `t ↦ ω (-t)` on `[0, ∞)` are independent Brownian motions. -/
theorem isBrownianVector_eval_twoSidedWienerMeasure :
    IsBrownianVector (fun (i : Bool) (t : ℝ≥0) (ω : BasedMap ℝ ℝ 0 0) ↦
      ω.val (bif i then (t : ℝ) else -t)) twoSidedWienerMeasure where
  toIsPreBrownianVector := by
    refine (isGaussianProcess_eval_twoSidedWienerMeasure.comp_right fun p : Bool × ℝ≥0 ↦
      bif p.1 then (p.2 : ℝ) else -p.2).isPreBrownianVector_of_covariance (fun _ _ ↦ by simp)
      fun i j s t ↦ ?_
    rw [covariance_eval_twoSidedWienerMeasure]
    have hs := s.coe_nonneg
    have ht := t.coe_nonneg
    have h1 : |(s : ℝ) + t| = s + t := abs_of_nonneg (add_nonneg hs ht)
    have h2 : |-(s : ℝ) - t| = s + t := by rw [← h1, ← abs_neg]; ring_nf
    have h3 : |-(s : ℝ) + t| = |(s : ℝ) - t| := by rw [← abs_neg]; ring_nf
    have h4 : ((s : ℝ) + t - |(s : ℝ) - t|) / 2 = min (s : ℝ) t := by
      rw [abs_sub_comm, ← max_sub_min_eq_abs, ← min_add_max (s : ℝ) t]; ring
    cases i <;> cases j <;> simp [h1, h2, h3, h4]
  ae_continuous i := ae_of_all _ fun ω ↦ ω.val.continuous.comp (by
    cases i <;> simp only [Bool.cond_true, Bool.cond_false] <;> fun_prop)

/-- **The increment shift preserves two-sided Wiener measure.** -/
instance : VAddInvariantMeasure ℝ (BasedMap ℝ ℝ 0 0) twoSidedWienerMeasure where
  measure_preimage_vadd s A hA := by
    have h : twoSidedWienerMeasure.map (s +ᵥ · : BasedMap ℝ ℝ 0 0 → _) = twoSidedWienerMeasure := by
      have hG := isGaussianProcess_eval_twoSidedWienerMeasure
      refine IsGaussianProcess.map_eq_twoSidedWienerMeasure ?_ (fun t ↦ ?_) fun t u ↦ ?_
      · simpa only [BasedMap.vadd_apply, add_comm] using hG.shift s
      · simp only [BasedMap.vadd_apply]
        rw [integral_sub (hG.hasGaussianLaw_eval _).integrable
          (hG.hasGaussianLaw_eval _).integrable]
        simp
      · simp [covariance_eval_sub_twoSidedWienerMeasure]
    rw [← Measure.map_apply (measurable_const_vadd s) hA, h]

/-- The values of the path at finitely many times, and those of the path shifted by a time `s` that
is large compared to all the times, are independent. -/
private theorem indepFun_restrict_vadd_restrict (I J : Finset ℝ) {s : ℝ}
    (hs : ∀ t ∈ I, ∀ u ∈ J, |t| + |u| ≤ s) :
    IndepFun (fun ω : BasedMap ℝ ℝ 0 0 ↦ I.restrict (ω.val : ℝ → ℝ))
      (fun ω ↦ J.restrict ((s +ᵥ ω).val : ℝ → ℝ)) twoSidedWienerMeasure := by
  have hG := isGaussianProcess_eval_twoSidedWienerMeasure
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero (hG.of_isGaussianProcess fun
    | .inl t => ⟨{(t : ℝ)}, ContinuousLinearMap.proj ⟨t, by simp⟩, by simp [Finset.restrict_def]⟩
    | .inr u => ⟨{(u : ℝ) + s, s}, ContinuousLinearMap.proj ⟨u + s, by simp⟩ -
        ContinuousLinearMap.proj ⟨s, by simp⟩, by simp [Finset.restrict_def]⟩)
    (fun t ↦ hG.aemeasurable t) (fun u ↦ (hG.aemeasurable (u + s)).sub (hG.aemeasurable s))
    fun t u ↦ ?_
  have h := covariance_eval_sub_twoSidedWienerMeasure 0 t s (u + s)
  have hsub : (fun ω : BasedMap ℝ ℝ 0 0 ↦ ω.val t - ω.val 0) = fun ω ↦ ω.val t := by
    ext ω
    rw [ω.property, sub_zero]
  rw [hsub] at h
  refine h.trans ?_
  have hst := hs t t.property u u.property
  have h1 := abs_le.1 (le_refl |(t : ℝ)|)
  have h2 := abs_le.1 (le_refl |(u : ℝ)|)
  rw [abs_of_nonpos (by linarith : (t : ℝ) - s ≤ 0), abs_of_nonpos (by linarith : 0 - (u + s) ≤ 0),
    abs_of_nonpos (by linarith : (t : ℝ) - (u + s) ≤ 0), abs_of_nonpos (by linarith : 0 - s ≤ 0)]
  ring

/-- **The increment shift is mixing for two-sided Wiener measure.** For events `A` and `B` the
probability of `A ∩ (s +ᵥ ·)⁻¹' B` tends to the product of the probabilities as `|s| → ∞`. -/
theorem addMixingAlong_twoSidedWienerMeasure :
    AddMixingAlong ℝ (BasedMap ℝ ℝ 0 0) twoSidedWienerMeasure (cocompact ℝ) := by
  rw [addMixingAlong_real_cocompact_iff_atTop]
  let c : BasedMap ℝ ℝ 0 0 → ℝ → ℝ := fun ω ↦ ω.val
  have hgen : (inferInstance : MeasurableSpace (BasedMap ℝ ℝ 0 0)) =
      .generateFrom (preimage c '' measurableCylinders fun _ : ℝ ↦ ℝ) := by
    rw [← MeasurableSpace.comap_generateFrom, generateFrom_measurableCylinders]
    exact BasedMap.measurableSpace_eq_comap_coe
  refine AddMixingAlong.of_isPiSystem hgen (isPiSystem_measurableCylinders.comap c) ?_
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders A).1 hA
  obtain ⟨J, S', hS', rfl⟩ := (mem_measurableCylinders B).1 hB
  have hB' : MeasurableSet (c ⁻¹' cylinder J S') :=
    (BasedMap.measurable_finsetRestrict J) hS'
  have hev : ∀ᶠ s : ℝ in atTop, ∀ t ∈ I, ∀ u ∈ J, |t| + |u| ≤ s :=
    (I.eventually_all).2 fun t _ ↦ (J.eventually_all).2 fun u _ ↦ eventually_ge_atTop _
  refine tendsto_const_nhds.congr' (hev.mono fun s hs ↦ ?_)
  have h := (indepFun_restrict_vadd_restrict I J hs).measure_inter_preimage_eq_mul S S' hS hS'
  rw [← (measurePreserving_vadd s twoSidedWienerMeasure).measureReal_preimage
    hB'.nullMeasurableSet, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal h.symm

/-- The increment shift is ergodic for two-sided Wiener measure. -/
instance : ErgodicVAdd ℝ (BasedMap ℝ ℝ 0 0) twoSidedWienerMeasure :=
  addMixingAlong_twoSidedWienerMeasure.ergodicVAdd

/-- **Every nontrivial time map of the increment shift is mixing.** -/
theorem isMixingOfOrder_one_vadd_twoSidedWienerMeasure {s : ℝ} (hs : s ≠ 0) :
    IsMixingOfOrder (s +ᵥ · : BasedMap ℝ ℝ 0 0 → BasedMap ℝ ℝ 0 0) twoSidedWienerMeasure 1 :=
  (addMixingAlong_real_cocompact_iff_isMixingOfOrder_one hs).1 addMixingAlong_twoSidedWienerMeasure

/-- Every nontrivial time map of the increment shift is ergodic. -/
theorem ergodic_vadd_twoSidedWienerMeasure {s : ℝ} (hs : s ≠ 0) :
    Ergodic (s +ᵥ · : BasedMap ℝ ℝ 0 0 → BasedMap ℝ ℝ 0 0) twoSidedWienerMeasure :=
  (isMixingOfOrder_one_vadd_twoSidedWienerMeasure hs).weakMixing.ergodic

end TauCeti
