/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Probability.LineEnsemble.BrownianGibbs.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Probability.Independence.CondExp

/-!
# Brownian motion has the Brownian Gibbs property

A Brownian motion on `[0, ∞)`, seen as a line ensemble with one curve, has the Brownian Gibbs
property. There are no barriers, so the statement is that, given a Brownian motion outside a time
interval `(a, b)`, its path on `[a, b]` is a Brownian bridge between its values at `a` and `b`. The
reason is that the path on `[a, b]` minus the affine interpolation of its end values is a Brownian
bridge which is uncorrelated with, and hence independent of, the values outside `(a, b)`.

## Main results

* `TauCeti.isBrownianGibbs_map_wienerMeasure`: `√θ` times a standard Brownian motion has the
  Brownian Gibbs property of rate `θ`.

## References

* I. Corwin, A. Hammond, *Brownian Gibbs property for Airy line ensembles*, Invent. Math. 195
  (2014), Definition 2.2.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped NNReal

namespace TauCeti

/-- The standard bridge cut out of a path `ω` on the time interval `[r, r + s]`: the increment of
`ω` from time `r`, scaled diffusively to `[0, 1]`, minus its linear interpolation. -/
private noncomputable def cutBridge (r s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : C(I, ℝ) :=
  standardBrownianBridgePath
    ⟨fun t ↦ (√(s : ℝ))⁻¹ * (ω (r + s * t) - ω r), by fun_prop⟩

private lemma cutBridge_apply (r s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (u : I) :
    cutBridge r s ω u = (√(s : ℝ))⁻¹ *
      (ω (r + s * toNNReal u) - (1 - u) * ω r - u * ω (r + s)) := by
  simp [cutBridge, brownianBridge_apply]
  ring

private lemma measurable_cutBridge (r s : ℝ≥0) : Measurable (cutBridge r s) := by
  refine ContinuousMap.measurable_iff_eval.2 fun u ↦ ?_
  simp only [cutBridge_apply]
  exact (((ContinuousMap.measurable_eval _).sub ((ContinuousMap.measurable_eval _).const_mul
    _)).sub ((ContinuousMap.measurable_eval _).const_mul _)).const_mul _

/-- Under Wiener measure the bridge cut out of the path is a standard Brownian bridge. -/
private lemma hasLaw_cutBridge (r : ℝ≥0) {s : ℝ≥0} (hs : s ≠ 0) :
    HasLaw (cutBridge r s) standardBrownianBridgeMeasure wienerMeasure := by
  have hshift : Measurable fun ω : C(ℝ≥0, ℝ) ↦
      (⟨fun t ↦ ω (r + t) - ω r, by fun_prop⟩ : C(ℝ≥0, ℝ)) :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦
      (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hscale : Measurable fun ω : C(ℝ≥0, ℝ) ↦
      (⟨fun t ↦ (√(s : ℝ))⁻¹ * ω (s * t), by fun_prop⟩ : C(ℝ≥0, ℝ)) :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (ContinuousMap.measurable_eval _).const_mul _
  exact hasLaw_standardBrownianBridgePath.comp
    (HasLaw.comp ⟨hscale.aemeasurable, map_scale_wienerMeasure hs⟩
      ⟨hshift.aemeasurable, map_shift_wienerMeasure r⟩)

/-- The bridge cut out of a Brownian path on `[r, r + s]` is independent of the values of the path
outside the open interval `(r, r + s)`. -/
private lemma indepFun_cutBridge (r s : ℝ≥0) :
    IndepFun (fun ω (u : I) ↦ cutBridge r s ω u)
      (fun ω (t : {t : ℝ≥0 // t ∉ Ioo r (r + s)}) ↦ ω t) wienerMeasure := by
  classical
  have hB := isPreBrownianReal_eval_wienerMeasure
  have hL (t : ℝ≥0) : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ ω t) 2 wienerMeasure :=
    (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero
    (X := fun (u : I) ω ↦ cutBridge r s ω u)
    (Y := fun (t : {t : ℝ≥0 // t ∉ Ioo r (r + s)}) (ω : C(ℝ≥0, ℝ)) ↦ ω t) ?_ (fun u ↦ ?_)
    (fun t ↦ (ContinuousMap.measurable_eval _).aemeasurable) fun u t ↦ ?_
  · refine hB.isGaussianProcess.of_isGaussianProcess ?_
    rintro (u | t)
    · exact ⟨{r + s * toNNReal u, r, r + s},
        { toFun x := (√(s : ℝ))⁻¹ * (x ⟨r + s * toNNReal u, by simp⟩ -
            (1 - u) * x ⟨r, by simp⟩ - u * x ⟨r + s, by simp⟩)
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring },
        fun ω ↦ by simp [cutBridge_apply]⟩
    · exact ⟨{(t : ℝ≥0)},
        { toFun x := x ⟨t, by simp⟩
          map_add' x y := by simp
          map_smul' c x := by simp },
        by simp⟩
  · exact ((ContinuousMap.measurable_eval u).comp (measurable_cutBridge r s)).aemeasurable
  · obtain ⟨t, ht⟩ := t
    simp only [cutBridge_apply]
    have hsub : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ ω (r + s * toNNReal u) - (1 - u) * ω r) 2
        wienerMeasure := (hL _).sub ((hL _).const_mul _)
    rw [covariance_const_mul_left, covariance_fun_sub_left hsub ((hL _).const_mul _) (hL _),
      covariance_fun_sub_left (hL _) ((hL _).const_mul _) (hL _),
      covariance_const_mul_left, covariance_const_mul_left, hB.covariance_fun_eval,
      hB.covariance_fun_eval, hB.covariance_fun_eval]
    have hu : s * toNNReal u ≤ s := mul_le_of_le_one_right' u.property.2
    rcases le_or_gt t r with htr | htr
    · rw [min_eq_right (htr.trans le_self_add), min_eq_right htr,
        min_eq_right (htr.trans le_self_add)]
      ring
    · have hst : r + s ≤ t := not_lt.1 fun h ↦ ht ⟨htr, h⟩
      rw [min_eq_left ((add_le_add_right hu r).trans hst), min_eq_left htr.le, min_eq_left hst]
      push_cast [coe_toNNReal]
      ring

section BrownianLine

variable {ι : Type*} [TopologicalSpace ι]

/-- The line configuration on `[0, ∞)` whose curves are all equal to `√θ * ω`. For a standard
Brownian motion `ω` and a single curve it is the line ensemble given by a Brownian motion of rate
`θ`. -/
noncomputable def brownianLine (θ : ℝ) (ω : C(ℝ≥0, ℝ)) : C(ι × Ici (0 : ℝ), ℝ) :=
  ⟨fun p ↦ √θ * ω (Real.toNNReal p.2), by fun_prop⟩

/-- The values of the configuration. -/
@[simp]
theorem brownianLine_apply (θ : ℝ) (ω : C(ℝ≥0, ℝ)) (p : ι × Ici (0 : ℝ)) :
    brownianLine θ ω p = √θ * ω (Real.toNNReal p.2) := (rfl)

/-- The configuration depends continuously on the path. -/
@[fun_prop]
theorem continuous_brownianLine (θ : ℝ) : Continuous (brownianLine (ι := ι) θ) :=
  (ContinuousMap.continuous_precomp
    (⟨fun p ↦ Real.toNNReal p.2, by fun_prop⟩ : C(ι × Ici (0 : ℝ), ℝ≥0))).const_smul √θ

/-- On `[r, r + s]` the curve is made of its end values and the bridge cut out of the path. -/
private lemma restrictLines_brownianLine [DiscreteTopology ι] (θ : ℝ) (K : Set ι) {r s : ℝ≥0}
    (hs : s ≠ 0) (h : Icc (r : ℝ) (r + s) ⊆ Ici 0) (ω : C(ℝ≥0, ℝ)) :
    restrictLines K h (brownianLine θ ω) =
      bridgeEnsemble r (r + s) θ (fun _ ↦ √θ * ω r) (fun _ ↦ √θ * ω (r + s))
        fun _ ↦ cutBridge r s ω := by
  ext ⟨i, t, ht⟩
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have hu : (t - r) / s ∈ Icc (0 : ℝ) 1 :=
    unitInterval.div_mem (sub_nonneg.2 ht.1) hs'.le (sub_le_iff_le_add'.2 ht.2)
  have htime : r + s * toNNReal ⟨(t - r) / s, hu⟩ = Real.toNNReal t := by
    refine NNReal.coe_injective ?_
    rw [Real.coe_toNNReal _ (r.coe_nonneg.trans ht.1), NNReal.coe_add, NNReal.coe_mul,
      coe_toNNReal, mul_div_cancel₀ _ hs'.ne', add_sub_cancel]
  simp only [restrictLines_apply, brownianLine_apply, bridgeEnsemble_apply, bridgePath_apply,
    add_sub_cancel_left, projIcc_of_mem _ hu, cutBridge_apply, htime, Real.sqrt_mul' θ hs'.le]
  have := (Real.sqrt_pos.2 hs').ne'
  field_simp
  ring

/-- The bridge cut out of the path on `[r, r + s]` is independent of the values of the curve
outside `(r, r + s)`. -/
private lemma indep_cutBridge_exteriorSigma [Preorder ι] [Subsingleton ι] (θ : ℝ) {k l : ι}
    (hkl : k ≤ l) (r s : ℝ≥0) :
    Indep ((inferInstance : MeasurableSpace C(I, ℝ)).comap (cutBridge r s))
      ((exteriorSigma k l (r : ℝ) (r + s)).comap (brownianLine θ)) wienerMeasure := by
  refine indep_of_indep_of_le ((IndepFun_iff_Indep _ _ _).1 (indepFun_cutBridge r s)) ?_ ?_
  · let _ : MeasurableSpace C(ℝ≥0, ℝ) := .comap (fun ω u ↦ cutBridge r s ω u) .pi
    refine measurable_iff_comap_le.1 (ContinuousMap.measurable_iff_eval.2 fun u ↦ ?_)
    exact (measurable_pi_apply u).comp (comap_measurable fun ω u ↦ cutBridge r s ω u)
  · let _ : MeasurableSpace C(ℝ≥0, ℝ) :=
      .comap (fun ω (t : {t : ℝ≥0 // t ∉ Ioo r (r + s)}) ↦ ω t) .pi
    refine measurable_iff_comap_le.1 (measurable_exteriorSigma_iff.2 fun p hp ↦ ?_)
    have hp' := hp (Subsingleton.elim k p.1 ▸ left_mem_Icc.2 hkl)
    have ht : Real.toNNReal p.2 ∉ Ioo r (r + s) := fun h ↦ hp' (by
      rw [← Real.coe_toNNReal _ p.2.property]; exact_mod_cast h)
    simp only [brownianLine_apply]
    exact ((measurable_pi_apply (⟨_, ht⟩ : {t : ℝ≥0 // t ∉ Ioo r (r + s)})).comp
      (comap_measurable fun (ω : C(ℝ≥0, ℝ)) (t : {t : ℝ≥0 // t ∉ Ioo r (r + s)}) ↦
        ω t)).const_mul _

/-- The values of the curve outside a time interval are known outside the block. -/
private lemma measurable_brownianLine_eval [Preorder ι] (θ : ℝ) (k l : ι) {a b : ℝ} {t : ℝ≥0}
    (ht : (t : ℝ) ∉ Ioo a b) :
    Measurable[(exteriorSigma k l a b).comap (brownianLine θ)] fun ω ↦ √θ * ω t := by
  have h := (measurable_eval_exteriorSigma (k := k) (l := l)
    (p := (k, (⟨t, t.coe_nonneg⟩ : Ici (0 : ℝ)))) fun _ ↦ ht).comp
      (@comap_measurable _ _ (exteriorSigma k l a b) (brownianLine θ))
  simpa [Function.comp_def] using h

end BrownianLine

variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] [LinearOrder ι]
  [LocallyFiniteOrder ι] [PredOrder ι] [SuccOrder ι]

/-- The law of a constant family over a one-element type. -/
private lemma hasLaw_const_cutBridge {κ : Type*} [Unique κ] [hκ : Fintype κ] (r : ℝ≥0) {s : ℝ≥0}
    (hs : s ≠ 0) :
    HasLaw (fun ω (_ : κ) ↦ cutBridge r s ω) (Measure.pi fun _ ↦ standardBrownianBridgeMeasure)
      wienerMeasure := by
  obtain rfl : hκ = Unique.fintype := Subsingleton.elim _ _
  exact (measurePreserving_funUnique standardBrownianBridgeMeasure κ).symm.hasLaw.comp
    (hasLaw_cutBridge r hs)

/-- **Brownian motion has the Brownian Gibbs property.** Let `B` be a standard Brownian motion.
The line ensemble on `[0, ∞)` with the single curve `√θ * B` has the Brownian Gibbs property of
rate `θ`. -/
theorem isBrownianGibbs_map_wienerMeasure [Subsingleton ι] (θ : ℝ) :
    IsBrownianGibbs (ι := ι) θ (wienerMeasure.map (brownianLine θ)) := by
  have : SigmaCompactSpace (Ici (0 : ℝ)) :=
    isClosed_Ici.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  have hX := (continuous_brownianLine (ι := ι) θ).measurable
  refine (isBrownianGibbs_map_iff hX).2 ⟨ae_of_all _ fun ω ↦ .of_strictAnti fun t ↦
    Subsingleton.strictAnti _, fun k l hkl a b hab h F hF ⟨C, hC⟩ ↦ ?_⟩
  lift a to ℝ≥0 using h (left_mem_Icc.2 hab.le)
  obtain ⟨s, rfl⟩ : ∃ s : ℝ≥0, b = a + s :=
    ⟨(b - a).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 hab.le)]; ring⟩
  have hs : s ≠ 0 := by rintro rfl; simp at hab
  let _ : Unique (Icc k l) := ⟨⟨⟨k, left_mem_Icc.2 hkl⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
  -- The block is a function of the end values, which are known outside the block, and of an
  -- independent standard Brownian bridge.
  let G (p : (ℝ × ℝ) × C(I, ℝ)) : ℝ :=
    F (bridgeEnsemble a (a + s) θ (fun _ ↦ p.1.1) (fun _ ↦ p.1.2) fun _ ↦ p.2)
  have hG : StronglyMeasurable G :=
    (hF.comp ((continuous_uncurry_bridgeEnsemble (a : ℝ) (a + s) θ).comp
      (f := fun p : (ℝ × ℝ) × C(I, ℝ) ↦ (((fun _ : Icc k l ↦ p.1.1), fun _ ↦ p.1.2), fun _ ↦ p.2))
      (by fun_prop)).measurable).stronglyMeasurable
  have hle : (exteriorSigma k l (a : ℝ) (a + s)).comap (brownianLine (ι := ι) θ) ≤
      (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) :=
    (MeasurableSpace.comap_mono exteriorSigma_le).trans hX.comap_le
  have hends := (measurable_brownianLine_eval θ k l (a := a) (b := a + s) (t := a)
    fun h ↦ h.1.false).prodMk (measurable_brownianLine_eval θ k l (a := a) (b := a + s)
      (t := a + s) fun h ↦ by simp at h)
  have hint : Integrable (fun ω ↦ G ((√θ * ω a, √θ * ω (a + s)), cutBridge a s ω))
      wienerMeasure :=
    .of_bound (hG.comp_measurable ((hends.mono hle le_rfl).prodMk
      (measurable_cutBridge a s))).aestronglyMeasurable C (ae_of_all _ fun ω ↦ hC _)
  have hcond := Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hle hends
    (measurable_cutBridge a s) (indep_cutBridge_exteriorSigma θ hkl a s) hG hint
  simp only [restrictLines_brownianLine θ _ hs]
  refine hcond.trans (ae_of_all _ fun ω ↦ ?_)
  have hlaw := (hasLaw_bridgeEnsemble a (a + s) θ (fun _ : Icc k l ↦ √θ * ω a)
    fun _ ↦ √θ * ω (a + s)).comp (hasLaw_const_cutBridge a hs)
  have hend : Real.toNNReal ((a : ℝ) + s) = a + s := by rw [← NNReal.coe_add, Real.toNNReal_coe]
  simp only [resampledMeasure_of_subsingleton, brownianLine_apply, Real.toNNReal_coe, hend]
  rw [← hlaw.integral_comp hF.aestronglyMeasurable]
  exact integral_map (f := fun X ↦ G ((√θ * ω a, √θ * ω (a + s)), X))
    (measurable_cutBridge a s).aemeasurable
    (hG.comp_measurable measurable_prodMk_left).aestronglyMeasurable

end TauCeti
