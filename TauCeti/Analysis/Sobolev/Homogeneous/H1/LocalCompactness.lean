/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.H1.Basic
public import TauCeti.Analysis.Sobolev.D1p0.LocalCompactness
import TauCeti.Analysis.Sobolev.W1p.Complex
import TauCeti.Analysis.Normed.Operator.Compact.Complexification
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.MeasureTheory.Function.Lp.Subsequence
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Local compactness in the complex homogeneous Sobolev space

In dimension at least three, weak convergence in `\dot H^1` implies strong `L²` convergence on every
bounded set. We complexify the local Rellich operator on the real homogeneous space, then use
the fact that compact operators take weakly convergent sequences to norm convergent ones.

For a bounded sequence, weak sequential compactness supplies a limit in `\dot H^1`. A diagonal
extraction on a compact exhaustion gives almost everywhere convergence to the same
Sobolev representative
(`TauCeti.HomogeneousH1.exists_subseq_tendsto_toWeakSpace_and_eLpNorm_restrict_and_ae`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Module TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti.HomogeneousH1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {q : ℝ≥0∞}
  (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)

/-- Restriction of the complex Sobolev representative to a finite-measure set in `L²`. -/
def restrictL2 (s : Set E) [IsFiniteMeasure (volume.restrict s)] :
    HomogeneousH1 E →L[ℂ] Lp ℂ 2 (volume.restrict s) :=
  letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  Lp.ofExponentLEL ℂ ℂ (ENNReal.inv_le_inv.1 (le_self_add.trans_eq hexp)) ∘L
    LpToLpRestrictCLM E ℂ ℂ volume q s ∘L sobolevEmbeddingL hexp

/-- The local `L²` value agrees almost everywhere with the global Sobolev representative. -/
theorem coeFn_restrictL2 {s : Set E} [IsFiniteMeasure (volume.restrict s)]
    (f : HomogeneousH1 E) :
    restrictL2 hexp s f =ᵐ[volume.restrict s] sobolevEmbeddingL hexp f := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  simp only [restrictL2, ContinuousLinearMap.comp_apply, Lp.coeFn_ofExponentLEL]
  exact LpToLpRestrictCLM_coeFn ℂ s _

include hq in
/-- **Local Rellich compactness in `\dot H^1`.** Restriction to any bounded set is compact
as an operator into `L²`. -/
theorem isCompactOperator_restrictL2 {s : Set E} (hs : IsBounded s) :
    letI : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
    IsCompactOperator (restrictL2 hexp s) := by
  let _ : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hs.subset_ball (0 : E)
  let V : Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
  have hsV : s ⊆ (V : Set E) := hR
  let _ : IsFiniteMeasure (volume.restrict (V : Set E)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let T := D1p0.restrictW1pL (μ := volume) hq hexp (show V ≤ ⊤ from le_top)
  have hT : IsCompactOperator (ComplexW12.value.comp T.complexifyL2) := by
    have h := D1p0.isCompactOperator_value_restrictW1pL (μ := volume) (Ω := ⊤)
      (V := V) hq hexp le_top Metric.isBounded_ball
    convert h.complexifyL2.clm_comp
      (Lp.complexificationEquiv 2 (volume.restrict (V : Set E))).toContinuousLinearMap using 1
    funext f
    simp only [T, ContinuousLinearMap.comp_apply, ComplexW12.value_def,
      ContinuousLinearMap.complexifyL2_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply]
  convert hT.clm_comp (Lp.restrictOfSubsetL hsV) using 1
  funext f
  refine Lp.ext ((coeFn_restrictL2 hexp f).trans
    ((Lp.coeFn_restrictOfSubsetL hsV _).trans (ae_restrict_of_ae_restrict_of_subset hsV ?_)).symm)
  filter_upwards [ComplexW12.value_apply_ae (T.complexifyL2 f),
    ae_restrict_of_ae (coeFn_sobolevEmbeddingL hexp f),
    D1p0.value_restrictW1pL_ae hq hexp (show V ≤ ⊤ from le_top) f.ofLp.re,
    D1p0.value_restrictW1pL_ae hq hexp (show V ≤ ⊤ from le_top) f.ofLp.im] with x hx hf hr hi
  refine hx.trans ?_
  simp only [T, hf, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im, hr, hi]

include hq in
/-- Weak convergence in `\dot H^1` implies strong convergence in `L²` on every bounded set. -/
theorem tendsto_eLpNorm_restrict_sub_of_tendsto_toWeakSpace {u : ℕ → HomogeneousH1 E}
    {f : HomogeneousH1 E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℂ _ (u n)) atTop (𝓝 (toWeakSpace ℂ _ f)))
    {s : Set E} (hs : IsBounded s) :
    Tendsto (fun n ↦ eLpNorm (⇑(sobolevEmbeddingL hexp (u n)) - ⇑(sobolevEmbeddingL hexp f))
      2 (volume.restrict s)) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  have ht := ContinuousLinearMap.isDunfordPettis_def.mp
    (isCompactOperator_restrictL2 hq hexp hs).isDunfordPettis hu
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ht).congr fun n ↦ ?_
  exact eLpNorm_congr_ae ((coeFn_restrictL2 hexp (u n)).sub (coeFn_restrictL2 hexp f))

include hq in
/-- **Local compactness in `\dot H^1`.** A bounded sequence admits a single subsequence converging
weakly in `\dot H^1`, strongly in `L²` on every bounded set (in particular, every ball), and almost
everywhere. All three limits represent the same element of `\dot H^1`. -/
theorem exists_subseq_tendsto_toWeakSpace_and_eLpNorm_restrict_and_ae
    {u : ℕ → HomogeneousH1 E}
    (hu : IsBounded (Set.range u)) :
    ∃ f : HomogeneousH1 E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℂ _ (u (φ n))) atTop (𝓝 (toWeakSpace ℂ _ f)) ∧
      (∀ s : Set E, IsBounded s → Tendsto (fun n ↦ eLpNorm
        (⇑(sobolevEmbeddingL hexp (u (φ n))) - ⇑(sobolevEmbeddingL hexp f)) 2 (volume.restrict s))
        atTop (𝓝 0)) ∧
      ∀ᵐ x ∂volume, Tendsto (fun n ↦ sobolevEmbeddingL hexp (u (φ n)) x) atTop
        (𝓝 (sobolevEmbeddingL hexp f x)) := by
  obtain ⟨f, φ, hφ, hw⟩ := tendsto_subseq_toWeakSpace_of_isBounded (𝕜 := ℂ)
    surjective_inclusionInDoubleDual_of_innerProductSpace hu
  have hlocal {s : Set E} (hs : IsBounded s) :=
    tendsto_eLpNorm_restrict_sub_of_tendsto_toWeakSpace hq hexp hw hs
  obtain ⟨ψ, hψ, hae⟩ := exists_subseq_ae_tendsto_of_tendsto_setLIntegral_enorm_sub
    (μ := volume) (u := fun n ↦ sobolevEmbeddingL hexp (u (φ n))) (v := sobolevEmbeddingL hexp f)
    (fun _ ↦ Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) (fun K hK ↦ by
      let _ : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
      refine (MeasureTheory.tendsto_eLpNorm_zero_of_exponent_le one_le_two
        (hlocal hK.isBounded)).congr fun n ↦ ?_
      exact eLpNorm_one_eq_lintegral_eNorm
        (((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).restrict))
  exact ⟨f, φ ∘ ψ, hφ.comp hψ, hw.comp hψ.tendsto_atTop,
    fun _ hs ↦ (hlocal hs).comp hψ.tendsto_atTop, hae⟩

end TauCeti.HomogeneousH1
