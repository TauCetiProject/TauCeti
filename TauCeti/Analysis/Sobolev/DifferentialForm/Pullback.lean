/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Measurable
public import TauCeti.Analysis.Sobolev.DifferentialForm.Zero
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
public import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.FDeriv
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Normed.Module.Alternating.Basic
import TauCeti.Analysis.Sobolev.DifferentialForm.ClosedOperator
import TauCeti.Analysis.Sobolev.DifferentialForm.Local
import TauCeti.Analysis.Sobolev.DifferentialForm.MeyersSerrin
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Alternating

/-!
# Lipschitz pullback of differential forms

The classical pullback formula involves the derivative of the map. For a Lipschitz map this
derivative need only exist almost everywhere. Nevertheless the pullback of a continuously
differentiable form has a weak exterior derivative given by the same formula applied to its
exterior derivative. No injectivity assumption is needed for this assertion.

We use `LipschitzWith.exists_seq_contDiff_lipschitzWith_tendstoUniformly_ae_fderiv` locally to
pass Mathlib's `extDeriv_pullback` to the limit in the closed graph of the weak derivative.
For nonsmooth forms we approximate the form itself in the local L¹ graph norm by
Meyers–Serrin. A bound on the pushforward measure makes precomposition well defined
on equivalence classes and gives the estimate needed for this second limit.

* `TauCeti.HasWeakExtDerivOn.pullback` proves commutation for locally Lipschitz maps of
  bounded compression.
* `TauCeti.WpForm.pullback` is the bounded operator for 1 ≤ p ≤ ∞ when the derivative is
  essentially bounded. Its estimate uses the comparison of Gram and operator norms.
* `OpenPartialHomeomorph.wpFormEquiv` implements bi-Lipschitz changes of variables.
  It preserves the zero-boundary subspace for p < ∞.

The bi-Lipschitz result extends the p = 2 setting of R. Picard, *An elementary proof
for a compact imbedding result in generalized electromagnetic theory*, Math. Z. 187
(1984), Chapter 3, pp. 161–162. The operator construction follows the patterns of
`W1p.compL` and `OpenPartialHomeomorph.fractionalSobolevEquiv`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Module
open scoped ContDiff NNReal Topology

namespace TauCeti

section Algebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Pointwise pullback of a covector field by the Fréchet derivative. For Lipschitz maps,
only the almost-everywhere values of this formula will matter. -/
def pullbackForm (f : E → F) (u : F → Covector F k) (x : E) : Covector E k :=
  Covector.toCovector ((u (f x)).ofCovector.compContinuousLinearMap (fderiv ℝ f x))

@[simp]
theorem ofCovector_pullbackForm (f : E → F) (u : F → Covector F k) (x : E) :
    (pullbackForm f u x).ofCovector =
      (u (f x)).ofCovector.compContinuousLinearMap (fderiv ℝ f x) :=
  Covector.ofCovector_toCovector _

@[simp]
theorem pullbackForm_id (u : E → Covector E k) : pullbackForm id u = u := by
  ext x v
  simp

@[simp]
theorem pullbackForm_zero (f : E → F) : pullbackForm f (0 : F → Covector F k) = 0 := by
  ext x
  simp [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

@[simp]
theorem pullbackForm_add (f : E → F) (u v : F → Covector F k) :
    pullbackForm f (u + v) = pullbackForm f u + pullbackForm f v := by
  ext x
  simp [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

@[simp]
theorem pullbackForm_sub (f : E → F) (u v : F → Covector F k) :
    pullbackForm f (u - v) = pullbackForm f u - pullbackForm f v := by
  ext x
  simp [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

@[simp]
theorem pullbackForm_smul (f : E → F) (c : ℝ) (u : F → Covector F k) :
    pullbackForm f (c • u) = c • pullbackForm f u := by
  ext x
  simp [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

end Algebra

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {U : Opens E} {V : Opens F} {f : E → F} {k : ℕ} {K : ℝ≥0}
  {u : F → Covector F k} {w : F → Covector F (k + 1)}

/-- A pointwise estimate in the Gram norm via comparison with the operator norm. -/
theorem norm_pullbackForm_le {x : E} {L : ℝ} (h : ‖fderiv ℝ f x‖ ≤ L) (u : F → Covector F k) :
    ‖pullbackForm f u x‖ ≤ √((finrank ℝ E).choose k) * L ^ k * ‖u (f x)‖ := by
  refine (Covector.norm_le_sqrt_choose_mul_norm_ofCovector _).trans ?_
  rw [ofCovector_pullbackForm, mul_assoc, mul_comm (L ^ k)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul (Covector.norm_ofCovector_le _) (pow_le_pow_left₀ (norm_nonneg _) h _)
    (by positivity) (norm_nonneg _)

private theorem continuous_pullback_eval :
    Continuous (fun p : Covector F k × (E →L[ℝ] F) ↦
      Covector.toCovector (p.1.ofCovector.compContinuousLinearMap p.2)) := by
  simpa only [Function.comp_def, Covector.ofCovectorL_apply, Covector.ofCovectorL_symm_apply]
    using (Covector.ofCovectorL E k).symm.continuous.comp
      (((Covector.ofCovectorL F k).continuous.comp continuous_fst).compContinuousLinearMap
        continuous_snd)

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- Measurability of the pullback only requires measurability of the composed field. -/
theorem aestronglyMeasurable_pullbackForm (hu : AEStronglyMeasurable (u ∘ f) μ) :
    AEStronglyMeasurable (pullbackForm f u) μ := by
  borelize (E →L[ℝ] F)
  exact continuous_pullback_eval.comp_aestronglyMeasurable
    (hu.prodMk (measurable_fderiv ℝ f).aestronglyMeasurable)

section Smooth

variable [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ F] in
private theorem hasWeakExtDerivOn_pullback_of_contDiff (hf : ContDiff ℝ ∞ f)
    (hm : MapsTo f U V) (hω : ContDiffOn ℝ 1 (fun y ↦ (u y).ofCovector) V) :
    HasWeakExtDerivOn μ U (pullbackForm f u)
      (pullbackForm f fun y ↦ Covector.toCovector (extDeriv (fun z ↦ (u z).ofCovector) y)) := by
  have h : ContDiffOn ℝ 1 (pullbackForm f u) U := by
    intro x hx
    have hpb := (hf.contDiffAt (x := x) |>.of_le (by simp : (1 : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞)))
      |>.differentialForm_pullback (hω.contDiffAt (V.isOpen.mem_nhds (hm hx)))
    simpa +unfoldPartialApp only [Function.comp_def, Covector.ofCovectorL_symm_apply,
      pullbackForm] using
      ((Covector.ofCovectorL E k).symm.contDiff.contDiffAt.comp x hpb).contDiffWithinAt
        (s := (U : Set E))
  apply h.hasWeakExtDerivOn_extDeriv.congr_ae_deriv
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
  have hd := (hω.differentiableOn one_ne_zero).differentiableAt (V.isOpen.mem_nhds (hm hx))
  simp only [ofCovector_pullbackForm, extDeriv_pullback hd hf.contDiffAt (by simp)]
  simp [pullbackForm]

omit [μ.IsAddHaarMeasure] in
private theorem pullback_approximation {g : ℕ → E → F} {s : Set F}
    [IsFiniteMeasure (μ.restrict U)] (hs : IsCompact s) (hu : ContinuousOn u s)
    (hg : ∀ n, LipschitzWith K (g n)) (hm : ∀ n, MapsTo (g n) U s)
    (ht : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)))
    (hd : ∀ᵐ x ∂μ.restrict U, Tendsto (fun n ↦ fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ f x))) :
    (∀ n, MemLp (pullbackForm (g n) u) 1 (μ.restrict U)) ∧
      Tendsto (fun n ↦ eLpNorm (pullbackForm (g n) u - pullbackForm f u) 1 (μ.restrict U))
        atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hu
  have hmeas (n) : AEStronglyMeasurable (pullbackForm (g n) u) (μ.restrict U) :=
    aestronglyMeasurable_pullbackForm
      ((hu.comp (hg n).continuous.continuousOn (hm n)).aestronglyMeasurable U.isOpen.measurableSet)
  have hb (n) : ∀ᵐ x ∂μ.restrict U, ‖pullbackForm (g n) u x‖ ≤
      √((finrank ℝ E).choose k) * (K : ℝ) ^ k * B := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    exact (norm_pullbackForm_le (norm_fderiv_le_of_lipschitz ℝ (hg n)) u).trans
      (mul_le_mul_of_nonneg_left (hB _ (hm n hx)) (by positivity))
  refine ⟨fun n ↦ MemLp.of_bound (hmeas n) _ (hb n),
    tendsto_eLpNorm_sub_of_ae_norm_le ENNReal.one_ne_top hmeas hb ?_⟩
  filter_upwards [hd, ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
  have hxg := ht x
  have hxs := hs.isClosed.mem_of_tendsto hxg (.of_forall fun n ↦ hm n hxU)
  exact continuous_pullback_eval.continuousAt.tendsto.comp
    (((hu _ hxs).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hxg (.of_forall fun n ↦ hm n hxU))).prodMk_nhds hx)

private theorem hasWeakExtDerivOn_pullback_ball (hf : LipschitzWith K f)
    (hu : ContDiffOn ℝ 1 u V) {x : E} {r R : ℝ} (hR : 0 < R)
    (hV : closedBall (f x) R ⊆ V) (hm : MapsTo f (ball x r) (ball (f x) (R / 2))) :
    HasWeakExtDerivOn μ ⟨ball x r, isOpen_ball⟩ (pullbackForm f u)
      (pullbackForm f fun y ↦ Covector.toCovector (extDeriv (fun z ↦ (u z).ofCovector) y)) := by
  let B : Opens E := ⟨ball x r, isOpen_ball⟩
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨g, hg, hlip, ht, hd⟩ := hf.exists_seq_contDiff_lipschitzWith_tendstoUniformly_ae_fderiv
    (isCompact_closedBall x r)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 ht _ (half_pos hR))
  let a (i : ℕ) := g (i + N)
  have ha (i) : MapsTo (a i) B (closedBall (f x) R) := by
    intro y hy
    apply mem_closedBall.2
    have h₁ := hN (i + N) (Nat.le_add_left _ _) y
    have h₂ := mem_ball.1 (hm hy)
    exact (dist_triangle_left _ _ (f y)).trans (by linarith [dist_comm (f y) (g (i + N) y)])
  have hda : ∀ᵐ y ∂μ.restrict B, Tendsto (fun i ↦ fderiv ℝ (a i) y) atTop
      (𝓝 (fderiv ℝ f y)) := by
    have hac := (Measure.absolutelyContinuous_isAddHaarMeasure μ Measure.addHaar).restrict
      (closedBall x r)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall
      (hd.filter_mono hac.ae_le)] with y hy
    exact hy.comp (tendsto_add_atTop_nat N)
  have hlim {j : ℕ} {v : F → Covector F j} (hv : ContinuousOn v V) :=
    pullback_approximation (isCompact_closedBall (f x) R) (hv.mono hV)
      (fun i ↦ hlip (i + N)) ha (fun y ↦ (ht.tendsto_at y).comp (tendsto_add_atTop_nat N)) hda
  have hω : ContDiffOn ℝ 1 (fun y ↦ (u y).ofCovector) V := by
    simpa only [Function.comp_def, Covector.ofCovectorL_apply] using
      (Covector.ofCovectorL F k).contDiff.comp_contDiffOn hu
  have hw : ContinuousOn (fun y ↦ Covector.toCovector
      (extDeriv (fun z ↦ (u z).ofCovector) y)) V := by
    simpa only [Function.comp_def, Covector.ofCovectorL_symm_apply] using
      (Covector.ofCovectorL F (k + 1)).symm.continuous.comp_continuousOn
        (contDiffOn_extDeriv (r := 0) hω V.isOpen (by simp)).continuousOn
  obtain ⟨hu₁, htu⟩ := hlim hu.continuousOn
  obtain ⟨hw₁, htw⟩ := hlim hw
  exact hasWeakExtDerivOn_of_tendsto_eLpNorm hu₁ hw₁ (.of_forall fun i ↦
    hasWeakExtDerivOn_pullback_of_contDiff (hg _) ((ha i).mono_right hV) hω) htu htw

/-- A locally Lipschitz map pulls back a C¹ form and its classical exterior derivative
to a weak exterior derivative pair. The source and target may have different dimensions. -/
theorem _root_.ContDiffOn.hasWeakExtDerivOn_pullback (hu : ContDiffOn ℝ 1 u V)
    (hf : LocallyLipschitzOn U f) (hm : MapsTo f U V) :
    HasWeakExtDerivOn μ U (pullbackForm f u)
      (pullbackForm f fun y ↦ Covector.toCovector (extDeriv (fun z ↦ (u z).ofCovector) y)) := by
  refine hasWeakExtDerivOn_iff_locally.2 fun x hx ↦ ?_
  obtain ⟨L, s, hs, hl⟩ := hf hx
  rw [U.isOpen.nhdsWithin_eq hx] at hs
  obtain ⟨g, hg, heq⟩ := hl.extend_finite_dimension
  obtain ⟨R, hR, hV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (V.isOpen.mem_nhds (heq (mem_of_mem_nhds hs) ▸ hm hx : g x ∈ V))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hs (hg.continuous.continuousAt (x := x) (ball_mem_nhds (g x) (half_pos hR))))
  have he {j : ℕ} (v : F → Covector F j) :
      pullbackForm g v =ᵐ[μ.restrict (ball x r)] pullbackForm f v := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hey : g =ᶠ[𝓝 y] f := (isOpen_ball.eventually_mem hy).mono fun z hz ↦
      (heq (hsub hz).1).symm
    simp only [pullbackForm, hey.eq_of_nhds, hey.fderiv_eq]
  have h := hasWeakExtDerivOn_pullback_ball (μ := μ) hg hu hR hV
    (r := r) (fun _ hy ↦ (hsub hy).2)
  exact ⟨_, mem_ball_self hr, (h.congr_ae (he _)).congr_ae_deriv (he _)⟩

end Smooth

open scoped ENNReal

variable [MeasurableSpace F] {ν : Measure F} {C p : ℝ≥0∞}

/-- The pullback estimate for a map with bounded derivative and dominated pushforward.
The binomial factor comes from comparing the two norms on the source covectors. -/
theorem eLpNorm_pullbackForm_le (hf : AEMeasurable f μ) (hmap : μ.map f ≤ C • ν)
    (hd : ∀ᵐ x ∂μ, ‖fderiv ℝ f x‖ ≤ K) (hu : AEStronglyMeasurable u ν) (p : ℝ≥0∞) :
    eLpNorm (pullbackForm f u) p μ ≤
      ENNReal.ofReal (√((finrank ℝ E).choose k) * (K : ℝ) ^ k) *
        (C ^ (1 / p).toReal * eLpNorm u p ν) := by
  have hq := QuasiMeasurePreserving.of_map_le_smul hf hmap
  have h := aestronglyMeasurable_pullbackForm (hu.comp_quasiMeasurePreserving hq)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := u ∘ f) h
    (hd.mono fun _ hx ↦ norm_pullbackForm_le hx u) p).trans ?_
  exact mul_le_mul_right (eLpNorm_comp_le_of_map_le_smul hf hmap p) _

/-- Pullback preserves membership in every Lᵖ space, including the essential supremum
endpoint, for maps with bounded derivative and dominated pushforward. -/
theorem _root_.MeasureTheory.MemLp.pullbackForm (hu : MemLp u p ν)
    (hf : AEMeasurable f μ) (hC : C ≠ ⊤) (hmap : μ.map f ≤ C • ν)
    (hd : ∀ᵐ x ∂μ, ‖fderiv ℝ f x‖ ≤ K) : MemLp (pullbackForm f u) p μ := by
  have h := (hu.of_measure_le_smul hC hmap).comp_of_map hf
  exact h.of_le_mul (aestronglyMeasurable_pullbackForm h.aestronglyMeasurable)
    (hd.mono fun _ hx ↦ norm_pullbackForm_le hx u)

section Lp

variable (hf : AEMeasurable f μ) (hC : C ≠ ⊤) (hmap : μ.map f ≤ C • ν)
  (hd : ∀ᵐ x ∂μ, ‖fderiv ℝ f x‖ ≤ K) [Fact (1 ≤ p)]

/-- Pullback on Lᵖ classes of forms. The pushforward bound controls precomposition, while
the derivative bound controls pointwise application in the alternating slots. -/
def pullbackFormL : Lp (Covector F k) p ν →L[ℝ] Lp (Covector E k) p μ := by
  borelize (E →L[ℝ] F)
  have hD := memLp_top_of_bound (measurable_fderiv ℝ f).aestronglyMeasurable K hd
  exact (Covector.ofCovectorL E k).symm.toContinuousLinearMap.compLpL p μ ∘L
    Lp.operatorMultiplication p ((hD.compContinuousLinearMapCLM (Fin k) ℝ).toLp _) ∘L
    (Covector.ofCovectorL F k).toContinuousLinearMap.compLpL p μ ∘L
    Lp.compOfMapLeSmul ℝ hf hC hmap

/-- Pullback on Lᵖ classes can be computed using any representative. -/
theorem coeFn_pullbackFormL {v : Lp (Covector F k) p ν} (hv : v =ᵐ[ν] u) :
    pullbackFormL hf hC hmap hd v =ᵐ[μ] pullbackForm f u := by
  borelize (E →L[ℝ] F)
  have hD := memLp_top_of_bound (measurable_fderiv ℝ f).aestronglyMeasurable K hd
  let a := Lp.compOfMapLeSmul ℝ hf hC hmap v
  let b := (Covector.ofCovectorL F k).toContinuousLinearMap.compLpL p μ a
  let A : Lp ((F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) ⊤ μ :=
    (hD.compContinuousLinearMapCLM (Fin k) ℝ).toLp _
  have ha : a =ᵐ[μ] u ∘ f := (Lp.coeFn_compOfMapLeSmul hf hC hmap v).trans
    ((QuasiMeasurePreserving.of_map_le_smul hf hmap).ae_eq_comp hv)
  have hb : b =ᵐ[μ] _ := (Covector.ofCovectorL F k).toContinuousLinearMap.coeFn_compLpL a
  refine ((Covector.ofCovectorL E k).symm.toContinuousLinearMap.coeFn_compLpL
    (Lp.operatorMultiplication p A b)).trans ?_
  have hAeq : A =ᵐ[μ] _ := (hD.compContinuousLinearMapCLM (Fin k) ℝ).coeFn_toLp
  filter_upwards [Lp.operatorMultiplication_ae A b, hAeq,
    ha, hb] with x hx hA hax hbx
  simp only [Function.comp_apply, hx, hbx, hax, hA, ContinuousLinearEquiv.coe_coe,
    Covector.ofCovectorL_apply, Covector.ofCovectorL_symm_apply, pullbackForm,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

/-- The Lᵖ norm bound for pullback, with separate factors for the derivative and the
distortion of measure. -/
theorem norm_pullbackFormL_le (v : Lp (Covector F k) p ν) :
    ‖pullbackFormL hf hC hmap hd v‖ ≤
      √((finrank ℝ E).choose k) * (K : ℝ) ^ k * (C ^ (1 / p).toReal).toReal * ‖v‖ := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC) (Lp.eLpNorm_ne_top v)))
    (eLpNorm_pullbackForm_le hf hmap hd (Lp.aestronglyMeasurable v) p)
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_pullbackFormL hf hC hmap hd (v := v) .rfl),
    Lp.norm_def]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
    0 ≤ √((finrank ℝ E).choose k) * (K : ℝ) ^ k), mul_assoc] using h

end Lp

section Weak

variable [BorelSpace F] [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

open WpForm in
private theorem pullback_of_memLp_one (h : HasWeakExtDerivOn ν V u w)
    (hu : MemLp u 1 (ν.restrict V)) (hw : MemLp w 1 (ν.restrict V))
    (hf : LipschitzOnWith K f U) (hm : MapsTo f U V) (hC : C ≠ ⊤)
    (hmap : (μ.restrict U).map f ≤ C • ν.restrict V) :
    HasWeakExtDerivOn μ U (pullbackForm f u) (pullbackForm f w) := by
  let v := WpForm.mk (hu.toLp _) (hw.toLp _)
    ((h.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv hw.coeFn_toLp.symm)
  obtain ⟨a, b, hb, heq, ht⟩ := exists_contDiffOn_approximation ENNReal.one_ne_top v
  let c (i : ℕ) (y : F) := Covector.toCovector (_root_.extDeriv (fun z ↦ (b i z).ofCovector) y)
  have hb₁ (i) := (hb i).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hc (i) : extDeriv (a i) =ᵐ[ν.restrict V] c i :=
    ((hasWeakExtDerivOn (a i)).congr_ae (heq i)).ae_eq_extDeriv (hb₁ i)
  have hfm : AEMeasurable f (μ.restrict U) :=
    hf.continuousOn.aemeasurable U.isOpen.measurableSet
  have hd := hf.ae_norm_fderiv_le ℝ (μ := μ) U.isOpen
  let T (j : ℕ) := pullbackFormL (k := j) (p := 1) hfm hC hmap hd
  have hcl := isClosed_weakExtDerivPMap (μ := μ) (Ω := U) (p := 1) (k := k)
  rw [LinearPMap.IsClosed] at hcl
  have hlim := ((T k ∘L value).continuous.continuousAt.tendsto.comp ht).prodMk_nhds
    ((T (k + 1) ∘L extDeriv).continuous.continuousAt.tendsto.comp ht)
  have hgraph := hcl.mem_of_tendsto hlim <| .of_forall fun i ↦
    mem_graph_weakExtDerivPMap_iff.mpr <|
      (((hb₁ i).hasWeakExtDerivOn_pullback hf.locallyLipschitzOn hm).congr_ae
        (coeFn_pullbackFormL hfm hC hmap hd (heq i)).symm).congr_ae_deriv
        (coeFn_pullbackFormL hfm hC hmap hd (hc i)).symm
  have hv : value v =ᵐ[ν.restrict V] u := by rw [value_mk]; exact hu.coeFn_toLp
  have hv' : extDeriv v =ᵐ[ν.restrict V] w := by rw [extDeriv_mk]; exact hw.coeFn_toLp
  exact ((mem_graph_weakExtDerivPMap_iff.mp hgraph).congr_ae
    (coeFn_pullbackFormL hfm hC hmap hd hv)).congr_ae_deriv
    (coeFn_pullbackFormL hfm hC hmap hd hv')

/-- Pullback commutes with the weak exterior derivative for locally Lipschitz maps of
bounded compression. The pushforward bound ensures that changing representatives on a
null set has no effect. Neither the form nor its derivative needs global integrability. -/
theorem HasWeakExtDerivOn.pullback (h : HasWeakExtDerivOn ν V u w)
    (hf : LocallyLipschitzOn U f) (hm : MapsTo f U V) (hC : C ≠ ⊤)
    (hmap : (μ.restrict U).map f ≤ C • ν.restrict V) :
    HasWeakExtDerivOn μ U (pullbackForm f u) (pullbackForm f w) := by
  refine hasWeakExtDerivOn_iff_locally.2 fun x hx ↦ ?_
  obtain ⟨R, hR, hV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (V.isOpen.mem_nhds (hm hx))
  let W : Opens F := ⟨ball (f x) R, isOpen_ball⟩
  have hWV : W ≤ V := ball_subset_closedBall.trans hV
  obtain ⟨L, s, hs, hl⟩ := hf hx
  rw [U.isOpen.nhdsWithin_eq hx] at hs
  have hfx := hf.continuousOn.continuousAt (U.isOpen.mem_nhds hx)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs
    (inter_mem (U.isOpen.mem_nhds hx) (hfx (ball_mem_nhds (f x) hR))))
  let B : Opens E := ⟨ball x r, isOpen_ball⟩
  have hBW : MapsTo f B W := fun _ hy ↦ (hsub hy).2.2
  have hmem {j : ℕ} {g : F → Covector F j} (hg : LocallyIntegrableOn g V ν) :
      MemLp g 1 (ν.restrict W) := memLp_one_iff_integrable.mpr
    ((hg.integrableOn_compact_subset hV (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  refine ⟨B, mem_ball_self hr, pullback_of_memLp_one (h.mono hWV)
    (hmem h.locallyIntegrableOn) (hmem h.locallyIntegrableOn_deriv)
    (hl.mono (hsub.trans inter_subset_left)) hBW hC ?_⟩
  have hfm : AEMeasurable f (μ.restrict U) :=
    hf.continuousOn.aemeasurable U.isOpen.measurableSet
  have hle := Measure.restrict_mono_measure hmap (W : Set F)
  rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hWV,
    Measure.restrict_map_of_aemeasurable hfm W.isOpen.measurableSet] at hle
  apply le_trans _ hle
  apply Measure.map_mono_of_aemeasurable _ hfm.restrict
  rw [Measure.restrict_restrict' U.isOpen.measurableSet]
  exact Measure.restrict_mono_set _ (fun y hy ↦ ⟨hBW hy, (hsub hy).2.1⟩)

namespace WpForm

variable [Fact (1 ≤ p)] (hf : LocallyLipschitzOn U f) (hm : MapsTo f U V) (hC : C ≠ ⊤)
  (hmap : (μ.restrict U).map f ≤ C • ν.restrict V)
  (hd : ∀ᵐ x ∂μ.restrict U, ‖fderiv ℝ f x‖ ≤ K)

include hm in
private theorem hasWeakExtDerivOn_pullbackFormL (v : WpForm ν V p k) :
    HasWeakExtDerivOn μ U
      (pullbackFormL (hf.continuousOn.aemeasurable U.isOpen.measurableSet) hC hmap hd (value v))
      (pullbackFormL (hf.continuousOn.aemeasurable U.isOpen.measurableSet) hC hmap hd
        (extDeriv v)) := by
  have hfm : AEMeasurable f (μ.restrict U) := hf.continuousOn.aemeasurable U.isOpen.measurableSet
  exact (((hasWeakExtDerivOn v).pullback hf hm hC hmap).congr_ae
    (coeFn_pullbackFormL hfm hC hmap hd .rfl).symm).congr_ae_deriv
    (coeFn_pullbackFormL hfm hC hmap hd .rfl).symm

/-- The bounded pullback of Sobolev forms by a locally Lipschitz map with bounded
derivative and dominated pushforward. Both bounds may be essential bounds. -/
def pullback : WpForm ν V p k →L[ℝ] WpForm μ U p k where
  toFun v := mk _ _ (hasWeakExtDerivOn_pullbackFormL hf hm hC hmap hd v)
  map_add' v v' := by apply ext; simp
  map_smul' c v := by apply ext; simp
  cont := by
    apply isClosedEmbedding_value_prod_extDeriv.isInducing.continuous_iff.mpr
    simp only [Function.comp_def, ContinuousLinearMap.prod_apply, value_mk, extDeriv_mk]
    fun_prop

/-- The value of the pullback is the Lᵖ pullback of the value. -/
@[simp]
theorem value_pullback (v : WpForm ν V p k) :
    value (pullback hf hm hC hmap hd v) =
      pullbackFormL (hf.continuousOn.aemeasurable U.isOpen.measurableSet) hC hmap hd (value v) :=
  value_mk _ _ _

/-- Pullback commutes with weak exterior differentiation in Lᵖ. -/
@[simp]
theorem extDeriv_pullback (v : WpForm ν V p k) :
    extDeriv (pullback hf hm hC hmap hd v) =
      pullbackFormL (hf.continuousOn.aemeasurable U.isOpen.measurableSet) hC hmap hd (extDeriv v) :=
  extDeriv_mk _ _ _

/-- Pullback is a cochain map on the graph spaces. -/
@[simp]
theorem extDerivForm_pullback (v : WpForm ν V p k) :
    extDerivForm (pullback hf hm hC hmap hd v) =
      pullback hf hm hC hmap hd (extDerivForm v) :=
  ext (by simp)

/-- Explicit graph norm bound, valid also at infinite exponent. -/
theorem norm_pullback_le (v : WpForm ν V p k) :
    ‖pullback hf hm hC hmap hd v‖ ≤
      (√((finrank ℝ E).choose k) * (K : ℝ) ^ k +
        √((finrank ℝ E).choose (k + 1)) * (K : ℝ) ^ (k + 1)) *
      (C ^ (1 / p).toReal).toReal * ‖v‖ := by
  refine (norm_le_norm_value_add_norm_extDeriv _).trans ?_
  rw [value_pullback, extDeriv_pullback, add_mul, add_mul]
  exact add_le_add ((norm_pullbackFormL_le _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (norm_value_le v) (by positivity)))
    ((norm_pullbackFormL_le _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (norm_extDeriv_le v) (by positivity)))

/-- A continuous left inverse into the source keeps the support of a pulled-back test
form inside a compact subset of the source. Hence pullback preserves zero boundary values
for finite exponents. -/
theorem pullback_mem_wpForm0Submodule (hp : p ≠ ⊤) {g : F → E}
    (hg : ContinuousOn g V) (hgm : MapsTo g V U) (hgf : LeftInvOn g f U)
    {v : WpForm ν V p k} (hv : v ∈ wpForm0Submodule ν V p k) :
    pullback hf hm hC hmap hd v ∈ wpForm0Submodule μ U p k := by
  have hc := (wpForm0Submodule μ U p k).isClosed.preimage
    (pullback (p := p) (k := k) hf hm hC hmap hd).continuous
  refine closure_minimal ?_ hc ((mem_wpForm0Submodule_iff v).mp hv)
  rintro _ ⟨φ, rfl⟩
  let b := (U : Set E).indicator (pullbackForm f φ)
  have hK := φ.hasCompactSupport.isCompact.image_of_continuousOn (hg.mono φ.tsupport_subset)
  have hs : tsupport b ⊆ g '' tsupport φ := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    have hxU := Set.support_indicator_subset hx
    refine ⟨f x, ?_, hgf hxU⟩
    by_contra h
    exact hx (by simp [b, hxU, pullbackForm, image_eq_zero_of_notMem_tsupport h,
      ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply])
  refine mem_wpForm0Submodule_of_hasCompactSupport hp _ (u := b) ?_
    (hK.of_isClosed_subset (isClosed_tsupport _) hs)
    (hs.trans (image_subset_iff.mpr (φ.tsupport_subset.trans hgm)))
  rw [value_pullback, value_ofTestFunctionL]
  exact (coeFn_pullbackFormL _ _ _ _ (TestFunction.coeFn_ambientToLp φ)).trans
    (indicator_ae_eq_restrict U.isOpen.nullMeasurableSet).symm

end WpForm

end Weak

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti TauCeti.WpForm
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : OpenPartialHomeomorph E E)
  {K L : ℝ≥0} (he : LipschitzOnWith K e e.source) (hi : LipschitzOnWith L e.symm e.target)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

private def wpFormPullback :
    WpForm volume ⟨e.target, e.open_target⟩ p k →L[ℝ] WpForm volume ⟨e.source, e.open_source⟩ p k :=
  WpForm.pullback (U := ⟨e.source, e.open_source⟩) (V := ⟨e.target, e.open_target⟩)
    he.locallyLipschitzOn e.mapsTo (by finiteness)
    (e.map_restrict_volume_le_smul hi) (he.ae_norm_fderiv_le ℝ e.open_source)

private theorem value_wpFormPullback (v : WpForm volume ⟨e.target, e.open_target⟩ p k)
    {a : E → Covector E k} (ha : value v =ᵐ[volume.restrict e.target] a) :
    value (e.wpFormPullback he hi v) =ᵐ[volume.restrict e.source] pullbackForm e a := by
  rw [wpFormPullback, value_pullback]
  exact coeFn_pullbackFormL _ _ _ _ ha

private theorem wpFormPullback_symm_wpFormPullback
    (v : WpForm volume ⟨e.target, e.open_target⟩ p k) :
    e.symm.wpFormPullback hi he (e.wpFormPullback he hi v) = v := by
  have hq := QuasiMeasurePreserving.of_map_le_smul
    (e.symm.continuousOn.aemeasurable e.open_target.measurableSet)
    (e.symm.map_restrict_volume_le_smul he)
  have hdiff : ∀ᵐ x ∂volume.restrict e.source, DifferentiableAt ℝ e x :=
    (ae_restrict_iff' e.open_source.measurableSet).mpr
      (he.locallyLipschitzOn.ae_differentiableAt_of_mem e.open_source)
  refine WpForm.ext (Lp.ext ?_)
  refine (e.symm.value_wpFormPullback hi he _ (e.value_wpFormPullback he hi v .rfl)).trans ?_
  filter_upwards [ae_restrict_mem e.open_target.measurableSet, hq.ae hdiff,
    ae_restrict_of_ae (hi.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) e.open_target)] with x hx hd hd'
  ext t
  simp only [ofCovector_pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, e.right_inv hx, e.fderiv_apply_fderiv_symm_apply hx hd (hd' hx)]
  rfl

variable (p k) in
/-- Bi-Lipschitz changes of variables give continuous linear equivalences of Sobolev
spaces of differential forms, in all degrees and for all exponents from one to infinity. -/
def wpFormEquiv :
    WpForm volume ⟨e.target, e.open_target⟩ p k ≃L[ℝ] WpForm volume ⟨e.source, e.open_source⟩ p k :=
  ContinuousLinearEquiv.ofContinuousLinearMap (e.wpFormPullback he hi)
    (e.symm.wpFormPullback hi he)
    (ContinuousLinearMap.ext (e.symm.wpFormPullback_symm_wpFormPullback hi he))
    (ContinuousLinearMap.ext (e.wpFormPullback_symm_wpFormPullback he hi))

variable (p k) in
/-- The inverse equivalence is pullback by the inverse chart. -/
@[simp]
theorem wpFormEquiv_symm : (e.wpFormEquiv he hi p k).symm = e.symm.wpFormEquiv hi he p k :=
  (rfl)

/-- The forward equivalence acts by the Sobolev pullback with volume distortion at most
the inverse Lipschitz constant raised to the ambient dimension. -/
theorem wpFormEquiv_apply (v : WpForm volume ⟨e.target, e.open_target⟩ p k) :
    e.wpFormEquiv he hi p k v =
      WpForm.pullback (U := ⟨e.source, e.open_source⟩) he.locallyLipschitzOn e.mapsTo
        (by finiteness) (e.map_restrict_volume_le_smul hi)
        (he.ae_norm_fderiv_le ℝ e.open_source) v :=
  (rfl)

/-- The equivalence intertwines successive differentials of the Sobolev complexes. -/
theorem extDerivForm_wpFormEquiv (v : WpForm volume ⟨e.target, e.open_target⟩ p k) :
    extDerivForm (e.wpFormEquiv he hi p k v) = e.wpFormEquiv he hi p (k + 1) (extDerivForm v) := by
  rw [wpFormEquiv_apply, wpFormEquiv_apply, extDerivForm_pullback]

private theorem wpFormEquiv_mem (hp : p ≠ ⊤)
    {v : WpForm volume ⟨e.target, e.open_target⟩ p k}
    (hv : v ∈ wpForm0Submodule volume ⟨e.target, e.open_target⟩ p k) :
    e.wpFormEquiv he hi p k v ∈ wpForm0Submodule volume ⟨e.source, e.open_source⟩ p k := by
  rw [wpFormEquiv_apply]
  exact pullback_mem_wpForm0Submodule _ _ _ _ _ hp e.symm.continuousOn e.mapsTo_symm e.leftInvOn hv

/-- The equivalence restricts to a bijection between the zero-boundary spaces. -/
theorem wpFormEquiv_mem_wpForm0Submodule_iff (hp : p ≠ ⊤)
    (v : WpForm volume ⟨e.target, e.open_target⟩ p k) :
    e.wpFormEquiv he hi p k v ∈ wpForm0Submodule volume ⟨e.source, e.open_source⟩ p k ↔
      v ∈ wpForm0Submodule volume ⟨e.target, e.open_target⟩ p k := by
  refine ⟨fun hv ↦ ?_, e.wpFormEquiv_mem he hi hp⟩
  rw [← (e.wpFormEquiv he hi p k).symm_apply_apply v, wpFormEquiv_symm]
  exact e.symm.wpFormEquiv_mem hi he hp hv

end OpenPartialHomeomorph
