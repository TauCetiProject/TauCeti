/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Integration by parts against a vector field

For a compactly supported `C¹` function `w` on a finite-dimensional real space and a vector field
`F` that is `C¹` near the support of `w`, the derivative of `w` along `F` integrates to minus
`w` times the divergence `div F = trace (DF)`:

`∫ Dw(x) (F x) = -∫ (div F)(x) w(x)`

against every additive Haar measure (`TauCeti.integral_fderiv_apply_eq_neg_integral_trace_mul`).
It is the vanishing of the integral of the divergence of the compactly supported field `w F`.

For the radial field `‖x‖ ^ s x` on an inner product space of dimension `n`, whose divergence is
`(n + s) ‖x‖ ^ s` away from the origin, this gives, for `w` vanishing near the origin,

`∫ ‖x‖ ^ s Dw(x) x = -(n + s) ∫ ‖x‖ ^ s w(x)`

(`TauCeti.integral_norm_rpow_mul_fderiv_apply_self`), the identity behind the ground state
representation of Hardy's inequality.

## Main results

* `TauCeti.integral_fderiv_apply_eq_neg_integral_trace_mul`: integration by parts against a
  vector field.
* `TauCeti.integral_trace_fderiv_eq_zero_of_hasCompactSupport` and
  `TauCeti.integral_trace_fderiv_eq_zero_of_integrable`: the integral of the divergence
  `trace (DF)` of a differentiable vector field vanishes when `F` is compactly supported or
  integrable.
* `TauCeti.integral_norm_rpow_mul_fderiv_apply_self`: its form for the radial fields
  `‖x‖ ^ s x`.
-/

public section

namespace TauCeti

open MeasureTheory Filter Module
open scoped Topology

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Integration by parts against a vector field.** For a compactly supported `C¹` function
`w` and a vector field `F` that is `C¹` at every point of the support of `w`,
`∫ Dw(x) (F x) = -∫ (div F)(x) w(x)`, where `div F = trace (DF)`. Nothing is assumed about `F`
away from the support of `w`. -/
theorem integral_fderiv_apply_eq_neg_integral_trace_mul {w : E → ℝ} {F : E → E}
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w)
    (hF : ∀ x ∈ tsupport w, ContDiffAt ℝ 1 F x) :
    ∫ x, fderiv ℝ w x (F x) ∂μ =
      -∫ x, LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) * w x ∂μ := by
  -- a globally `C¹` field `G` agreeing with `F` near the support of `w`
  obtain ⟨G, hG, -, hGF⟩ := hc.isCompact.exists_contDiff_eventuallyEq 1 hF
  have h₁ (x : E) : fderiv ℝ w x (F x) = fderiv ℝ w x (G x) := by
    by_cases hx : x ∈ tsupport w
    · rw [(hGF x hx).eq_of_nhds]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  have h₂ (x : E) : LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) * w x =
      LinearMap.trace ℝ E (fderiv ℝ G x : E →ₗ[ℝ] E) * w x := by
    by_cases hx : x ∈ tsupport w
    · rw [(hGF x hx).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp only [h₁, h₂]
  have hdw : Continuous fun x ↦ fderiv ℝ w x := hw.continuous_fderiv one_ne_zero
  have hdG : Continuous fun x ↦ fderiv ℝ G x := hG.continuous_fderiv one_ne_zero
  -- the divergence of `w G` is `Dw(G) + w div G`, and it integrates to zero
  have htr (x : E) : LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ w y • G y) x : E →ₗ[ℝ] E) =
      fderiv ℝ w x (G x) + LinearMap.trace ℝ E (fderiv ℝ G x : E →ₗ[ℝ] E) * w x := by
    rw [trace_fderiv_smul (hw.differentiable one_ne_zero x) (hG.differentiable one_ne_zero x)]
    ring
  have hzero : ∫ x, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ w y • G y) x : E →ₗ[ℝ] E) ∂μ = 0 := by
    have hW : ContDiff ℝ 1 fun y ↦ w y • G y := hw.smul hG
    have hWc : HasCompactSupport fun y ↦ w y • G y := hc.smul_right
    simp_rw [← traceCLM_apply]
    rw [(traceCLM ℝ E).integral_comp_comm ((hW.continuous_fderiv one_ne_zero)
      |>.integrable_of_hasCompactSupport (hWc.fderiv (𝕜 := ℝ))),
      integral_fderiv_eq_zero_of_hasCompactSupport hW hWc, map_zero]
  have hi₁ : Integrable (fun x ↦ fderiv ℝ w x (G x)) μ :=
    (hdw.clm_apply hG.continuous).integrable_of_hasCompactSupport
      ((hc.fderiv (𝕜 := ℝ)).mono' fun x hx ↦ subset_tsupport _ <|
        Function.mem_support.2 fun h ↦ Function.mem_support.1 hx (by simp [h]))
  have hi₂ : Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ G x : E →ₗ[ℝ] E) * w x) μ :=
    ((continuous_trace.comp hdG).mul hw.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  simp_rw [htr] at hzero
  rw [integral_add hi₁ hi₂] at hzero
  linarith

/-- Coordinate form of the divergence theorem for a compactly supported differentiable field on
`Fin (m + 1) → ℝ` with integrable divergence. -/
private theorem integral_sum_fderiv_pi_eq_zero_of_hasCompactSupport {m : ℕ}
    {G : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)} (hGd : Differentiable ℝ G)
    (hGc : HasCompactSupport G)
    (hdivG : Integrable (fun y ↦ ∑ i : Fin (m + 1), fderiv ℝ G y (Pi.single i 1) i)) :
    ∫ y, ∑ i : Fin (m + 1), fderiv ℝ G y (Pi.single i 1) i = 0 := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport G ⊆ Metric.ball 0 R := by
    obtain ⟨R, hR⟩ := hGc.isCompact.isBounded.subset_ball (0 : Fin (m + 1) → ℝ)
    exact ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  let a : Fin (m + 1) → ℝ := fun _ ↦ -R
  let b : Fin (m + 1) → ℝ := fun _ ↦ R
  have hab : a ≤ b := fun _ ↦ by dsimp [a, b]; linarith
  have hG_out {y : Fin (m + 1) → ℝ} (hy : y ∉ Metric.ball (0 : Fin (m + 1) → ℝ) R) :
      G y = 0 ∧ fderiv ℝ G y = 0 := by
    have hnt : y ∉ tsupport G := fun h ↦ hy (hR h)
    exact ⟨image_eq_zero_of_notMem_tsupport hnt, fderiv_of_notMem_tsupport ℝ hnt⟩
  have hbox := integral_divergence_of_hasFDerivAt_off_countable a b hab G (fderiv ℝ G) ∅
    Set.countable_empty hGd.continuous.continuousOn (fun y _ ↦ (hGd y).hasFDerivAt)
    hdivG.integrableOn
  have hfaces (i : Fin (m + 1)) :
      (∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          G (i.insertNth (α := fun _ ↦ ℝ) (b i) x) i) -
        (∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          G (i.insertNth (α := fun _ ↦ ℝ) (a i) x) i) = 0 := by
    have hside (c : ℝ) (hc : |c| = R) (x : Fin m → ℝ) :
        G (i.insertNth (α := fun _ ↦ ℝ) c x) i = 0 := by
      have hnot : i.insertNth (α := fun _ ↦ ℝ) c x ∉ Metric.ball (0 : Fin (m + 1) → ℝ) R := by
        rw [Metric.mem_ball, dist_zero_right, not_lt]
        have := norm_le_pi_norm (i.insertNth (α := fun _ ↦ ℝ) c x) i
        simpa [hc] using this
      simp [(hG_out hnot).1]
    simp [hside (b i) (abs_of_pos hR0), hside (a i) (by simp [a, abs_of_pos hR0])]
  rw [← setIntegral_univ, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    MeasurableSet.univ (Set.subset_univ _) fun y hy ↦ ?_, hbox]
  · exact Finset.sum_eq_zero fun i _ ↦ hfaces i
  · have hnot : y ∉ Metric.ball (0 : Fin (m + 1) → ℝ) R := fun hball ↦ hy.2 ⟨fun i ↦
      (abs_lt.1 ((norm_le_pi_norm y i).trans_lt (by simpa [dist_zero_right] using hball))).1.le,
      fun i ↦
      (abs_lt.1 ((norm_le_pi_norm y i).trans_lt (by simpa [dist_zero_right] using hball))).2.le⟩
    simp [(hG_out hnot).2]

/-- **The divergence theorem for a differentiable compactly supported vector field.** On a
finite-dimensional real normed space, if `F` is differentiable everywhere with compact support,
then the integral of its divergence `trace (DF)` against an additive Haar measure vanishes
(trivially by `MeasureTheory.integral_undef` if `trace (DF)` is not integrable). -/
theorem integral_trace_fderiv_eq_zero_of_hasCompactSupport {F : E → E}
    (hF : Differentiable ℝ F) (hFc : HasCompactSupport F) :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) ∂μ = 0 := by
  by_cases hdiv : Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E)) μ
  swap
  · exact integral_undef hdiv
  cases hn : finrank ℝ E with
  | zero =>
    have : Subsingleton E := finrank_zero_iff.mp hn
    have hzero (x : E) : (fderiv ℝ F x : E →ₗ[ℝ] E) = 0 := Subsingleton.elim _ _
    simp [hzero]
  | succ m =>
    let e : E ≃L[ℝ] (Fin (m + 1) → ℝ) :=
      (finBasisOfFinrankEq ℝ E hn).equivFun.toContinuousLinearEquiv
    have : ((volume : Measure (Fin (m + 1) → ℝ)).map e.symm).IsAddHaarMeasure :=
      e.symm.isAddHaarMeasure_map volume
    have hμ : μ = Measure.addHaarScalarFactor μ ((volume : Measure _).map e.symm) •
        (volume : Measure (Fin (m + 1) → ℝ)).map e.symm :=
      Measure.isAddLeftInvariant_eq_smul _ _
    have hμ_pos : 0 < Measure.addHaarScalarFactor μ ((volume : Measure _).map e.symm) :=
      Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
    let G : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun y ↦ e (F (e.symm y))
    have hGd : Differentiable ℝ G := fun y ↦
      e.differentiableAt.comp y ((hF (e.symm y)).comp y e.symm.differentiableAt)
    have hGtr (y : Fin (m + 1) → ℝ) :
        (∑ i : Fin (m + 1), fderiv ℝ G y (Pi.single i 1) i) =
          LinearMap.trace ℝ E (fderiv ℝ F (e.symm y) : E →ₗ[ℝ] E) := by
      have hfderiv : fderiv ℝ G y = e.toContinuousLinearMap.comp
          ((fderiv ℝ F (e.symm y)).comp e.symm.toContinuousLinearMap) := by
        simpa [G, Function.comp_def] using
          (e.hasFDerivAt.comp y ((hF (e.symm y)).hasFDerivAt.comp y e.symm.hasFDerivAt)).fderiv
      have htr : LinearMap.trace ℝ (Fin (m + 1) → ℝ) (fderiv ℝ G y : _ →ₗ[ℝ] _) =
          LinearMap.trace ℝ E (fderiv ℝ F (e.symm y) : E →ₗ[ℝ] E) := by
        rw [hfderiv]
        exact LinearMap.trace_conj' (fderiv ℝ F (e.symm y) : E →ₗ[ℝ] E) e.toLinearEquiv
      rw [← htr, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin (m + 1)))]
      simp [Matrix.trace]
    have hme : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
    rw [hμ, ENNReal.smul_def,
      integrable_smul_measure (ENNReal.coe_ne_zero.mpr hμ_pos.ne') ENNReal.coe_ne_top,
      hme.integrable_map_iff] at hdiv
    rw [hμ, integral_smul_nnreal_measure, hme.integral_map]
    simp_rw [← hGtr]
    rw [integral_sum_fderiv_pi_eq_zero_of_hasCompactSupport hGd
      ((hFc.comp_homeomorph e.symm.toHomeomorph).comp_left e.map_zero)
      (hdiv.congr (.of_forall fun y ↦ (hGtr y).symm)), smul_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Dilated smooth bump cutoffs on a finite-dimensional real normed space: compactly supported
`C¹` functions `w n` with `0 ≤ w n ≤ 1`, `w n x → 1` pointwise, and `‖Dw n x‖ ≤ C / (n + 1)`. -/
private theorem exists_dilated_contDiff_cutoff :
    ∃ (C : ℝ) (w : ℕ → E → ℝ), 0 ≤ C ∧
      (∀ n, ContDiff ℝ 1 (w n)) ∧ (∀ n, HasCompactSupport (w n)) ∧
      (∀ n x, 0 ≤ w n x ∧ w n x ≤ 1) ∧
      (∀ n x, ‖fderiv ℝ (w n) x‖ ≤ C / ((n : ℝ) + 1)) ∧
      (∀ x, Tendsto (fun n ↦ w n x) atTop (𝓝 1)) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb : ContDiff ℝ 1 b := b.contDiff (n := (1 : ℕ∞))
  obtain ⟨C, hC⟩ := (hb.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, fun n x ↦ b (((n : ℝ) + 1)⁻¹ • x), hC0,
    fun n ↦ hb.comp (contDiff_id.const_smul ((n : ℝ) + 1)⁻¹),
    fun n ↦ b.hasCompactSupport.comp_smul (inv_ne_zero (by positivity)),
    fun _ _ ↦ ⟨b.nonneg, b.le_one⟩, fun n x ↦ ?_, fun x ↦ ?_⟩
  · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hd : HasFDerivAt (fun y : E ↦ b (((n : ℝ) + 1)⁻¹ • y)) _ x :=
      ((hb.differentiable one_ne_zero) (((n : ℝ) + 1)⁻¹ • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul ((n : ℝ) + 1)⁻¹)
    dsimp only
    rw [hd.fderiv, div_eq_mul_inv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      mul_le_mul (hC _) ((norm_smul_le _ _).trans ?_) (norm_nonneg _) hC0
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    exact mul_le_of_le_one_right (inv_nonneg.2 hpos.le) ContinuousLinearMap.norm_id_le
  · have hcomp := b.continuous.continuousAt.tendsto.comp
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x)
    simpa [Function.comp_def,
      b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] using hcomp

/-- Integration by parts for a compactly supported `C¹` weight `w` against a differentiable field
`F` whose weighted derivative and weighted divergence are integrable. -/
private theorem integral_fderiv_apply_add_mul_trace_eq_zero {w : E → ℝ} {F : E → E}
    (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (hF : Differentiable ℝ F)
    (hi1 : Integrable (fun x ↦ fderiv ℝ w x (F x)) μ)
    (hi2 : Integrable (fun x ↦ w x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E)) μ) :
    ∫ x, fderiv ℝ w x (F x) ∂μ +
      ∫ x, w x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) ∂μ = 0 := by
  have htr (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ w y • F y) x : E →ₗ[ℝ] E) =
        fderiv ℝ w x (F x) + w x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) := by
    rw [trace_fderiv_smul (hw.differentiable one_ne_zero x) (hF x), add_comm, mul_comm]
  rw [← integral_add hi1 hi2]
  simpa only [htr] using integral_trace_fderiv_eq_zero_of_hasCompactSupport
    ((hw.differentiable one_ne_zero).fun_smul hF) hwc.smul_right

/-- **The divergence theorem on the whole space.** On a finite-dimensional real normed space, if
a differentiable vector field `F` is integrable against an additive Haar measure, then the
integral of its divergence `trace (DF)` vanishes (trivially by `MeasureTheory.integral_undef`
if `trace (DF)` is not integrable). -/
theorem integral_trace_fderiv_eq_zero_of_integrable {F : E → E}
    (hF : Differentiable ℝ F) (hFi : Integrable F μ) :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) ∂μ = 0 := by
  by_cases hdiv : Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E)) μ
  swap
  · exact integral_undef hdiv
  obtain ⟨C, w, hC0, hw_cd, hw_supp, hw_mem, hw_deriv, hw_lim⟩ :=
    exists_dilated_contDiff_cutoff (E := E)
  have hbound_dw (n : ℕ) (x : E) : ‖fderiv ℝ (w n) x (F x)‖ ≤ C / ((n : ℝ) + 1) * ‖F x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hw_deriv n x) (norm_nonneg _))
  have hbound_w (n : ℕ) (x : E) :
      ‖w n x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E)‖ ≤
        ‖LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E)‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_mem n x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw_mem n x).2
  have hzero (n : ℕ) :
      ∫ x, fderiv ℝ (w n) x (F x) ∂μ +
        ∫ x, w n x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) ∂μ = 0 :=
    integral_fderiv_apply_add_mul_trace_eq_zero (hw_cd n) (hw_supp n) hF
      ((hFi.norm.const_mul _).mono' (((hw_cd n).continuous_fderiv one_ne_zero).clm_apply
        hF.continuous).aestronglyMeasurable (.of_forall (hbound_dw n)))
      (hdiv.norm.mono' ((hw_cd n).continuous.aestronglyMeasurable.mul hdiv.aestronglyMeasurable)
        (.of_forall (hbound_w n)))
  have ht1 : Tendsto (fun n ↦ ∫ x, fderiv ℝ (w n) x (F x) ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (α := E) (G := ℝ) (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ C * ‖F x‖)
      (fun n ↦ (((hw_cd n).continuous_fderiv one_ne_zero).clm_apply
        hF.continuous).aestronglyMeasurable) (hFi.norm.const_mul C)
      (fun n ↦ .of_forall fun x ↦ (hbound_dw n x).trans (mul_le_mul_of_nonneg_right
        (div_le_self hC0 (by linarith [Nat.cast_nonneg (α := ℝ) n])) (norm_nonneg _)))
      (.of_forall fun x ↦ squeeze_zero_norm (fun n ↦ hbound_dw n x) (by simpa [div_eq_mul_inv]
        using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).mul_const ‖F x‖))
  have ht2 : Tendsto (fun n ↦ ∫ x, w n x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) ∂μ)
      atTop (𝓝 (∫ x, LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun n ↦ (hw_cd n).continuous.aestronglyMeasurable
      |>.mul hdiv.aestronglyMeasurable) hdiv.norm (fun n ↦ .of_forall (hbound_w n))
      (.of_forall fun x ↦ by simpa using (hw_lim x).mul_const _)
  exact tendsto_nhds_unique (by simpa only [hzero, zero_add] using ht1.add ht2) tendsto_const_nhds

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Integration by parts against a radial field.** For a compactly supported `C¹` function `w`
vanishing near the origin and every real `s`,
`∫ ‖x‖ ^ s Dw(x) x = -(n + s) ∫ ‖x‖ ^ s w(x)` with `n = dim E`: the divergence of the field
`‖x‖ ^ s x` is `(n + s) ‖x‖ ^ s` away from the origin. -/
theorem integral_norm_rpow_mul_fderiv_apply_self (s : ℝ) {w : E → ℝ} (hw : ContDiff ℝ 1 w)
    (hc : HasCompactSupport w) (h0 : (0 : E) ∉ tsupport w) :
    ∫ x, ‖x‖ ^ s * fderiv ℝ w x x ∂μ = -((finrank ℝ E + s) * ∫ x, ‖x‖ ^ s * w x ∂μ) := by
  have hne {x : E} (hx : x ∈ tsupport w) : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  have h := integral_fderiv_apply_eq_neg_integral_trace_mul (μ := μ) hw hc
    (F := fun y : E ↦ ‖y‖ ^ s • y) fun x hx ↦
      (contDiffAt_norm_rpow_of_ne s (hne hx)).smul contDiffAt_id
  simp only [map_smul, smul_eq_mul] at h
  rw [h, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport w
  · simp only [fderiv_norm_rpow_smul_self_of_ne s (hne hx), trace_rpow_smul_id_add_smulRight]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hx]

end InnerProductSpace

end TauCeti
