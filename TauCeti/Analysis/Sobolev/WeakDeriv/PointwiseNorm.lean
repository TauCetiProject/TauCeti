/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# The weak derivative of the pointwise norm

Let `u : E → F` take values in a real inner product space `F`, with weak derivative `Du` on an
open set `Ω` of a finite-dimensional space `E`. Then the pointwise norm `x ↦ ‖u x‖` has weak
derivative

`x ↦ (‖u x‖⁻¹ • ⟪u x, ·⟫) ∘ Du x`

on `Ω` (`TauCeti.HasWeakFDerivOn.norm`). Away from the zeros of `u` this is the classical chain
rule for the norm; on the zero set it is `0`, which Lean's convention `0⁻¹ = 0` builds into the
formula. Its operator norm is at most that of `Du x` (`TauCeti.norm_inv_smul_innerSL_comp_le`),
which is the pointwise inequality `|∇|u|| ≤ |∇u|`. For complex `u`, read as functions into the
real inner product space `ℂ`, this is the inequality behind the diamagnetic inequality, and for
real `u` it gives the weak derivative of `|u|`.

## Proof

The norm is not differentiable at `0`, so it is replaced by the smooth functions
`g_ε(z) = (‖z‖² + ε²)^{1/2}`, which are `1`-Lipschitz with derivative
`(‖z‖² + ε²)^{-1/2} ⟪z, ·⟫`. The weak chain rule for Lipschitz `C¹` maps
(`TauCeti.HasWeakFDerivOn.contDiff_comp_of_lipschitzWith`) applies to each `g_ε ∘ u`. On an open
set `V` with compact closure in `Ω`, `g_ε ∘ u → ‖u‖` uniformly as `ε → 0`, since
`0 ≤ g_ε(z) - ‖z‖ ≤ ε`, so in `L¹(V)`. The derivatives `Dg_ε(u x)` converge to
`‖u x‖⁻¹ ⟪u x, ·⟫` at every point, including the zeros of `u`, where both vanish, and they are
bounded by `1`, so their compositions with `Du` converge in `L¹(V)` by dominated convergence.
Weak derivatives pass to the limit, and locality returns the statement to `Ω`.

## Main declarations

* `TauCeti.HasWeakFDerivOn.norm`: the weak derivative of `x ↦ ‖u x‖`.
* `TauCeti.norm_inv_smul_innerSL_comp_le`: the bound `‖(‖z‖⁻¹ • ⟪z, ·⟫) ∘ A‖ ≤ ‖A‖` behind
  `|∇|u|| ≤ |∇u|`.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14, AMS (2001),
  Theorem 6.17 (the derivative of the absolute value) and Theorem 7.21 (the diamagnetic
  inequality).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The pointwise bound `|∇|u|| ≤ |∇u|`.** Composing a continuous linear map `A` with the
derivative `‖z‖⁻¹ ⟪z, ·⟫` of the norm at `z` does not increase its norm. -/
theorem norm_inv_smul_innerSL_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : F) (A : E →L[ℝ] F) : ‖(‖z‖⁻¹ • innerSL ℝ z).comp A‖ ≤ ‖A‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [norm_smul, norm_inv, norm_norm, innerSL_apply_norm]
  exact inv_mul_le_one

/-- The derivative of the regularized norm `(‖z‖² + ε²)^{1/2}`. -/
private theorem hasFDerivAt_sqrt_norm_sq_add_sq {ε : ℝ} (hε : ε ≠ 0) (z : F) :
    HasFDerivAt (fun z : F => √(‖z‖ ^ 2 + ε ^ 2)) ((√(‖z‖ ^ 2 + ε ^ 2))⁻¹ • innerSL ℝ z) z := by
  have hpos : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  convert ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (ε ^ 2)).sqrt hpos.ne' using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- The regularized norm `(‖z‖² + ε²)^{1/2}` is smooth. -/
private theorem contDiff_sqrt_norm_sq_add_sq {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ 1 fun z : F => √(‖z‖ ^ 2 + ε ^ 2) :=
  ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun z => by positivity

/-- The derivative of the regularized norm has norm at most `1`. -/
private theorem norm_inv_sqrt_smul_innerSL_le (ε : ℝ) (z : F) :
    ‖(√(‖z‖ ^ 2 + ε ^ 2))⁻¹ • innerSL ℝ z‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), innerSL_apply_norm]
  refine inv_mul_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  calc ‖z‖ = √(‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ ≤ √(‖z‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)

/-- The regularized norm is `1`-Lipschitz. -/
private theorem lipschitzWith_sqrt_norm_sq_add_sq {ε : ℝ} (hε : ε ≠ 0) :
    LipschitzWith 1 fun z : F => √(‖z‖ ^ 2 + ε ^ 2) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    (fun z => (hasFDerivAt_sqrt_norm_sq_add_sq hε z).differentiableAt) fun z => ?_
  rw [(hasFDerivAt_sqrt_norm_sq_add_sq hε z).fderiv, ← NNReal.coe_le_coe, coe_nnNorm,
    NNReal.coe_one]
  exact norm_inv_sqrt_smul_innerSL_le ε z

omit [InnerProductSpace ℝ F] in
/-- The regularized norm is within `ε` of the norm. -/
private theorem abs_sqrt_norm_sq_add_sq_sub_le {ε : ℝ} (hε : 0 ≤ ε) (z : F) :
    |√(‖z‖ ^ 2 + ε ^ 2) - ‖z‖| ≤ ε := by
  have h₁ : ‖z‖ ≤ √(‖z‖ ^ 2 + ε ^ 2) :=
    (Real.sqrt_sq (norm_nonneg z)).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith))
  have h₂ : √(‖z‖ ^ 2 + ε ^ 2) ≤ ‖z‖ + ε := by
    rw [← Real.sqrt_sq (add_nonneg (norm_nonneg z) hε)]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg z])
  rw [abs_of_nonneg (sub_nonneg.2 h₁)]
  linarith

/-- The derivatives of the regularized norms converge to the derivative of the norm at every
point, including `0`, where all of them vanish. -/
private theorem tendsto_inv_sqrt_smul_innerSL {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (z : F) :
    Tendsto (fun n => (√(‖z‖ ^ 2 + ε n ^ 2))⁻¹ • innerSL ℝ z) atTop
      (𝓝 (‖z‖⁻¹ • innerSL ℝ z)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  refine Tendsto.smul_const ?_ _
  have h : Tendsto (fun n => √(‖z‖ ^ 2 + ε n ^ 2)) atTop (𝓝 ‖z‖) := by
    have := ((tendsto_const_nhds (x := ‖z‖ ^ 2)).add (hε.pow 2)).sqrt
    rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg z)] at this
  exact h.inv₀ (norm_ne_zero_iff.2 hz)

/-- The derivative of the regularized norm depends continuously on the point. -/
private theorem continuous_inv_sqrt_smul_innerSL {ε : ℝ} (hε : ε ≠ 0) :
    Continuous fun z : F => (√(‖z‖ ^ 2 + ε ^ 2))⁻¹ • innerSL ℝ z := by
  have h (z : F) : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  exact (((continuous_norm.pow 2).add continuous_const).sqrt.inv₀ fun z =>
    (Real.sqrt_pos.2 (h z)).ne').smul (innerSL ℝ).continuous

omit [InnerProductSpace ℝ F] in
/-- On a set of finite measure, the regularized norms of `u` converge to `‖u‖` in `L¹`. -/
private theorem tendsto_setLIntegral_enorm_sqrt_sub_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : μ s ≠ ∞) (u : α → F) {ε : ℕ → ℝ} (hεpos : ∀ n, 0 ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x in s, ‖√(‖u x‖ ^ 2 + ε n ^ 2) - ‖u x‖‖ₑ ∂μ) atTop (𝓝 0) := by
  have hbound (n : ℕ) : ∫⁻ x in s, ‖√(‖u x‖ ^ 2 + ε n ^ 2) - ‖u x‖‖ₑ ∂μ ≤
      ENNReal.ofReal (ε n) * μ s := by
    rw [← setLIntegral_const]
    refine lintegral_mono fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_sqrt_norm_sq_add_sq_sub_le (hεpos n) (u x))
  have hlim : Tendsto (fun n => ENNReal.ofReal (ε n) * μ s) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hε) (Or.inr hs)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    hbound

/-- The candidate weak derivative `(‖u‖⁻¹ • ⟪u, ·⟫) ∘ Du` of `‖u‖` is integrable wherever `Du`
is. It is measurable as the pointwise limit of the derivatives of the regularized norms. -/
private theorem integrableOn_norm_inv_smul_innerSL_comp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {s : Set α} {u : α → F}
    {Du : α → E →L[ℝ] F} (hu : AEStronglyMeasurable u (μ.restrict s)) (hDu : IntegrableOn Du s μ) :
    IntegrableOn (fun x => (‖u x‖⁻¹ • innerSL ℝ (u x)).comp (Du x)) s μ := by
  have hεpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  refine Integrable.mono' hDu.norm (aestronglyMeasurable_of_tendsto_ae atTop (fun n =>
      (ContinuousLinearMap.compL ℝ E F ℝ).continuous₂.comp_aestronglyMeasurable₂
        ((continuous_inv_sqrt_smul_innerSL (hεpos n).ne').comp_aestronglyMeasurable hu)
        hDu.aestronglyMeasurable) (.of_forall fun x => ?_))
    (.of_forall fun x => norm_inv_smul_innerSL_comp_le _ _)
  exact ((ContinuousLinearMap.compL ℝ E F ℝ).flip (Du x)).continuous.tendsto _ |>.comp
    (tendsto_inv_sqrt_smul_innerSL tendsto_one_div_add_atTop_nhds_zero_nat (u x))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {u : E → F} {Du : E → E →L[ℝ] F}

/-- **The weak derivative of the pointwise norm.** If `u` has weak derivative `Du` on `Ω`, then
`x ↦ ‖u x‖` has weak derivative `x ↦ (‖u x‖⁻¹ • ⟪u x, ·⟫) ∘ Du x` on `Ω`; on the zero set of `u`
this vanishes. Its norm is at most `‖Du x‖` (`TauCeti.norm_inv_smul_innerSL_comp_le`). -/
protected theorem HasWeakFDerivOn.norm (hu : HasWeakFDerivOn μ Ω u Du) :
    HasWeakFDerivOn μ Ω (fun x => ‖u x‖) fun x => (‖u x‖⁻¹ • innerSL ℝ (u x)).comp (Du x) := by
  have : CompleteSpace F := hu.completeSpace
  -- It suffices to work on an open set `V` with compact closure in `Ω`.
  refine hasWeakFDerivOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ => ?_
  have hVμ : μ V ≠ ∞ := ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  have huV : IntegrableOn u V μ :=
    (hu.locallyIntegrableOn.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure
  have hDuV : IntegrableOn Du V μ :=
    (hu.locallyIntegrableOn_deriv.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure
  -- The regularization parameters `εₙ = 1 / (n + 1)`.
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n := Nat.one_div_pos_of_nat
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- The chain rule for each regularization `√(‖u‖² + εₙ²)`.
  have happrox (n : ℕ) : HasWeakFDerivOn μ V (fun x => √(‖u x‖ ^ 2 + ε n ^ 2))
      fun x => ((√(‖u x‖ ^ 2 + ε n ^ 2))⁻¹ • innerSL ℝ (u x)).comp (Du x) := by
    have h := (hu.mono (subset_closure.trans hVΩ)).contDiff_comp_of_lipschitzWith
      (contDiff_sqrt_norm_sq_add_sq (hεpos n).ne')
      (lipschitzWith_sqrt_norm_sq_add_sq (hεpos n).ne')
    simpa only [(hasFDerivAt_sqrt_norm_sq_add_sq (hεpos n).ne' _).fderiv] using h
  refine hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
    (show IntegrableOn (fun x => ‖u x‖) V μ from huV.norm).locallyIntegrableOn
    (fun v => IntegrableOn.locallyIntegrableOn ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp
      (integrableOn_norm_inv_smul_innerSL_comp huV.aestronglyMeasurable hDuV)))
    happrox (tendsto_setLIntegral_enorm_sqrt_sub_norm hVμ u (fun n => (hεpos n).le) hε) ?_
  -- The derivatives converge in `L¹(V)` by dominated convergence.
  refine tendsto_lintegral_enorm_clm_comp_sub (M := 1) (g := fun _ => Du)
    (fun n => (continuous_inv_sqrt_smul_innerSL (hεpos n).ne').comp_aestronglyMeasurable
      huV.aestronglyMeasurable)
    hDuV.aestronglyMeasurable (fun n => .of_forall fun x => ?_)
    (.of_forall fun x => tendsto_inv_sqrt_smul_innerSL hε (u x)) hDuV.hasFiniteIntegral.ne ?_
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact norm_inv_sqrt_smul_innerSL_le _ _
  · simp_rw [sub_self, eNorm_eq_nnNorm, nnNorm_zero, ENNReal.coe_zero, lintegral_zero]
    exact tendsto_const_nhds

end TauCeti
