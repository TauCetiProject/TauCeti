/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Divergence identities for smooth symmetric slabs

Let `E` be a real inner product space, `e` a unit vector, `ψ₀ ∈ 𝓓(Ω, E)` a test vector field,
and `ℓ : (ℝ ∙ e)ᗮ → ℝ` a smooth signed thickness profile (`ContDiff ℝ n ℓ` or `ContDiff ℝ 1 ℓ`).
For the iterated oriented interval integrals `∫ y, ∫ t in (-(ℓ y / 2))..(ℓ y / 2), ...`,
integrating `div ψ₀` decomposes into a longitudinal boundary difference and a transverse divergence
pairing against the horizontal boundary average
`TauCeti.slabHorizAvg e he ψ₀ hℓ ∈ 𝓓^{n}(⊤, (ℝ ∙ e)ᗮ)`.

These general identities hold for any smooth `ℓ : (ℝ ∙ e)ᗮ → ℝ` without a sign assumption on `ℓ`.
When `0 ≤ ℓ y` almost everywhere, the oriented interval integrals coincide with the set integrals
over the smooth symmetric slab `{ (y : E) + t • e | |t| < ℓ y / 2 }`.

## Main definitions

* `TauCeti.slabHorizAvg`: the horizontal boundary-average test vector field
  `y ↦ (1 / 2) • (P_eᗮ (ψ₀ (y + (ℓ y / 2) • e)) + P_eᗮ (ψ₀ (y - (ℓ y / 2) • e)))` in
  `𝓓^{n}(⊤, (ℝ ∙ e)ᗮ)`.
* `TauCeti.slabVerticalHalfDiff`: the vertical boundary half-difference
  `(y, t) ↦ (1 / 2) * (⟪e, ψ₀ (y + (t / 2) • e)⟫ - ⟪e, ψ₀ (y - (t / 2) • e)⟫)`.

## Main results

* `TauCeti.slabHorizAvg_apply`, `TauCeti.slabVerticalHalfDiff_apply`: pointwise evaluations of
  `TauCeti.slabHorizAvg` and `TauCeti.slabVerticalHalfDiff`.
* `TauCeti.tsupport_slabHorizAvg_subset`: the support of `TauCeti.slabHorizAvg` is contained in the
  transverse projection of `tsupport ψ₀`.
* `TauCeti.continuous_slabVerticalHalfDiff`: joint continuity on `(ℝ ∙ e)ᗮ × ℝ` of
  `TauCeti.slabVerticalHalfDiff`.
* `TauCeti.integrable_and_integral_intervalIntegral_horizontal_divergence_eq`: for `ContDiff ℝ 1 ℓ`,
  the iterated oriented interval integral of the horizontal divergence of `ψ₀` from `-(ℓ y / 2)`
  to `ℓ y / 2` equals `-∫ y, fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y)`.
* `TauCeti.continuous_and_integrable_slabVerticalHalfDiff`: continuity and integrability of the
  longitudinal boundary half-difference `y ↦ slabVerticalHalfDiff e ψ₀ y (ℓ y)`.
* `TauCeti.integrable_and_integral_intervalIntegral_divergenceCLM_eq`: for `ContDiff ℝ 1 ℓ`, the
  iterated oriented interval integral of `divergenceCLM ψ₀` from `-(ℓ y / 2)` to `ℓ y / 2` splits
  into twice the integral of `y ↦ slabVerticalHalfDiff e ψ₀ y (ℓ y)` minus
  `∫ y, fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y)`.
* `TauCeti.norm_sq_slabHorizAvg_add_slabVerticalHalfDiff_sq_le_one`: when `‖ψ₀‖ ≤ 1`, the
  horizontal average and vertical half-difference satisfy
  `‖slabHorizAvg e he ψ₀ hℓ y‖ ^ 2 + slabVerticalHalfDiff e ψ₀ y (ℓ y) ^ 2 ≤ 1`.
* `TauCeti.abs_slabVerticalHalfDiff_le`: pointwise cutoff bound `min 1 (Mψ * |t|)` for the
  vertical boundary half-difference `slabVerticalHalfDiff e ψ₀ y t` when `‖ψ₀‖ ≤ 1` and
  `‖D⟪e, ψ₀ ·⟫‖ ≤ Mψ`.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Set TestFunction TopologicalSpace
open scoped ContDiff Distributions RealInnerProductSpace

namespace TauCeti

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

private theorem isCompact_and_eq_zero_of_notMem_slabBoundary
    (e : E) (he : ‖e‖ = 1) (ψ₀ : 𝓓(Ω, E)) (ℓ : (ℝ ∙ e)ᗮ → ℝ) :
    IsCompact (Prod.fst '' ((orthogonalLineEquiv e he).symm '' tsupport ψ₀)) ∧
      ∀ {y : (ℝ ∙ e)ᗮ}, y ∉ Prod.fst '' ((orthogonalLineEquiv e he).symm '' tsupport ψ₀) →
        ψ₀ ((y : E) + (ℓ y / 2) • e) = 0 ∧ ψ₀ ((y : E) + (-(ℓ y / 2)) • e) = 0 := by
  obtain ⟨hK, h0⟩ :=
    ψ₀.hasCompactSupport.isCompact_fst_image_tsupport_orthogonalLineEquiv_symm_and_eq_zero_of_notMem
      e he
  exact ⟨hK, fun hy => ⟨h0 hy _, h0 hy _⟩⟩

private def slabHorizAvgFun (e : E) (ψ₀ : 𝓓(Ω, E)) (ℓ : (ℝ ∙ e)ᗮ → ℝ)
    (y : (ℝ ∙ e)ᗮ) : (ℝ ∙ e)ᗮ :=
  (2 : ℝ)⁻¹ •
    ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + (ℓ y / 2) • e)) +
      (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + (-(ℓ y / 2)) • e)))

private theorem support_slabHorizAvgFun_subset (e : E) (he : ‖e‖ = 1) (ψ₀ : 𝓓(Ω, E))
    (ℓ : (ℝ ∙ e)ᗮ → ℝ) :
    IsCompact (Prod.fst '' ((orthogonalLineEquiv e he).symm '' tsupport ψ₀)) ∧
      Function.support (slabHorizAvgFun e ψ₀ ℓ) ⊆
        Prod.fst '' ((orthogonalLineEquiv e he).symm '' tsupport ψ₀) := by
  obtain ⟨hK, h0⟩ := isCompact_and_eq_zero_of_notMem_slabBoundary e he ψ₀ ℓ
  refine ⟨hK, fun y hy => by_contra fun hyK => ?_⟩
  obtain ⟨h1, h2⟩ := h0 hyK
  exact hy (by simp only [slabHorizAvgFun, h1, h2, map_zero, add_zero, smul_zero])

/-- The horizontal boundary-average test vector field in `𝓓^{n}(⊤, (ℝ ∙ e)ᗮ)` associated to `ψ₀`
and a `C^n` signed thickness profile `ℓ`. -/
def slabHorizAvg (e : E) (he : ‖e‖ = 1) (ψ₀ : 𝓓(Ω, E)) {n : ℕ∞}
    {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ n ℓ) :
    𝓓^{n}((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ) where
  toFun := slabHorizAvgFun e ψ₀ ℓ
  contDiff' := by
    have hψ₀ : ContDiff ℝ n ψ₀ := ψ₀.contDiff.of_le (by exact_mod_cast le_top)
    have h1 : ContDiff ℝ n (fun y : (ℝ ∙ e)ᗮ =>
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + (ℓ y / 2) • e))) :=
      (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.contDiff.comp (hψ₀.comp
        ((ℝ ∙ e)ᗮ.subtypeL.contDiff.add ((hℓ.div_const 2).smul (contDiff_const (c := e)))))
    have h2 : ContDiff ℝ n (fun y : (ℝ ∙ e)ᗮ =>
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + (-(ℓ y / 2)) • e))) :=
      (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.contDiff.comp (hψ₀.comp
        ((ℝ ∙ e)ᗮ.subtypeL.contDiff.add ((hℓ.div_const 2).neg.smul (contDiff_const (c := e)))))
    exact (h1.add h2).const_smul (2 : ℝ)⁻¹
  hasCompactSupport' :=
    let ⟨hK, hsub⟩ := support_slabHorizAvgFun_subset e he ψ₀ ℓ
    .of_support_subset_isCompact hK hsub
  tsupport_subset' := subset_univ _

/-- Pointwise evaluation of `TauCeti.slabHorizAvg`. -/
@[simp]
theorem slabHorizAvg_apply (e : E) (he : ‖e‖ = 1) (ψ₀ : 𝓓(Ω, E)) {n : ℕ∞}
    {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ n ℓ) (y : (ℝ ∙ e)ᗮ) :
    slabHorizAvg e he ψ₀ hℓ y = (2 : ℝ)⁻¹ •
      ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + (ℓ y / 2) • e)) +
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + (-(ℓ y / 2)) • e))) := (rfl)

/-- The vertical boundary half-difference `(1 / 2) * (⟪e, ψ₀ (y + (t / 2) • e)⟫ -
⟪e, ψ₀ (y - (t / 2) • e)⟫)` at transverse basepoint `y` and thickness `t`. -/
def slabVerticalHalfDiff (e : E) (ψ₀ : 𝓓(Ω, E)) (y : (ℝ ∙ e)ᗮ) (t : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (⟪e, ψ₀ ((y : E) + (t / 2) • e)⟫ - ⟪e, ψ₀ ((y : E) + (-(t / 2)) • e)⟫)

/-- Pointwise evaluation of `TauCeti.slabVerticalHalfDiff`. -/
@[simp]
theorem slabVerticalHalfDiff_apply (e : E) (ψ₀ : 𝓓(Ω, E)) (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    slabVerticalHalfDiff e ψ₀ y t =
      (2 : ℝ)⁻¹ * (⟪e, ψ₀ ((y : E) + (t / 2) • e)⟫ -
        ⟪e, ψ₀ ((y : E) + (-(t / 2)) • e)⟫) := (rfl)

/-- Joint continuity on `(ℝ ∙ e)ᗮ × ℝ` of the vertical boundary half-difference
`TauCeti.slabVerticalHalfDiff`. -/
theorem continuous_slabVerticalHalfDiff (e : E) (ψ₀ : 𝓓(Ω, E)) :
    Continuous (Function.uncurry (slabVerticalHalfDiff e ψ₀)) := by
  have hpos : Continuous fun p : (ℝ ∙ e)ᗮ × ℝ => ⟪e, ψ₀ ((p.1 : E) + (p.2 / 2) • e)⟫ :=
    (innerSL ℝ e).continuous.comp (ψ₀.continuous.comp
      (((ℝ ∙ e)ᗮ.subtypeL.continuous.comp continuous_fst).add
        ((continuous_snd.div_const 2).smul continuous_const)))
  have hneg : Continuous fun p : (ℝ ∙ e)ᗮ × ℝ => ⟪e, ψ₀ ((p.1 : E) + (-(p.2 / 2)) • e)⟫ :=
    (innerSL ℝ e).continuous.comp (ψ₀.continuous.comp
      (((ℝ ∙ e)ᗮ.subtypeL.continuous.comp continuous_fst).add
        ((continuous_snd.div_const 2).neg.smul continuous_const)))
  exact continuous_const.mul (hpos.sub hneg)

/-- The topological support of `TauCeti.slabHorizAvg` is contained in the transverse projection of
`tsupport ψ₀` under `TauCeti.orthogonalLineEquiv e he`. -/
theorem tsupport_slabHorizAvg_subset (e : E) (he : ‖e‖ = 1) (ψ₀ : 𝓓(Ω, E)) {n : ℕ∞}
    {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ n ℓ) :
    tsupport (slabHorizAvg e he ψ₀ hℓ) ⊆
      Prod.fst '' ((orthogonalLineEquiv e he).symm '' tsupport ψ₀) :=
  let ⟨hK, hsub⟩ := support_slabHorizAvgFun_subset e he ψ₀ ℓ
  closure_minimal hsub hK.isClosed

/-- Pointwise Pythagorean bound for the horizontal average `TauCeti.slabHorizAvg` and vertical
half-difference `TauCeti.slabVerticalHalfDiff` of `ψ₀` with `‖ψ₀‖ ≤ 1` on the boundary of a smooth
symmetric slab. -/
theorem norm_sq_slabHorizAvg_add_slabVerticalHalfDiff_sq_le_one (e : E) (he : ‖e‖ = 1)
    (ψ₀ : 𝓓(Ω, E)) (hψ1 : ∀ x, ‖ψ₀ x‖ ≤ 1) {n : ℕ∞} {ℓ : (ℝ ∙ e)ᗮ → ℝ}
    (hℓ : ContDiff ℝ n ℓ) (y : (ℝ ∙ e)ᗮ) :
    ‖slabHorizAvg e he ψ₀ hℓ y‖ ^ 2 + slabVerticalHalfDiff e ψ₀ y (ℓ y) ^ 2 ≤ 1 := by
  rw [slabHorizAvg_apply, slabVerticalHalfDiff_apply]
  set x1 := (y : E) + (ℓ y / 2) • e
  set x2 := (y : E) + (-(ℓ y / 2)) • e
  set u1 := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ x1)
  set u2 := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ x2)
  set v1 := ⟪e, ψ₀ x1⟫
  set v2 := ⟪e, ψ₀ x2⟫
  have hn1 : ‖(u1 : E) + v1 • e‖ ≤ 1 := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, add_comm,
      inner_smul_add_starProjection_eq ℝ he]
    exact hψ1 x1
  have hn2 : ‖(u2 : E) + (-v2) • e‖ ≤ 1 := by
    have hsq : ‖(u2 : E) + (-v2) • e‖ ^ 2 ≤ 1 := by
      rw [norm_add_smul_sq e he, neg_sq, ← norm_add_smul_sq e he,
        Submodule.coe_orthogonalProjectionOnto_apply, add_comm,
        inner_smul_add_starProjection_eq ℝ he]
      exact pow_le_one₀ (norm_nonneg _) (hψ1 x2)
    nlinarith [norm_nonneg ((u2 : E) + (-v2) • e)]
  set z : E := (((2 : ℝ)⁻¹ • (u1 + u2) : (ℝ ∙ e)ᗮ) : E) + ((2 : ℝ)⁻¹ * (v1 - v2)) • e
  have hz_eq : z = (2 : ℝ)⁻¹ • (((u1 : E) + v1 • e) + ((u2 : E) + (-v2) • e)) := by
    simp only [z, Submodule.coe_smul_of_tower, Submodule.coe_add]; module
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hz_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [norm_add_le ((u1 : E) + v1 • e) ((u2 : E) + (-v2) • e)]
  rw [← norm_add_smul_sq e he]
  exact pow_le_one₀ (norm_nonneg z) hz1

/-- Pointwise bound `|slabVerticalHalfDiff e ψ₀ y t| ≤ min 1 (Mψ * |t|)` for the vertical boundary
half-difference of a test vector field `ψ₀` with `‖ψ₀‖ ≤ 1` and `‖D⟪e, ψ₀ ·⟫‖ ≤ Mψ`. -/
theorem abs_slabVerticalHalfDiff_le (e : E) (he : ‖e‖ = 1) (ψ₀ : 𝓓(Ω, E))
    (hψ1 : ∀ x, ‖ψ₀ x‖ ≤ 1) {Mψ : ℝ}
    (hMψ : ∀ x, ‖fderiv ℝ (fun z : E => ⟪e, ψ₀ z⟫) x‖ ≤ Mψ)
    (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    |slabVerticalHalfDiff e ψ₀ y t| ≤ min 1 (Mψ * |t|) := by
  rw [slabVerticalHalfDiff_apply]
  have hM0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
  set f : E → ℝ := fun z => ⟪e, ψ₀ z⟫
  have hf : Differentiable ℝ f := ((innerSL ℝ e).contDiff.comp ψ₀.contDiff).differentiable (by simp)
  have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf x)
    (fun x _ => hMψ x) convex_univ (mem_univ ((y : E) + (-(t / 2)) • e))
    (mem_univ ((y : E) + (t / 2) • e))
  have hdiff : ((y : E) + (t / 2) • e) - ((y : E) + (-(t / 2)) • e) = t • e := by
    simp only [neg_smul]; module
  rw [hdiff, norm_smul, Real.norm_eq_abs, he, mul_one, Real.norm_eq_abs] at hlip
  have h1 : |(2 : ℝ)⁻¹ * (f ((y : E) + (t / 2) • e) - f ((y : E) + (-(t / 2)) • e))| ≤ 1 := by
    have ha (x : E) : |f x| ≤ 1 :=
      (abs_real_inner_le_norm e (ψ₀ x)).trans (by rw [he, one_mul]; exact hψ1 x)
    rw [abs_mul, abs_of_pos (by positivity)]
    linarith [abs_sub (f ((y : E) + (t / 2) • e)) (f ((y : E) + (-(t / 2)) • e)),
      ha ((y : E) + (t / 2) • e), ha ((y : E) + (-(t / 2)) • e)]
  have h2 : |(2 : ℝ)⁻¹ * (f ((y : E) + (t / 2) • e) - f ((y : E) + (-(t / 2)) • e))| ≤
      Mψ * |t| := by
    rw [abs_mul, abs_of_pos (by positivity)]
    linarith [mul_nonneg hM0 (abs_nonneg t)]
  exact le_min h1 h2

private def slabTransverseField (e : E) (ψ₀ : 𝓓(Ω, E)) (y : (ℝ ∙ e)ᗮ) (t : ℝ) : (ℝ ∙ e)ᗮ :=
  (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + t • e))

private theorem contDiff_slabTransverseField (e : E) (ψ₀ : 𝓓(Ω, E)) :
    ContDiff ℝ ∞ (Function.uncurry (slabTransverseField e ψ₀)) :=
  (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.contDiff.comp (ψ₀.contDiff.comp
    (((ℝ ∙ e)ᗮ.subtypeL.contDiff.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)))

end

section Integral

private theorem integrable_and_integral_trace_fderiv_eq_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure]
    {W : F → F} (hW : ContDiff ℝ 1 W) (hWc : HasCompactSupport W) :
    Integrable (fun y : F => LinearMap.trace ℝ F (fderiv ℝ W y : F →ₗ[ℝ] F)) μ ∧
      ∫ y : F, LinearMap.trace ℝ F (fderiv ℝ W y : F →ₗ[ℝ] F) ∂μ = 0 := by
  have hW_int : Integrable (fderiv ℝ W) μ :=
    (hW.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hWc.fderiv (𝕜 := ℝ))
  refine ⟨by simpa only [← traceCLM_apply] using (traceCLM ℝ F).integrable_comp hW_int, ?_⟩
  simp_rw [← traceCLM_apply]
  rw [(traceCLM ℝ F).integral_comp_comm hW_int,
    integral_fderiv_eq_zero_of_hasCompactSupport hW hWc, map_zero]

private theorem trace_intervalIntegral_eq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : ℝ → F →L[ℝ] F} {a b : ℝ} (hf : Continuous f) :
    LinearMap.trace ℝ F ((∫ u in a..b, f u : F →L[ℝ] F) : F →ₗ[ℝ] F) =
      ∫ u in a..b, LinearMap.trace ℝ F (f u : F →ₗ[ℝ] F) := by
  rw [← traceCLM_apply]
  simp_rw [← traceCLM_apply]
  exact ((traceCLM ℝ F).intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- For any `C¹` signed thickness profile `ℓ : (ℝ ∙ e)ᗮ → ℝ`, the iterated oriented interval
integral `∫ y, ∫ t in (-(ℓ y / 2))..(ℓ y / 2), ...` of the horizontal divergence of `ψ₀` equals
`-∫ y, Dℓ(y) (slabHorizAvg e he ψ₀ hℓ y)` and is `y`-integrable. When `0 ≤ ℓ y` almost
everywhere, this oriented interval integral coincides with the set integral over the smooth
symmetric slab `{ (y : E) + t • e | |t| < ℓ y / 2 }`. -/
theorem integrable_and_integral_intervalIntegral_horizontal_divergence_eq (e : E) (he : ‖e‖ = 1)
    (ψ₀ : 𝓓(Ω, E)) {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ 1 ℓ) :
    Integrable (fun y : (ℝ ∙ e)ᗮ => ∫ t in (-(ℓ y / 2))..(ℓ y / 2),
        LinearMap.trace ℝ (ℝ ∙ e)ᗮ
          (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
            (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((z : E) + t • e))) y :
            (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) volume ∧
      (∫ y : (ℝ ∙ e)ᗮ, ∫ t in (-(ℓ y / 2))..(ℓ y / 2),
          LinearMap.trace ℝ (ℝ ∙ e)ᗮ
            (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
              (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((z : E) + t • e))) y :
              (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) =
        -∫ y : (ℝ ∙ e)ᗮ, fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y) := by
  let A := slabTransverseField e ψ₀
  have hA : ContDiff ℝ ∞ (Function.uncurry A) := contDiff_slabTransverseField e ψ₀
  let a : (ℝ ∙ e)ᗮ → ℝ := fun y => ℓ y / 2
  have ha : ContDiff ℝ 1 a := hℓ.div_const 2
  -- Write the symmetric integral as the difference of two parametric primitives from `0`.
  let P : (ℝ ∙ e)ᗮ × ℝ → (ℝ ∙ e)ᗮ := fun p => ∫ t in (0 : ℝ)..p.2, A p.1 t
  have hP : ContDiff ℝ 1 P :=
    intervalIntegral.contDiff_parametric_primitive_of_contDiff (hA.of_le (by simp)) 0
  let W : (ℝ ∙ e)ᗮ → (ℝ ∙ e)ᗮ := fun y => P (y, a y) - P (y, -a y)
  have hW : ContDiff ℝ 1 W :=
    (hP.comp (contDiff_id.prodMk ha)).sub (hP.comp (contDiff_id.prodMk ha.neg))
  obtain ⟨hK, hψ0⟩ :=
    ψ₀.hasCompactSupport.isCompact_fst_image_tsupport_orthogonalLineEquiv_symm_and_eq_zero_of_notMem
      e he
  have hWc : HasCompactSupport W := .of_support_subset_isCompact hK fun y hy => by
    by_contra hyK
    exact hy (by simp [W, P, A, slabTransverseField, hψ0 hyK])
  -- The ambient trace of `DW` integrates to zero by compact support.
  obtain ⟨hW_tr_int, hW0⟩ := integrable_and_integral_trace_fderiv_eq_zero (μ := volume) hW hWc
  -- Differentiate both primitives via the Leibniz rule with variable endpoints.
  have hA_diff (x : (ℝ ∙ e)ᗮ) (t : ℝ) : DifferentiableAt ℝ (fun z => A z t) x :=
    (hA.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable (by simp) x
  have hA_swap : ContDiff ℝ 1 (fun p : ℝ × (ℝ ∙ e)ᗮ => A p.2 p.1) :=
    (hA.comp (contDiff_snd.prodMk contDiff_fst)).of_le (by exact_mod_cast le_top)
  have hf'c : Continuous (Function.uncurry fun x t => fderiv ℝ (fun z => A z t) x) :=
    (continuous_fderiv_slice_right (f := fun t z => A z t) hA_swap).comp continuous_swap
  have hpt (y : (ℝ ∙ e)ᗮ) :
      LinearMap.trace ℝ (ℝ ∙ e)ᗮ (fderiv ℝ W y : (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ) =
        (∫ t in (-(ℓ y / 2))..(ℓ y / 2),
          LinearMap.trace ℝ (ℝ ∙ e)ᗮ
            (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ => A z t) y : (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) +
        fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y) := by
    have ha_fd : HasFDerivAt a ((2 : ℝ)⁻¹ • fderiv ℝ ℓ y) y := by
      simpa only [a, div_eq_inv_mul] using (hℓ.differentiable one_ne_zero y).hasFDerivAt.const_mul _
    have hW1 := intervalIntegral.hasFDerivAt_parametric_primitive_comp (x₀ := y) 0 hA.continuous
      (fun x t => (hA_diff x t).hasFDerivAt) hf'c ha_fd
    have hW2 := intervalIntegral.hasFDerivAt_parametric_primitive_comp (x₀ := y) 0 hA.continuous
      (fun x t => (hA_diff x t).hasFDerivAt) hf'c ha_fd.neg
    have hGy : Continuous fun t : ℝ => fderiv ℝ (fun z => A z t) y :=
      hf'c.comp (continuous_const.prodMk continuous_id)
    have hint_sub : (∫ t in (0 : ℝ)..(a y), fderiv ℝ (fun z => A z t) y) -
        ∫ t in (0 : ℝ)..(-a y), fderiv ℝ (fun z => A z t) y =
        ∫ t in (-a y)..(a y), fderiv ℝ (fun z => A z t) y :=
      intervalIntegral.integral_interval_sub_left (hGy.intervalIntegrable _ _)
        (hGy.intervalIntegrable _ _)
    have hbdry : ((2 : ℝ)⁻¹ • fderiv ℝ ℓ y).smulRight (A y (a y)) -
        (-((2 : ℝ)⁻¹ • fderiv ℝ ℓ y)).smulRight (A y (-a y)) =
        (fderiv ℝ ℓ y).smulRight (slabHorizAvg e he ψ₀ hℓ y) := by
      ext v
      have havg : slabHorizAvg e he ψ₀ hℓ y = (2 : ℝ)⁻¹ • (A y (a y) + A y (-a y)) := rfl
      simp only [sub_apply, smulRight_apply, neg_apply, smul_apply, havg, smul_eq_mul, smul_add,
        neg_smul, sub_neg_eq_add, mul_smul]
      simp_rw [smul_comm (2 : ℝ)⁻¹ (fderiv ℝ ℓ y v)]
    have hW_fd : fderiv ℝ W y = (∫ t in (-a y)..(a y), fderiv ℝ (fun z => A z t) y) +
        (fderiv ℝ ℓ y).smulRight (slabHorizAvg e he ψ₀ hℓ y) := by
      have hW_sub : fderiv ℝ W y =
          ((∫ t in (0 : ℝ)..(a y), fderiv ℝ (fun z => A z t) y) +
            ((2 : ℝ)⁻¹ • fderiv ℝ ℓ y).smulRight (A y (a y))) -
          ((∫ t in (0 : ℝ)..(-a y), fderiv ℝ (fun z => A z t) y) +
            (-((2 : ℝ)⁻¹ • fderiv ℝ ℓ y)).smulRight (A y (-a y))) := (hW1.sub hW2).fderiv
      rw [hW_sub, add_sub_add_comm, hint_sub, hbdry]
    rw [hW_fd, ContinuousLinearMap.toLinearMap_add, map_add,
      trace_intervalIntegral_eq hGy, ContinuousLinearMap.coe_smulRight,
      LinearMap.trace_smulRight]
    simp only [ContinuousLinearMap.coe_coe, a]
  -- Subtract the boundary pairing to express the horizontal divergence via `W` and `slabHorizAvg`.
  have hpair_cont : Continuous (fun y : (ℝ ∙ e)ᗮ => fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y)) :=
    (hℓ.continuous_fderiv one_ne_zero).clm_apply (slabHorizAvg e he ψ₀ hℓ).continuous
  have hpair_cs :
      HasCompactSupport (fun y : (ℝ ∙ e)ᗮ => fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y)) :=
    .of_support_subset_isCompact hK fun y hy => by
      by_contra hyK
      have hsub := tsupport_slabHorizAvg_subset e he ψ₀ hℓ
      have hy0 : slabHorizAvg e he ψ₀ hℓ y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem => hyK (hsub hmem)
      exact hy (by simp [hy0])
  have hpair_int : Integrable (fun y : (ℝ ∙ e)ᗮ => fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y))
      volume := hpair_cont.integrable_of_hasCompactSupport hpair_cs
  have heq_sub (y : (ℝ ∙ e)ᗮ) :
      (∫ t in (-(ℓ y / 2))..(ℓ y / 2),
        LinearMap.trace ℝ (ℝ ∙ e)ᗮ
          (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
            (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((z : E) + t • e))) y :
            (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) =
        LinearMap.trace ℝ (ℝ ∙ e)ᗮ (fderiv ℝ W y : (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ) -
          fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y) :=
    eq_sub_of_add_eq (hpt y).symm
  refine ⟨(hW_tr_int.sub hpair_int).congr (.of_forall fun y => (heq_sub y).symm), ?_⟩
  rw [integral_congr_ae (.of_forall heq_sub), integral_sub hW_tr_int hpair_int, hW0, zero_sub]

/-- Continuity and integrability of the longitudinal boundary half-difference `slabVerticalHalfDiff`
at `ℓ y` for a continuous signed thickness profile `ℓ`. -/
theorem continuous_and_integrable_slabVerticalHalfDiff (e : E) (he : ‖e‖ = 1)
    (ψ₀ : 𝓓(Ω, E)) {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : Continuous ℓ) :
    Continuous (fun y : (ℝ ∙ e)ᗮ => slabVerticalHalfDiff e ψ₀ y (ℓ y)) ∧
      Integrable (fun y : (ℝ ∙ e)ᗮ => slabVerticalHalfDiff e ψ₀ y (ℓ y)) volume := by
  have hdc : Continuous fun y : (ℝ ∙ e)ᗮ => slabVerticalHalfDiff e ψ₀ y (ℓ y) :=
    (continuous_slabVerticalHalfDiff e ψ₀).comp (continuous_id.prodMk hℓ)
  obtain ⟨hK, h0⟩ := isCompact_and_eq_zero_of_notMem_slabBoundary e he ψ₀ ℓ
  refine ⟨hdc, hdc.integrable_of_hasCompactSupport (.of_support_subset_isCompact hK fun y hy => ?_)⟩
  by_contra hyK
  obtain ⟨h1, h2⟩ := h0 hyK
  exact hy (by simp only [slabVerticalHalfDiff_apply, h1, h2, inner_zero_right, sub_self, mul_zero])

/-- For any `C¹` signed thickness profile `ℓ : (ℝ ∙ e)ᗮ → ℝ`, the iterated oriented interval
integral `∫ y, ∫ t in (-(ℓ y / 2))..(ℓ y / 2), divergenceCLM ψ₀ ((y : E) + t • e)` splits into
twice the integral of `TauCeti.slabVerticalHalfDiff` minus the pairing of `Dℓ` with the transverse
boundary average `TauCeti.slabHorizAvg`. When `0 ≤ ℓ y` almost everywhere, this oriented interval
integral coincides with the set integral over the smooth symmetric slab
`{ (y : E) + t • e | |t| < ℓ y / 2 }`. -/
theorem integrable_and_integral_intervalIntegral_divergenceCLM_eq (e : E) (he : ‖e‖ = 1)
    (ψ₀ : 𝓓(Ω, E)) {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ 1 ℓ) :
    Integrable (fun y : (ℝ ∙ e)ᗮ =>
        ∫ t in (-(ℓ y / 2))..(ℓ y / 2), divergenceCLM ψ₀ ((y : E) + t • e)) volume ∧
      (∫ y : (ℝ ∙ e)ᗮ, ∫ t in (-(ℓ y / 2))..(ℓ y / 2), divergenceCLM ψ₀ ((y : E) + t • e)) =
        2 * (∫ y : (ℝ ∙ e)ᗮ, slabVerticalHalfDiff e ψ₀ y (ℓ y)) -
        ∫ y : (ℝ ∙ e)ᗮ, fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y) := by
  obtain ⟨hi1, heq1⟩ := integrable_and_integral_intervalIntegral_horizontal_divergence_eq e he ψ₀ hℓ
  obtain ⟨-, hdi⟩ := continuous_and_integrable_slabVerticalHalfDiff e he ψ₀ hℓ.continuous
  have hline (y : (ℝ ∙ e)ᗮ) :
      (∫ t in (-(ℓ y / 2))..(ℓ y / 2), divergenceCLM ψ₀ ((y : E) + t • e)) =
        (∫ t in (-(ℓ y / 2))..(ℓ y / 2), LinearMap.trace ℝ (ℝ ∙ e)ᗮ
          (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
            (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((z : E) + t • e))) y :
            (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) +
        2 * slabVerticalHalfDiff e ψ₀ y (ℓ y) := by
    have hg : ContDiff ℝ ∞ (fun s : ℝ => ⟪e, ψ₀ ((y : E) + s • e)⟫) :=
      (innerSL ℝ e).contDiff.comp (ψ₀.contDiff.comp
        (contDiff_const.add (contDiff_id.smul contDiff_const)))
    have hi_div : IntervalIntegrable (fun t => divergenceCLM ψ₀ ((y : E) + t • e)) volume
        (-(ℓ y / 2)) (ℓ y / 2) :=
      ((divergenceCLM ψ₀).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _
    have hi_v : IntervalIntegrable (deriv fun s : ℝ => ⟪e, ψ₀ ((y : E) + s • e)⟫) volume
        (-(ℓ y / 2)) (ℓ y / 2) :=
      (hg.continuous_deriv (by simp)).intervalIntegrable _ _
    have hi_h : IntervalIntegrable (fun t => LinearMap.trace ℝ (ℝ ∙ e)ᗮ
        (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
          (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((z : E) + t • e))) y :
          (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ))
        volume (-(ℓ y / 2)) (ℓ y / 2) := by
      convert hi_div.sub hi_v using 1
      ext t; linarith [divergenceCLM_orthogonalLine_eq e he ψ₀ y t]
    simp_rw [divergenceCLM_orthogonalLine_eq e he ψ₀ y]
    rw [intervalIntegral.integral_add hi_h hi_v,
      intervalIntegral.integral_deriv_eq_sub (fun s _ => hg.differentiable (by simp) s) hi_v,
      slabVerticalHalfDiff_apply]
    ring
  refine ⟨(hi1.add (hdi.const_mul 2)).congr (.of_forall fun y => (hline y).symm), ?_⟩
  simp_rw [hline]
  rw [integral_add hi1 (hdi.const_mul 2), heq1, integral_const_mul]
  ring

end Integral

end TauCeti
