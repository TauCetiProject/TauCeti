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
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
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
* `TauCeti.slabVerticalDiff`: the vertical boundary half-difference
  `(y, t) ↦ (1 / 2) * (⟪e, ψ₀ (y + (t / 2) • e)⟫ - ⟪e, ψ₀ (y - (t / 2) • e)⟫)`.

## Main results

* `TauCeti.slabHorizAvg_apply`, `TauCeti.slabVerticalDiff_apply`: pointwise evaluations of
  `TauCeti.slabHorizAvg` and `TauCeti.slabVerticalDiff`.
* `TauCeti.tsupport_slabHorizAvg_subset`: the support of `TauCeti.slabHorizAvg` is contained in the
  transverse projection of `tsupport ψ₀`.
* `TauCeti.integrable_and_integral_intervalIntegral_horizontal_divergence_eq`: for `ContDiff ℝ 1 ℓ`,
  the iterated oriented interval integral of the horizontal divergence of `ψ₀` from `-(ℓ y / 2)`
  to `ℓ y / 2` equals `-∫ y, fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y)`.
* `TauCeti.continuous_and_integrable_slabVerticalDiff`: continuity and integrability of the
  longitudinal boundary half-difference `y ↦ slabVerticalDiff e ψ₀ y (ℓ y)`.
* `TauCeti.integrable_and_integral_intervalIntegral_divergenceCLM_eq`: for `ContDiff ℝ 1 ℓ`, the
  iterated oriented interval integral of `divergenceCLM ψ₀` from `-(ℓ y / 2)` to `ℓ y / 2` splits
  into twice the integral of `y ↦ slabVerticalDiff e ψ₀ y (ℓ y)` minus
  `∫ y, fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y)`.
* `TauCeti.norm_sq_slabHorizAvg_add_slabVerticalDiff_sq_le_one`: when `‖ψ₀‖ ≤ 1`, the horizontal
  average and vertical half-difference satisfy
  `‖slabHorizAvg e he ψ₀ hℓ y‖ ^ 2 + slabVerticalDiff e ψ₀ y (ℓ y) ^ 2 ≤ 1`.
* `TauCeti.abs_slabVerticalDiff_le`: pointwise cutoff bound `min 1 (Mψ * |t|)` for the vertical
  boundary half-difference `slabVerticalDiff e ψ₀ y t` when `‖ψ₀‖ ≤ 1` and `‖D⟪e, ψ₀ ·⟫‖ ≤ Mψ`.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Set TestFunction TopologicalSpace
open scoped ContDiff Distributions RealInnerProductSpace

namespace TauCeti

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

/-- The horizontal boundary-average test vector field in `𝓓^{n}(⊤, (ℝ ∙ e)ᗮ)` associated to `ψ₀`
and a `C^n` signed thickness profile `ℓ`. -/
def slabHorizAvg (e : E) (he : ‖e‖ = 1) (ψ₀ : 𝓓(Ω, E)) {n : ℕ∞}
    {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ n ℓ) :
    𝓓^{n}((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ) where
  toFun y := (2 : ℝ)⁻¹ •
    ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + (ℓ y / 2) • e)) +
      (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + (-(ℓ y / 2)) • e)))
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
  hasCompactSupport' := by
    obtain ⟨hK, h0⟩ :=
      HasCompactSupport.isCompact_fst_image_tsupport_orthogonalLineEquiv_symm_and_eq_zero_of_notMem
        ψ₀.hasCompactSupport e he
    refine .of_support_subset_isCompact hK fun y hy => ?_
    by_contra hyK
    exact hy (by simp only [h0 hyK (ℓ y / 2), h0 hyK (-(ℓ y / 2)), map_zero, add_zero, smul_zero])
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
def slabVerticalDiff (e : E) (ψ₀ : 𝓓(Ω, E)) (y : (ℝ ∙ e)ᗮ) (t : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (⟪e, ψ₀ ((y : E) + (t / 2) • e)⟫ - ⟪e, ψ₀ ((y : E) + (-(t / 2)) • e)⟫)

/-- Pointwise evaluation of `TauCeti.slabVerticalDiff`. -/
@[simp]
theorem slabVerticalDiff_apply (e : E) (ψ₀ : 𝓓(Ω, E)) (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    slabVerticalDiff e ψ₀ y t =
      (2 : ℝ)⁻¹ * (⟪e, ψ₀ ((y : E) + (t / 2) • e)⟫ -
        ⟪e, ψ₀ ((y : E) + (-(t / 2)) • e)⟫) := (rfl)

/-- The topological support of `TauCeti.slabHorizAvg` is contained in the transverse projection of
`tsupport ψ₀` under `TauCeti.orthogonalLineEquiv e he`. -/
theorem tsupport_slabHorizAvg_subset (e : E) (he : ‖e‖ = 1) (ψ₀ : 𝓓(Ω, E)) {n : ℕ∞}
    {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ n ℓ) :
    tsupport (slabHorizAvg e he ψ₀ hℓ) ⊆
      Prod.fst '' ((orthogonalLineEquiv e he).symm '' tsupport ψ₀) := by
  obtain ⟨hK, h0⟩ :=
    ψ₀.hasCompactSupport.isCompact_fst_image_tsupport_orthogonalLineEquiv_symm_and_eq_zero_of_notMem
      e he
  refine closure_minimal (fun y hy => ?_) hK.isClosed
  by_contra hyK
  exact hy (by simp only [slabHorizAvg_apply, h0 hyK (ℓ y / 2), h0 hyK (-(ℓ y / 2)),
    map_zero, add_zero, smul_zero])

/-- Pointwise Pythagorean bound for the horizontal average `TauCeti.slabHorizAvg` and vertical
half-difference `TauCeti.slabVerticalDiff` of `ψ₀` with `‖ψ₀‖ ≤ 1` on the boundary of a smooth
symmetric slab. -/
theorem norm_sq_slabHorizAvg_add_slabVerticalDiff_sq_le_one (e : E) (he : ‖e‖ = 1)
    (ψ₀ : 𝓓(Ω, E)) (hψ1 : ∀ x, ‖ψ₀ x‖ ≤ 1) {n : ℕ∞} {ℓ : (ℝ ∙ e)ᗮ → ℝ}
    (hℓ : ContDiff ℝ n ℓ) (y : (ℝ ∙ e)ᗮ) :
    ‖slabHorizAvg e he ψ₀ hℓ y‖ ^ 2 + slabVerticalDiff e ψ₀ y (ℓ y) ^ 2 ≤ 1 := by
  rw [slabHorizAvg_apply, slabVerticalDiff_apply]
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

/-- Pointwise bound `|slabVerticalDiff e ψ₀ y t| ≤ min 1 (Mψ * |t|)` for the vertical boundary
half-difference of a test vector field `ψ₀` with `‖ψ₀‖ ≤ 1` and `‖D⟪e, ψ₀ ·⟫‖ ≤ Mψ`. -/
theorem abs_slabVerticalDiff_le (e : E) (he : ‖e‖ = 1) (ψ₀ : 𝓓(Ω, E))
    (hψ1 : ∀ x, ‖ψ₀ x‖ ≤ 1) {Mψ : ℝ}
    (hMψ : ∀ x, ‖fderiv ℝ (fun z : E => ⟪e, ψ₀ z⟫) x‖ ≤ Mψ)
    (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    |slabVerticalDiff e ψ₀ y t| ≤ min 1 (Mψ * |t|) := by
  rw [slabVerticalDiff_apply]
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

end

section RescaledField

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Pointwise Leibniz-and-chain-rule identity for the divergence of a field rescaled along a
scalar function `a`: `z ↦ a z • A z (a z * u)`. -/
private theorem trace_fderiv_smul_comp_mul {A : F → ℝ → F} {a : F → ℝ} {u : ℝ}
    {y : F} (hA : DifferentiableAt ℝ (Function.uncurry A) (y, a y * u))
    (ha : DifferentiableAt ℝ a y) :
    LinearMap.trace ℝ F (fderiv ℝ (fun z : F => a z • A z (a z * u)) y : F →ₗ[ℝ] F) =
      a y * LinearMap.trace ℝ F (fderiv ℝ (fun z : F => A z (a y * u)) y : F →ₗ[ℝ] F) +
        deriv (fun s : ℝ => fderiv ℝ a y (s • A y (a y * s))) u := by
  have hmul : HasFDerivAt (fun z : F => a z * u) (u • fderiv ℝ a y) y := by
    simpa only [mul_comm] using (ha.hasFDerivAt.const_mul u).congr_of_eventuallyEq
      (.of_forall fun z => mul_comm (a z) u)
  have hAd : DifferentiableAt ℝ (A y) (a y * u) :=
    hA.comp (a y * u) (differentiableAt_const y |>.prodMk differentiableAt_id)
  have hcomp_diff : DifferentiableAt ℝ (fun z : F => A z (a z * u)) y :=
    hA.fun_comp' y (differentiableAt_id.prodMk hmul.differentiableAt)
  have hcomp_eq : fderiv ℝ (fun z : F => A z (a z * u)) y =
      fderiv ℝ (fun z : F => A z (a y * u)) y +
        (u • fderiv ℝ a y).smulRight (deriv (A y) (a y * u)) := by
    ext v
    have hg := fderiv_comp_graph_apply (f := Function.uncurry A) hmul.differentiableAt hA v
    have hleft := congrArg (fun L => L v) (fderiv_slice_left hA)
    simp only [Function.uncurry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      at hg hleft
    rw [hg, ← hleft, hmul.fderiv, hAd.hasDerivAt.hasFDerivAt.fderiv]
    simp [ContinuousLinearMap.smulRight_apply]
  have hlin : HasDerivAt (fun s : ℝ => a y * s) (a y) u := by
    simpa using (hasDerivAt_id u).const_mul (a y)
  have hsm := (hasDerivAt_id u).smul (hAd.hasDerivAt.scomp u hlin)
  have hΦd : HasDerivAt (fun s : ℝ => fderiv ℝ a y (s • A y (a y * s)))
      (fderiv ℝ a y (u • (a y • deriv (A y) (a y * u)) + (1 : ℝ) • A y (a y * u))) u :=
    (fderiv ℝ a y).hasFDerivAt.comp_hasDerivAt u hsm
  rw [trace_fderiv_smul ha hcomp_diff, hcomp_eq, ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight, hΦd.deriv]
  simp only [smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
    map_add, map_smul, one_smul]
  ring

/-- Continuity on `ℝ × F` of the two pieces in `trace_fderiv_smul_comp_mul`. -/
private theorem continuous_mul_trace_fderiv_comp_mul_and_continuous_deriv {A : F → ℝ → F}
    (hA : ContDiff ℝ 1 (Function.uncurry A)) {a : F → ℝ} (ha : ContDiff ℝ 1 a) :
    Continuous (fun q : ℝ × F =>
        a q.2 * LinearMap.trace ℝ F
          (fderiv ℝ (fun z : F => A z (a q.2 * q.1)) q.2 : F →ₗ[ℝ] F)) ∧
      Continuous (fun q : ℝ × F =>
        deriv (fun s : ℝ => fderiv ℝ a q.2 (s • A q.2 (a q.2 * s))) q.1) := by
  have hFA_cont : Continuous (fun p : ℝ × F => fderiv ℝ (fun z : F => A z p.1) p.2) :=
    continuous_fderiv_slice_right (f := fun t z => A z t)
      (hA.comp (contDiff_snd.prodMk contDiff_fst))
  have hP1 : Continuous (fun q : ℝ × F =>
      a q.2 * LinearMap.trace ℝ F
        (fderiv ℝ (fun z : F => A z (a q.2 * q.1)) q.2 : F →ₗ[ℝ] F)) := by
    simp_rw [← traceCLM_apply]
    exact (ha.continuous.comp continuous_snd).mul <|
      (traceCLM ℝ F).continuous.comp <| hFA_cont.comp
        (((ha.continuous.comp continuous_snd).mul continuous_fst).prodMk continuous_snd)
  have hWu : ContDiff ℝ 1 (fun q : ℝ × F => a q.2 • A q.2 (a q.2 * q.1)) :=
    (ha.comp contDiff_snd).smul
      (hA.comp (contDiff_snd.prodMk ((ha.comp contDiff_snd).mul contDiff_fst)))
  have hdiv : Continuous (fun q : ℝ × F => LinearMap.trace ℝ F
      (fderiv ℝ (fun z : F => a z • A z (a z * q.1)) q.2 : F →ₗ[ℝ] F)) := by
    simp_rw [← traceCLM_apply]
    exact (traceCLM ℝ F).continuous.comp
      (continuous_fderiv_slice_right (f := fun u z => a z • A z (a z * u)) hWu)
  refine ⟨hP1, ?_⟩
  convert hdiv.sub hP1 using 1
  ext ⟨u, y⟩
  simp only [Pi.sub_apply]
  linarith [trace_fderiv_smul_comp_mul (hA.differentiable one_ne_zero (y, a y * u))
    (ha.differentiable one_ne_zero y)]

omit [FiniteDimensional ℝ F] in
/-- Off a closed set `K` outside which `A` vanishes, both pieces in `trace_fderiv_smul_comp_mul`
vanish. -/
private theorem mul_trace_fderiv_comp_mul_eq_zero_and_deriv_eq_zero_of_notMem
    {K : Set F} (hK : IsClosed K) {A : F → ℝ → F} (hA0 : ∀ {y : F}, y ∉ K → ∀ t, A y t = 0)
    (a : F → ℝ) (u : ℝ) {y : F} (hy : y ∉ K) :
    a y * LinearMap.trace ℝ F (fderiv ℝ (fun z : F => A z (a y * u)) y : F →ₗ[ℝ] F) = 0 ∧
      deriv (fun s : ℝ => fderiv ℝ a y (s • A y (a y * s))) u = 0 := by
  refine ⟨?_, ?_⟩
  · have hloc : (fun z : F => A z (a y * u)) =ᶠ[nhds y] 0 :=
      Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hy) fun z hz => hA0 hz _
    simp [hloc.fderiv_eq]
  · have hloc : (fun s : ℝ => fderiv ℝ a y (s • A y (a y * s))) = 0 :=
      funext fun s => by simp [hA0 hy]
    rw [hloc]
    simp

/-- For any fixed parameter `u : ℝ`, when `A` is `C¹` and vanishes outside a compact set `K`, and
`a` is `C¹`, integrating the rescaled divergence piece `a y * div_y (A · (a y * u))` against an
additive Haar measure equals minus the integral of the `u`-derivative term. -/
private theorem integral_mul_trace_fderiv_comp_mul_eq_neg
    [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure]
    {K : Set F} (hK : IsCompact K) {A : F → ℝ → F} (hA : ContDiff ℝ 1 (Function.uncurry A))
    (hA0 : ∀ {y : F}, y ∉ K → ∀ t, A y t = 0) {a : F → ℝ} (ha : ContDiff ℝ 1 a) (u : ℝ) :
    (∫ y : F, a y * LinearMap.trace ℝ F
        (fderiv ℝ (fun z : F => A z (a y * u)) y : F →ₗ[ℝ] F) ∂μ) =
      -∫ y : F, deriv (fun s : ℝ => fderiv ℝ a y (s • A y (a y * s))) u ∂μ := by
  let W : F → F := fun y => a y • A y (a y * u)
  have hW : ContDiff ℝ 1 W :=
    ha.smul (hA.comp (contDiff_id.prodMk (ha.mul contDiff_const)))
  have hWc : HasCompactSupport W := .of_support_subset_isCompact hK fun y hy => by
    by_contra hyK
    exact hy (by simp [W, hA0 hyK])
  have hW_int : Integrable (fderiv ℝ W) μ :=
    (hW.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hWc.fderiv (𝕜 := ℝ))
  have hW0 : ∫ y : F, LinearMap.trace ℝ F (fderiv ℝ W y : F →ₗ[ℝ] F) ∂μ = 0 := by
    simp_rw [← traceCLM_apply]
    rw [(traceCLM ℝ F).integral_comp_comm hW_int,
      integral_fderiv_eq_zero_of_hasCompactSupport hW hWc, map_zero]
  obtain ⟨hP1c, hP2c⟩ := continuous_mul_trace_fderiv_comp_mul_and_continuous_deriv hA ha
  have hi1 : Integrable (fun y : F => a y * LinearMap.trace ℝ F
      (fderiv ℝ (fun z : F => A z (a y * u)) y : F →ₗ[ℝ] F)) μ :=
    (hP1c.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact hK fun y hy => by
        by_contra hyK
        exact hy (mul_trace_fderiv_comp_mul_eq_zero_and_deriv_eq_zero_of_notMem
          hK.isClosed hA0 a u hyK).1)
  have hi2 : Integrable (fun y : F =>
      deriv (fun s : ℝ => fderiv ℝ a y (s • A y (a y * s))) u) μ :=
    (hP2c.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact hK fun y hy => by
        by_contra hyK
        exact hy (mul_trace_fderiv_comp_mul_eq_zero_and_deriv_eq_zero_of_notMem
          hK.isClosed hA0 a u hyK).2)
  have hsum : (∫ y : F, a y * LinearMap.trace ℝ F
        (fderiv ℝ (fun z : F => A z (a y * u)) y : F →ₗ[ℝ] F) ∂μ) +
      (∫ y : F, deriv (fun s : ℝ => fderiv ℝ a y (s • A y (a y * s))) u ∂μ) =
      ∫ y : F, LinearMap.trace ℝ F (fderiv ℝ W y : F →ₗ[ℝ] F) ∂μ := by
    rw [← integral_add hi1 hi2]
    exact integral_congr_ae (.of_forall fun y =>
      (trace_fderiv_smul_comp_mul (hA.differentiable one_ne_zero (y, a y * u))
        (ha.differentiable one_ne_zero y)).symm)
  linarith

end RescaledField

section Integral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Boundary evaluation for the `u`-derivative term in
`integrable_and_integral_intervalIntegral_horizontal_divergence_eq`: integrating over
`u ∈ [-1, 1]` yields `fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y)`. -/
private theorem integral_deriv_fderiv_smul_eq (e : E) (he : ‖e‖ = 1) (ψ₀ : 𝓓(Ω, E))
    {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ 1 ℓ) (y : (ℝ ∙ e)ᗮ) :
    (∫ u in (-1 : ℝ)..1, deriv (fun s : ℝ => fderiv ℝ (fun z => ℓ z / 2) y
        (s • (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + (ℓ y / 2 * s) • e)))) u) =
      fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y) := by
  set A : (ℝ ∙ e)ᗮ → ℝ → (ℝ ∙ e)ᗮ :=
    fun y t => (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + t • e))
  have hA : ContDiff ℝ ∞ (Function.uncurry A) :=
    (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.contDiff.comp (ψ₀.contDiff.comp
      (((ℝ ∙ e)ᗮ.subtypeL.contDiff.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)))
  have hΦ : ContDiff ℝ ∞ (fun s : ℝ => fderiv ℝ (fun z => ℓ z / 2) y (s • A y (ℓ y / 2 * s))) :=
    (fderiv ℝ (fun z => ℓ z / 2) y).contDiff.comp
      (contDiff_id.smul (hA.comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id))))
  have ha_fderiv : fderiv ℝ (fun z => ℓ z / 2) y = (2 : ℝ)⁻¹ • fderiv ℝ ℓ y :=
    (((hℓ.differentiable one_ne_zero y).hasFDerivAt.const_mul (2 : ℝ)⁻¹).congr_of_eventuallyEq
      (.of_forall fun z => div_eq_inv_mul (ℓ z) 2)).fderiv
  rw [intervalIntegral.integral_deriv_eq_sub (fun s _ => hΦ.differentiable (by simp) s)
    ((hΦ.continuous_deriv (by simp)).intervalIntegrable _ _)]
  simp only [ha_fderiv, slabHorizAvg_apply, A, _root_.smul_apply, smul_eq_mul, one_smul,
    mul_one, mul_neg_one, neg_one_smul, map_neg, map_add, map_smul]
  ring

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
  set A : (ℝ ∙ e)ᗮ → ℝ → (ℝ ∙ e)ᗮ :=
    fun y t => (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + t • e)) with hA_def
  have hA : ContDiff ℝ ∞ (Function.uncurry A) :=
    (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.contDiff.comp (ψ₀.contDiff.comp
      (((ℝ ∙ e)ᗮ.subtypeL.contDiff.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)))
  let a : (ℝ ∙ e)ᗮ → ℝ := fun y => ℓ y / 2
  have ha : ContDiff ℝ 1 a := hℓ.div_const 2
  obtain ⟨hK, hψ0⟩ :=
    ψ₀.hasCompactSupport.isCompact_fst_image_tsupport_orthogonalLineEquiv_symm_and_eq_zero_of_notMem
      e he
  have hA0 {y : (ℝ ∙ e)ᗮ} (hy : y ∉ Prod.fst '' ((orthogonalLineEquiv e he).symm '' tsupport ψ₀))
      (t : ℝ) : A y t = 0 := by simp [hA_def, hψ0 hy t]
  -- Swap `∫_y ∫_{u ∈ [-1, 1]}` for both rescaled-field pieces using joint continuity and compact
  -- transverse support.
  obtain ⟨hP1c, hP2c⟩ :=
    continuous_mul_trace_fderiv_comp_mul_and_continuous_deriv (hA.of_le (by simp)) ha
  have h1 := intervalIntegral.integrable_and_integral_swap_of_continuous (-1) 1 hK hP1c
    fun u _ y hy =>
      (mul_trace_fderiv_comp_mul_eq_zero_and_deriv_eq_zero_of_notMem hK.isClosed hA0 a u hy).1
  have h2 := intervalIntegral.integrable_and_integral_swap_of_continuous (-1) 1 hK hP2c
    fun u _ y hy =>
      (mul_trace_fderiv_comp_mul_eq_zero_and_deriv_eq_zero_of_notMem hK.isClosed hA0 a u hy).2
  -- Rescale `t = (ℓ y / 2) u` on `[-1, 1]` to match the original horizontal divergence integral.
  have hp1_eq (y : (ℝ ∙ e)ᗮ) : (∫ u in (-1 : ℝ)..1,
      a y * LinearMap.trace ℝ (ℝ ∙ e)ᗮ
        (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ => A z (a y * u)) y : (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) =
      ∫ t in (-(ℓ y / 2))..(ℓ y / 2),
        LinearMap.trace ℝ (ℝ ∙ e)ᗮ (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
          (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((z : E) + t • e))) y :
          (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ) := by
    dsimp only [a, A]
    rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_mul_left
        (f := fun t => LinearMap.trace ℝ (ℝ ∙ e)ᗮ
          (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
            (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((z : E) + t • e))) y :
            (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)),
      mul_neg_one, mul_one]
  refine ⟨h1.1.congr (.of_forall hp1_eq), ?_⟩
  -- Apply the compact-support rescaled-field divergence identity for each `u` and evaluate the
  -- resulting `u`-integral via the fundamental theorem of calculus.
  rw [← integral_congr_ae (.of_forall hp1_eq), ← h1.2]
  simp_rw [integral_mul_trace_fderiv_comp_mul_eq_neg hK (hA.of_le (by simp)) hA0 ha,
    intervalIntegral.integral_neg]
  rw [h2.2]
  dsimp only [a, A]
  congr 1
  exact integral_congr_ae (.of_forall (integral_deriv_fderiv_smul_eq e he ψ₀ hℓ))

/-- Continuity and integrability of the longitudinal boundary half-difference `slabVerticalDiff`
at `ℓ y` for a continuous signed thickness profile `ℓ`. -/
theorem continuous_and_integrable_slabVerticalDiff (e : E) (he : ‖e‖ = 1)
    (ψ₀ : 𝓓(Ω, E)) {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : Continuous ℓ) :
    Continuous (fun y : (ℝ ∙ e)ᗮ => slabVerticalDiff e ψ₀ y (ℓ y)) ∧
      Integrable (fun y : (ℝ ∙ e)ᗮ => slabVerticalDiff e ψ₀ y (ℓ y)) volume := by
  have hpos : Continuous fun y : (ℝ ∙ e)ᗮ => ⟪e, ψ₀ ((y : E) + (ℓ y / 2) • e)⟫ :=
    (innerSL ℝ e).continuous.comp (ψ₀.continuous.comp
      ((ℝ ∙ e)ᗮ.subtypeL.continuous.add ((hℓ.div_const 2).smul continuous_const)))
  have hneg : Continuous fun y : (ℝ ∙ e)ᗮ => ⟪e, ψ₀ ((y : E) + (-(ℓ y / 2)) • e)⟫ :=
    (innerSL ℝ e).continuous.comp (ψ₀.continuous.comp
      ((ℝ ∙ e)ᗮ.subtypeL.continuous.add
        ((hℓ.div_const 2).neg.smul continuous_const)))
  have hdc : Continuous fun y : (ℝ ∙ e)ᗮ => slabVerticalDiff e ψ₀ y (ℓ y) :=
    continuous_const.mul (hpos.sub hneg)
  obtain ⟨hK, h0⟩ :=
    ψ₀.hasCompactSupport.isCompact_fst_image_tsupport_orthogonalLineEquiv_symm_and_eq_zero_of_notMem
      e he
  refine ⟨hdc, hdc.integrable_of_hasCompactSupport (.of_support_subset_isCompact hK fun y hy => ?_)⟩
  by_contra hyK
  exact hy (by simp only [slabVerticalDiff_apply, h0 hyK (ℓ y / 2), h0 hyK (-(ℓ y / 2)),
    inner_zero_right, sub_self, mul_zero])

/-- For any `C¹` signed thickness profile `ℓ : (ℝ ∙ e)ᗮ → ℝ`, the iterated oriented interval
integral `∫ y, ∫ t in (-(ℓ y / 2))..(ℓ y / 2), divergenceCLM ψ₀ ((y : E) + t • e)` splits into
twice the integral of `TauCeti.slabVerticalDiff` minus the pairing of `Dℓ` with the transverse
boundary average `TauCeti.slabHorizAvg`. When `0 ≤ ℓ y` almost everywhere, this oriented interval
integral coincides with the set integral over the smooth symmetric slab
`{ (y : E) + t • e | |t| < ℓ y / 2 }`. -/
theorem integrable_and_integral_intervalIntegral_divergenceCLM_eq (e : E) (he : ‖e‖ = 1)
    (ψ₀ : 𝓓(Ω, E)) {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ 1 ℓ) :
    Integrable (fun y : (ℝ ∙ e)ᗮ =>
        ∫ t in (-(ℓ y / 2))..(ℓ y / 2), divergenceCLM ψ₀ ((y : E) + t • e)) volume ∧
      (∫ y : (ℝ ∙ e)ᗮ, ∫ t in (-(ℓ y / 2))..(ℓ y / 2), divergenceCLM ψ₀ ((y : E) + t • e)) =
        2 * (∫ y : (ℝ ∙ e)ᗮ, slabVerticalDiff e ψ₀ y (ℓ y)) -
        ∫ y : (ℝ ∙ e)ᗮ, fderiv ℝ ℓ y (slabHorizAvg e he ψ₀ hℓ y) := by
  obtain ⟨hi1, heq1⟩ := integrable_and_integral_intervalIntegral_horizontal_divergence_eq e he ψ₀ hℓ
  obtain ⟨-, hdi⟩ := continuous_and_integrable_slabVerticalDiff e he ψ₀ hℓ.continuous
  have hline (y : (ℝ ∙ e)ᗮ) :
      (∫ t in (-(ℓ y / 2))..(ℓ y / 2), divergenceCLM ψ₀ ((y : E) + t • e)) =
        (∫ t in (-(ℓ y / 2))..(ℓ y / 2), LinearMap.trace ℝ (ℝ ∙ e)ᗮ
          (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
            (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((z : E) + t • e))) y :
            (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) +
        2 * slabVerticalDiff e ψ₀ y (ℓ y) := by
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
      slabVerticalDiff_apply]
    ring
  refine ⟨(hi1.add (hdi.const_mul 2)).congr (.of_forall fun y => (hline y).symm), ?_⟩
  simp_rw [hline]
  rw [integral_add hi1 (hdi.const_mul 2), heq1, integral_const_mul]
  ring

end Integral

end TauCeti
