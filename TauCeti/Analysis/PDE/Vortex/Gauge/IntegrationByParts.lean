/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Gauge.Fixed
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.LinearAlgebra.Trace.Complex
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Integration by parts and weak solutions for the gauge-fixed vortex operator

This file proves the Green identities and integration-by-parts formulas showing that
`gaugeAdjoint` (`d₀*`) and `gaugeFixedAdjoint` (`L_x*`) are the formal `L²` adjoints of
`gaugeDirection` (`d₀`) and `gaugeFixedOperator` (`L_x`), together with the resulting
equivalence of `C¹` weak and classical solutions of `L_x y = f`.

## Main results

* `integral_mul_gaugeAdjoint` and `integral_inner_gaugeFixedOperator`: the integration-by-parts
  identities `∫ f d₀* y = ∫ ⟪d₀ f, y⟫` and `∫ ⟪L_x y, η⟫ = ∫ ⟪y, L_x* η⟫`, for `C¹` data with one
  factor compactly supported and any additive Haar measure. The first also holds without compact
  support when the currents `f y₀`, `f y₁` and their derivatives are integrable
  (`integral_mul_gaugeAdjoint_of_integrable`), in particular for differentiable data square
  integrable together with their first derivatives (`integral_mul_gaugeAdjoint_of_memLp`).
  The divergence terms of the pointwise Green identity of `L_x` are discarded by
  `integral_eq_of_eq_add_fderiv_pair_of_hasCompactSupport`, for any pair of `C¹` fields one of
  which is compactly supported.
* `integral_inner_gaugeDirection_eq_zero`: `∫ ⟪d₀ u, y⟫ = 0` when `d₀* y = 0` and `u`, `d₀ u`,
  `y` are square integrable, with no support condition on `u`.
* `integrable_inner_gaugeFixedAdjoint` and `integral_inner_gaugeFixedAdjoint_eq_zero`: the
  pairing `⟪y, L_x* η⟫` with a compactly supported `C¹` field `η` is integrable, and it integrates
  to zero when `L_x y = 0`.
* `gaugeFixedOperator_ae_eq_of_integral_inner_gaugeFixedAdjoint_eq`: a `C¹` weak solution of
  `L_x y = g`, tested against smooth compactly supported fields, solves it almost everywhere, by
  integration by parts and the fundamental lemma of the calculus of variations
  (`TauCeti.ae_eq_of_forall_integral_inner_eq`).
* `forall_integral_inner_gaugeFixedAdjoint_eq_iff`: a `C¹` field is a weak solution of
  `L_x y = f`, for continuous `f`, exactly when it is a classical solution.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980.
* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277--292.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory
open scoped RealInnerProductSpace

variable {μ : Measure ℂ} [μ.IsAddHaarMeasure]

/-- The pointwise Green identity for `d₀*`: `f d₀* y - ⟪d₀ f, y⟫ = ∂₁ (f y₀) + ∂₂ (f y₁)`. -/
theorem mul_gaugeAdjoint_eq {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ} {z : ℂ}
    (hy : DifferentiableAt ℝ y z) (hf : DifferentiableAt ℝ f z) :
    f z * gaugeAdjoint x y z = ⟪gaugeDirection x f z, y z⟫ +
      fderiv ℝ (fun w ↦ f w * y w 0) z 1 + fderiv ℝ (fun w ↦ f w * y w 1) z I := by
  have hyi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ y w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hy :)
  simp (disch := fun_prop) [PiLp.inner_apply, Fin.sum_univ_four, fderiv_fun_mul]
  ring

/-- The pointwise Green identity for `L_x`: `⟪L_x y, η⟫ - ⟪y, L_x* η⟫` is the divergence
`∂₁ V₁ + ∂₂ V₂` of an explicit bilinear current. -/
private theorem inner_gaugeFixedOperator_eq {x y η : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hy : DifferentiableAt ℝ y z) (hη : DifferentiableAt ℝ η z) :
    ⟪gaugeFixedOperator x y z, η z⟫ = ⟪y z, gaugeFixedAdjoint x η z⟫ +
      fderiv ℝ (fun w ↦ y w 0 * η w 0 - y w 1 * η w 1 + y w 2 * η w 2 + y w 3 * η w 3) z 1 +
      fderiv ℝ (fun w ↦ y w 1 * η w 0 + y w 0 * η w 1 - y w 3 * η w 2 + y w 2 * η w 3) z I := by
  have hyi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ y w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hy :)
  have hηi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ η w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hη :)
  simp (disch := fun_prop) [PiLp.inner_apply, Fin.sum_univ_four, fderiv_fun_mul,
    fderiv_fun_add, fderiv_fun_sub]
  ring

/-- **Integrating a Green identity of the gauge action, for integrable data.** If
`F = G + ∂₁ (f y₀) + ∂₂ (f y₁)` pointwise for a differentiable variation `y` and a differentiable
phase `f` such that the currents `f y₀`, `f y₁` and their derivatives `∂₁ (f y₀)`, `∂₂ (f y₁)` are
integrable, then `∫ F = ∫ G`. When `F` is not integrable, both integrals are zero. -/
theorem integral_eq_of_eq_add_fderiv_mul_of_integrable {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    {f F G : ℂ → ℝ} (hy : Differentiable ℝ y) (hf : Differentiable ℝ f)
    (h₀ : Integrable (fun z ↦ f z * y z 0) μ) (h₁ : Integrable (fun z ↦ f z * y z 1) μ)
    (h₀' : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w 0) z 1) μ)
    (h₁' : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w 1) z I) μ)
    (hFG : ∀ z, F z = G z + fderiv ℝ (fun w ↦ f w * y w 0) z 1 +
      fderiv ℝ (fun w ↦ f w * y w 1) z I) :
    ∫ z, F z ∂μ = ∫ z, G z ∂μ := by
  have hg (i : Fin 4) : Differentiable ℝ fun w ↦ f w * y w i :=
    hf.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hy :)
  have h (z : ℂ) : G z = F z -
      fderiv ℝ (fun w ↦ f w * y w 0) z 1 - fderiv ℝ (fun w ↦ f w * y w 1) z I := by
    rw [hFG z]
    ring
  simp_rw [h]
  by_cases hmain : Integrable F μ
  · rw [integral_sub _ h₁', integral_sub hmain h₀',
      integral_fderiv_apply_eq_zero_of_integrable (hg 0) h₀ h₀',
      integral_fderiv_apply_eq_zero_of_integrable (hg 1) h₁ h₁', sub_zero, sub_zero]
    exact hmain.sub h₀'
  · rw [integral_undef hmain, integral_undef]
    intro hn
    exact hmain (((hn.add h₁').add h₀').congr
      (ae_of_all _ fun z ↦ by simp only [Pi.add_apply]; ring))

/-- **Integrating a Green identity of the gauge action**: if `F = G + ∂₁ (f y₀) + ∂₂ (f y₁)`
pointwise for a `C¹` variation `y` and a compactly supported `C¹` phase `f`, then
`∫ F = ∫ G`. -/
theorem integral_eq_of_eq_add_fderiv_mul_of_hasCompactSupport
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} {f F G : ℂ → ℝ}
    (hy : ContDiff ℝ 1 y) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hFG : ∀ z, F z = G z + fderiv ℝ (fun w ↦ f w * y w 0) z 1 +
      fderiv ℝ (fun w ↦ f w * y w 1) z I) :
    ∫ z, F z ∂μ = ∫ z, G z ∂μ := by
  have hg (i : Fin 4) : ContDiff ℝ 1 fun w ↦ f w * y w i :=
    hf.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hy :)
  have hgc (i : Fin 4) : HasCompactSupport fun w ↦ f w * y w i := hfc.mul_right
  exact integral_eq_of_eq_add_fderiv_mul_of_integrable (hy.differentiable one_ne_zero)
    (hf.differentiable one_ne_zero) ((hg 0).continuous.integrable_of_hasCompactSupport (hgc 0))
    ((hg 1).continuous.integrable_of_hasCompactSupport (hgc 1))
    (integrable_fderiv_apply_of_hasCompactSupport (hg 0) (hgc 0) 1)
    (integrable_fderiv_apply_of_hasCompactSupport (hg 1) (hgc 1) I) hFG

/-- **`d₀*` is the formal adjoint of the infinitesimal gauge action, for integrable data**:
`∫ f d₀* y = ∫ ⟪d₀ f, y⟫` for a field `x`, a differentiable variation `y` and a differentiable
phase `f` such that the currents `f y₀`, `f y₁` and their derivatives `∂₁ (f y₀)`, `∂₂ (f y₁)` are
integrable. When `f d₀* y` is not integrable, both integrals are zero. -/
theorem integral_mul_gaugeAdjoint_of_integrable {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ}
    (hy : Differentiable ℝ y) (hf : Differentiable ℝ f)
    (h₀ : Integrable (fun z ↦ f z * y z 0) μ) (h₁ : Integrable (fun z ↦ f z * y z 1) μ)
    (h₀' : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w 0) z 1) μ)
    (h₁' : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w 1) z I) μ) :
    ∫ z, f z * gaugeAdjoint x y z ∂μ = ∫ z, ⟪gaugeDirection x f z, y z⟫ ∂μ :=
  integral_eq_of_eq_add_fderiv_mul_of_integrable hy hf h₀ h₁ h₀' h₁' fun z ↦
    mul_gaugeAdjoint_eq (hy z) (hf z)

/-- **`d₀*` is the formal adjoint of the infinitesimal gauge action**: `∫ f d₀* y = ∫ ⟪d₀ f, y⟫`
for a field `x`, a `C¹` variation `y` and a compactly supported `C¹` phase `f`. When `x` is
not continuous, both integrals may be zero because `f d₀* y` is not integrable. -/
theorem integral_mul_gaugeAdjoint {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ}
    (hy : ContDiff ℝ 1 y) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ z, f z * gaugeAdjoint x y z ∂μ = ∫ z, ⟪gaugeDirection x f z, y z⟫ ∂μ :=
  integral_eq_of_eq_add_fderiv_mul_of_hasCompactSupport hy hf hfc fun z ↦
    mul_gaugeAdjoint_eq (hy.differentiable one_ne_zero z) (hf.differentiable one_ne_zero z)

/-- **`d₀*` is the formal adjoint of the infinitesimal gauge action on square-integrable data**:
`∫ f d₀* y = ∫ ⟪d₀ f, y⟫` for a field `x`, a differentiable phase `f` and a differentiable
variation `y` which are square integrable together with their first directional derivatives, as
are the `C¹` elements of `H¹`. Unlike `integral_mul_gaugeAdjoint`, neither factor need have
compact support. When `x` is unbounded (or not continuous), `f d₀* y` need not be integrable and
both integrals may be zero; for bounded continuous `x` both sides are genuine integrals. -/
theorem integral_mul_gaugeAdjoint_of_memLp {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ}
    (hy : Differentiable ℝ y) (hf : Differentiable ℝ f) (hy₂ : MemLp y 2 μ)
    (hdy : ∀ i v, MemLp (fun z ↦ fderiv ℝ (fun w ↦ y w i) z v) 2 μ) (hf₂ : MemLp f 2 μ)
    (hdf : ∀ v, MemLp (fun z ↦ fderiv ℝ f z v) 2 μ) :
    ∫ z, f z * gaugeAdjoint x y z ∂μ = ∫ z, ⟪gaugeDirection x f z, y z⟫ ∂μ := by
  have hyi (i : Fin 4) : Differentiable ℝ fun w ↦ y w i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hy :)
  have hy₂i (i : Fin 4) : MemLp (fun z ↦ y z i) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hy₂
  -- Each divergence term `∂_v (f yᵢ) = ∂_v f yᵢ + f ∂_v yᵢ` is integrable.
  have hdiv (i : Fin 4) (v : ℂ) : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w i) z v) μ := by
    have hd (z : ℂ) : fderiv ℝ (fun w ↦ f w * y w i) z v =
        fderiv ℝ f z v * y z i + f z * fderiv ℝ (fun w ↦ y w i) z v := by
      rw [fderiv_fun_mul (hf z) (hyi i z)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    simp_rw [hd]
    exact ((hdf v).integrable_mul (hy₂i i)).add (hf₂.integrable_mul (hdy i v))
  exact integral_mul_gaugeAdjoint_of_integrable hy hf (hf₂.integrable_mul (hy₂i 0))
    (hf₂.integrable_mul (hy₂i 1)) (hdiv 0 1) (hdiv 1 I)

/-- **Infinitesimal gauge transformations are `L²`-orthogonal to the Coulomb slice.** Let `y` be a
square-integrable `C¹` variation with `d₀* y = 0` at a field `x`, and let `u` be a square-integrable
`C¹` phase whose infinitesimal gauge transformation `d₀ u` is square integrable. Then
`∫ ⟪d₀ u, y⟫ = 0`. For compactly supported `u` this is the formal adjointness
`TauCeti.Vortex.integral_mul_gaugeAdjoint`; no decay of `u` beyond square integrability is
assumed. -/
theorem integral_inner_gaugeDirection_eq_zero {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {u : ℂ → ℝ}
    (hy : ContDiff ℝ 1 y) (hy₂ : MemLp y 2) (hyd : ∀ z, gaugeAdjoint x y z = 0)
    (hu : ContDiff ℝ 1 u) (hu₂ : MemLp u 2) (hdu : MemLp (gaugeDirection x u) 2) :
    ∫ z, ⟪gaugeDirection x u z, y z⟫ = 0 := by
  -- Whole-space integration by parts (`HasWeakDivergenceOn.integral_apply_eq_neg_integral_mul`)
  -- of `u` against the planar field `Y = y₀ + y₁ i`: since `d₀* y = 0`, `Y` has divergence
  -- `x₃ y₂ - x₂ y₃`, and `du (Y)` is minus the connection part of `⟪d₀ u, y⟫`.
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) 0 + I • (ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) 1)
  have hL (v : EuclideanSpace ℝ (Fin 4)) : L v = v 0 + v 1 * I := by simp [L, mul_comm]
  have hY : ContDiff ℝ 1 (L ∘ y) := L.contDiff.comp hy
  have hi {f g : ℂ → EuclideanSpace ℝ (Fin 4)} (hf : MemLp f 2) (hg : MemLp g 2) (i j : Fin 4) :
      Integrable fun z ↦ f z i * g z j := by
    have hf' : MemLp (fun z ↦ f z i) 2 := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hf
    exact hf'.integrable_mul ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hg :)
  have hdiv (z : ℂ) : LinearMap.trace ℝ ℂ (fderiv ℝ (L ∘ y) z) =
      x z 3 * y z 2 - x z 2 * y z 3 := by
    have hyz := (hy.differentiable one_ne_zero z).hasFDerivAt
    have hyi (i : Fin 4) := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hyz).fderiv
    have hproj (i : Fin 4) : (fun w ↦ y w i) = EuclideanSpace.proj (𝕜 := ℝ) i ∘ y :=
      funext fun w ↦ (PiLp.proj_apply ..).symm
    have h := hyd z
    rw [gaugeAdjoint_def, hproj 0, hproj 1, hyi, hyi] at h
    rw [(L.hasFDerivAt.comp z hyz).fderiv, LinearMap.trace_complex_apply]
    simp [hL] at h ⊢
    linarith
  have hDu (z : ℂ) : fderiv ℝ u z (L (y z)) =
      -(gaugeDirection x u z 0 * y z 0 + gaugeDirection x u z 1 * y z 1) := by
    rw [hL, show ((y z 0 : ℂ) + y z 1 * I) = y z 0 • (1 : ℂ) + y z 1 • I by
      simp [Complex.real_smul], map_add, map_smul, map_smul]
    simp only [smul_eq_mul, gaugeDirection_apply_zero, gaugeDirection_apply_one]
    ring
  have hDuY : Integrable fun z ↦ fderiv ℝ u z ((L ∘ y) z) :=
    ((hi hdu hy₂ 0 0).add (hi hdu hy₂ 1 1)).neg.congr (.of_forall fun z ↦ (hDu z).symm)
  have hug : Integrable fun z ↦ u z * LinearMap.trace ℝ ℂ (fderiv ℝ (L ∘ y) z) :=
    ((hi hdu hy₂ 2 2).add (hi hdu hy₂ 3 3)).neg.congr (.of_forall fun z ↦ by
      simp only [hdiv]; simp; ring)
  have key := (hY.contDiffOn (s := Set.univ)).hasWeakDivergenceOn (μ := volume) (Ω := ⊤)
    |>.integral_apply_eq_neg_integral_mul (s := 2) (s' := 2) (t := 2) (t' := 2)
      hu.contDiffOn.hasWeakFDerivOn_fderiv le_rfl (fun K _ ↦ hu₂.restrict K)
      (fun K hK ↦ (hu.continuous_fderiv one_ne_zero).memLp_restrict_of_isBounded hK.isBounded 2)
      (fun K hK ↦ hY.continuous.memLp_restrict_of_isBounded hK.isBounded 2)
      (fun K hK ↦ by
        simpa only [Function.comp_def, traceCLM_apply] using ((traceCLM ℝ ℂ).continuous.comp
          (hY.continuous_fderiv one_ne_zero)).memLp_restrict_of_isBounded (μ := volume)
            hK.isBounded 2)
      hDuY hug (memLp_one_iff_integrable.1 (hu₂.smul (L.comp_memLp' hy₂)))
  have hpt (z : ℂ) : ⟪gaugeDirection x u z, y z⟫ =
      -fderiv ℝ u z ((L ∘ y) z) - u z * LinearMap.trace ℝ ℂ (fderiv ℝ (L ∘ y) z) := by
    rw [Function.comp_apply, hDu, hdiv]
    simp [PiLp.inner_apply, Fin.sum_univ_four]
    ring
  rw [integral_congr_ae (.of_forall hpt),
    integral_sub (f := fun z ↦ -fderiv ℝ u z ((L ∘ y) z)) hDuY.neg hug, integral_neg, key,
    neg_neg, sub_self]

/-- **Integrating a Green identity of the gauge-fixed operator.** If
`F = G + ∂₁ V₁ + ∂₂ V₂` pointwise, where `V₁ = y₀ η₀ - y₁ η₁ + y₂ η₂ + y₃ η₃` and
`V₂ = y₁ η₀ + y₀ η₁ - y₃ η₂ + y₂ η₃` are the currents of the pointwise Green identity of `L_x`
for `C¹` fields `y`, `η`, one of which is compactly supported, then `∫ F = ∫ G`. When `F` is not
integrable, both integrals are zero. -/
theorem integral_eq_of_eq_add_fderiv_pair_of_hasCompactSupport
    {y η : ℂ → EuclideanSpace ℝ (Fin 4)} {F G : ℂ → ℝ}
    (hy : ContDiff ℝ 1 y) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport y ∨ HasCompactSupport η)
    (hFG : ∀ z, F z = G z +
      fderiv ℝ (fun w ↦ y w 0 * η w 0 - y w 1 * η w 1 + y w 2 * η w 2 + y w 3 * η w 3) z 1 +
      fderiv ℝ (fun w ↦ y w 1 * η w 0 + y w 0 * η w 1 - y w 3 * η w 2 + y w 2 * η w 3) z I) :
    ∫ z, F z ∂μ = ∫ z, G z ∂μ := by
  have hyi (i : Fin 4) : ContDiff ℝ 1 fun w ↦ y w i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hy :)
  have hηi (i : Fin 4) : ContDiff ℝ 1 fun w ↦ η w i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη :)
  set V₁ : ℂ → ℝ := fun w ↦ y w 0 * η w 0 - y w 1 * η w 1 + y w 2 * η w 2 + y w 3 * η w 3
  set V₂ : ℂ → ℝ := fun w ↦ y w 1 * η w 0 + y w 0 * η w 1 - y w 3 * η w 2 + y w 2 * η w 3
  have hV₁ : ContDiff ℝ 1 V₁ := by
    have := hyi; have := hηi
    fun_prop
  have hV₂ : ContDiff ℝ 1 V₂ := by
    have := hyi; have := hηi
    fun_prop
  -- The currents `V₁`, `V₂` are supported in the support of `y` or of `η`.
  obtain ⟨hV₁c, hV₂c⟩ : HasCompactSupport V₁ ∧ HasCompactSupport V₂ := by
    rcases hc with hyc | hηc
    · have hyic (i : Fin 4) : HasCompactSupport fun w ↦ y w i :=
        hyc.comp_left (g := EuclideanSpace.proj (𝕜 := ℝ) i) (map_zero _)
      exact ⟨(((hyic 0).mul_right.sub (hyic 1).mul_right).add (hyic 2).mul_right).add
          (hyic 3).mul_right,
        (((hyic 1).mul_right.add (hyic 0).mul_right).sub (hyic 3).mul_right).add
          (hyic 2).mul_right⟩
    · have hηic (i : Fin 4) : HasCompactSupport fun w ↦ η w i :=
        hηc.comp_left (g := EuclideanSpace.proj (𝕜 := ℝ) i) (map_zero _)
      exact ⟨(((hηic 0).mul_left.sub (hηic 1).mul_left).add (hηic 2).mul_left).add
          (hηic 3).mul_left,
        (((hηic 0).mul_left.add (hηic 1).mul_left).sub (hηic 2).mul_left).add
          (hηic 3).mul_left⟩
  have hint (V : ℂ → ℝ) (hV : ContDiff ℝ 1 V) (hVc : HasCompactSupport V) (v : ℂ) :
      Integrable (fun z ↦ fderiv ℝ V z v) μ :=
    ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hVc.fderiv_apply (𝕜 := ℝ) v)
  simp_rw [hFG]
  by_cases hmain : Integrable G μ
  · rw [integral_add _ (hint V₂ hV₂ hV₂c I), integral_add hmain (hint V₁ hV₁ hV₁c 1),
      integral_fderiv_apply_eq_zero_of_hasCompactSupport hV₁ hV₁c,
      integral_fderiv_apply_eq_zero_of_hasCompactSupport hV₂ hV₂c, add_zero, add_zero]
    exact hmain.add (hint V₁ hV₁ hV₁c 1)
  · rw [integral_undef hmain, integral_undef]
    intro hn
    exact hmain (((hn.sub (hint V₂ hV₂ hV₂c I)).sub (hint V₁ hV₁ hV₁c 1)).congr
      (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply]; ring))

/-- **`L_x*` is the formal adjoint of the gauge-fixed operator**: `∫ ⟪L_x y, η⟫ = ∫ ⟪y, L_x* η⟫`
for a field `x` and `C¹` fields `y`, `η`, one of which is compactly supported. When `x` is not
continuous, both integrals may be zero because `⟪y, L_x* η⟫` is not integrable. -/
theorem integral_inner_gaugeFixedOperator {x y η : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : ContDiff ℝ 1 y) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport y ∨ HasCompactSupport η) :
    ∫ z, ⟪gaugeFixedOperator x y z, η z⟫ ∂μ = ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ ∂μ :=
  integral_eq_of_eq_add_fderiv_pair_of_hasCompactSupport hy hη hc fun z ↦
    inner_gaugeFixedOperator_eq (hy.differentiable one_ne_zero z)
      (hη.differentiable one_ne_zero z)

/-- For a continuous field `x`, the pairing `⟪y, L_x* η⟫` of a continuous field `y` with `L_x*` of
a compactly supported `C¹` field `η` is integrable. -/
theorem integrable_inner_gaugeFixedAdjoint {x y η : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : Continuous x) (hy : Continuous y) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    Integrable (fun z ↦ ⟪y z, gaugeFixedAdjoint x η z⟫) μ :=
  (hy.inner (continuous_gaugeFixedAdjoint hx hη)).integrable_of_hasCompactSupport
    ((hasCompactSupport_gaugeFixedAdjoint (x := x) hηc).mono fun z hz h0 ↦
      hz (by simp only [h0, inner_zero_right]))

/-- If `L_x y = 0`, then `∫ ⟪y, L_x* η⟫ = 0` for `C¹` fields `y`, `η`, one of which is compactly
supported: by `integral_inner_gaugeFixedOperator`, the integral equals `∫ ⟪L_x y, η⟫`. -/
theorem integral_inner_gaugeFixedAdjoint_eq_zero {x y η : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : ContDiff ℝ 1 y) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport y ∨ HasCompactSupport η)
    (hLy : ∀ z, gaugeFixedOperator x y z = 0) :
    ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ ∂μ = 0 := by
  rw [← integral_inner_gaugeFixedOperator hy hη hc]
  simp [hLy]

open scoped ContDiff in
/-- **`C¹` weak solutions are classical.** Let `x` be continuous, `y` a `C¹` field and `g` locally
integrable for an additive Haar measure `μ`. If `∫ ⟪y, L_x* η⟫ = ∫ ⟪g, η⟫` for every smooth
compactly supported test field `η`, then `L_x y = g` almost everywhere. -/
theorem gaugeFixedOperator_ae_eq_of_integral_inner_gaugeFixedAdjoint_eq
    {x y g : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x) (hy : ContDiff ℝ 1 y)
    (hg : LocallyIntegrable g μ)
    (hweak : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ ∂μ = ∫ z, ⟪g z, η z⟫ ∂μ) :
    gaugeFixedOperator x y =ᵐ[μ] g := by
  have hLy : Continuous (gaugeFixedOperator x y) := continuous_gaugeFixedOperator hx hy
  have h := ae_eq_of_forall_integral_inner_eq (Ω := ⊤)
    (hLy.locallyIntegrable.locallyIntegrableOn _) (hg.locallyIntegrableOn _) fun φ ↦ ?_
  · simpa using h
  -- Test the weak equation against `φ`, moving `L_x` onto it by integration by parts.
  simp only [real_inner_comm _ (φ _)]
  rw [integral_inner_gaugeFixedOperator hy (φ.contDiff.of_le (by simp))
    (.inr φ.hasCompactSupport)]
  exact hweak φ φ.contDiff φ.hasCompactSupport

open scoped ContDiff in
/-- **Weak solutions in `C¹` are classical.** Let `x` be a continuous field, `y` a `C¹` field
and `f` a continuous field. Then `y` is a weak solution of `L_x y = f`,
`∫ ⟪y, L_x* η⟫ = ∫ ⟪f, η⟫` for every smooth compactly supported `η`, exactly when
`L_x y = f` everywhere. -/
theorem forall_integral_inner_gaugeFixedAdjoint_eq_iff {x y f : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : Continuous x) (hy : ContDiff ℝ 1 y) (hf : Continuous f) :
    (∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ ∂μ = ∫ z, ⟪f z, η z⟫ ∂μ) ↔
      ∀ z, gaugeFixedOperator x y z = f z := by
  refine ⟨fun hweak ↦ congrFun (((continuous_gaugeFixedOperator hx hy).ae_eq_iff_eq μ hf).1
    (gaugeFixedOperator_ae_eq_of_integral_inner_gaugeFixedAdjoint_eq hx hy hf.locallyIntegrable
      hweak)), fun heq η hη hηc ↦ ?_⟩
  -- Integration by parts moves `L_x*` from the compactly supported test field onto `y`.
  rw [← integral_inner_gaugeFixedOperator hy (hη.of_le (by exact_mod_cast le_top)) (.inr hηc)]
  simp_rw [heq]

end TauCeti.Vortex
