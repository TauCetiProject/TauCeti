/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

/-!
# Weyl's lemma

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and
let `Ω ⊆ E` be open. A function `u` locally integrable on `Ω` is **weakly harmonic** there
(`TauCeti.WeaklyHarmonicOn`) if

`∫ Δφ • u ∂μ = 0` for every test function `φ ∈ 𝓓(Ω)`,

that is, if its distributional Laplacian vanishes on `Ω`. Every harmonic function is weakly
harmonic (`InnerProductSpace.HarmonicOnNhd.weaklyHarmonicOn`). **Weyl's lemma** is
the converse for finite-dimensional real normed coefficient spaces: a weakly harmonic function
agrees almost everywhere on `Ω` with a function harmonic on `Ω`, that is, twice continuously
differentiable with vanishing Laplacian. No differentiability
of `u` is assumed, so a locally integrable distributional solution of `Δu = 0` is, after
modification on a null set, a classical one.

For a function continuous on `Ω` no modification is needed, and harmonicity on `Ω` is equivalent
to weak harmonicity there (`TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn`).

## The argument

Fix a closed ball `closedBall x (3R) ⊆ Ω`, let `f` be `u` cut off to it, and mollify:
`uₙ = ρₙ ⋆ f` with `ρₙ` a normalized smooth bump of radius `rₙ → 0`, `rₙ ≤ R`. Each `uₙ` is
smooth, and on `ball x (2R)` its Laplacian is `∫ Δρₙ(y - t) u(t) dt`, the pairing of `u` with the
Laplacian of the test function `t ↦ ρₙ(y - t)`, so it vanishes: `uₙ` is harmonic there. By the
mean-value property, `uₙ y` is the average of `uₙ` over `ball y R` for `y ∈ ball x R`, so

`|uₙ y - ⨍_{ball y R} f| ≤ ‖uₙ - f‖_{L¹} / μ(ball 0 R)`,

and `uₙ → f` in `L¹` makes the convergence of `uₙ` to `y ↦ ⨍_{ball y R} f` uniform on `ball x R`.
A locally uniform limit of harmonic functions is harmonic, and since also `uₙ → f` almost
everywhere (Lebesgue differentiation), this limit is a harmonic function equal to `u` almost
everywhere on `ball x R`.

For real-valued functions, these local harmonic representatives are glued by the limit of the
ball averages of `u`: near each point, the average of `u` over every small ball about `y` equals
the value at `y` of the
local representative, by its mean-value property. This defines a single function, harmonic on `Ω`
and equal to `u` almost everywhere on `Ω`. For finite-dimensional coefficients, apply the scalar
result to each continuous coordinate functional and reconstruct by a finite sum.

## Main declarations

* `TauCeti.WeaklyHarmonicOn`: weak harmonicity on an open set.
* `TauCeti.WeaklyHarmonicOn.mono`, `TauCeti.WeaklyHarmonicOn.congr_ae`,
  `TauCeti.WeaklyHarmonicOn.add`, …: weak harmonicity is local, depends only on the a.e. class of
  the function on `Ω`, and is closed under the linear operations.
* `TauCeti.weaklyHarmonicOn_iSup_iff`: weak harmonicity is a local property.
* `TauCeti.WeaklyHarmonicOn.clm_comp`: continuous linear maps preserve weak harmonicity.
* `TauCeti.weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq`: two functions with the same
  distributional Laplacian differ by a weakly harmonic function.
* `TauCeti.HasWeakLineDerivOn.weaklyHarmonicOn`,
  `TauCeti.HasWeakFDerivOn.weaklyHarmonicOn`: weak derivatives of weakly harmonic functions
  are weakly harmonic.
* `TauCeti.WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq`: **Weyl's lemma**.
* `TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn`: a continuous function is harmonic on `Ω` if and
  only if it is weakly harmonic there.

## References

* H. Weyl, *The method of orthogonal projection in potential theory*, Duke Math. J. **7** (1940),
  411–444.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.4.1.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Corollary 2.20.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TopologicalSpace
  ContinuousLinearMap
open scoped Distributions Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E} {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {w : E → F}

/-- `WeaklyHarmonicOn μ Ω u` says that `u` is **weakly harmonic** on the open set `Ω`: it is
locally integrable on `Ω` and its distributional Laplacian vanishes there, that is,
`∫ Δφ • u ∂μ = 0` for every test function `φ ∈ 𝓓(Ω)`.

Local integrability is part of the definition because `MeasureTheory.integral` is `0` on a
non-integrable function, so without it the identity would hold for junk reasons. The definition is
meant for complete `F`: if `F` is not complete the integral is always `0`, and every function
locally integrable on `Ω` satisfies it. In the classical case `F` is `ℝ` or `ℂ`. -/
def WeaklyHarmonicOn (μ : Measure E) (Ω : Opens E) (u : E → F) : Prop :=
  LocallyIntegrableOn u Ω μ ∧ ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = 0

/-- The constructor-and-eliminator form of `WeaklyHarmonicOn`. The definition is sealed by the
module system, so downstream modules use this theorem rather than unfolding it. -/
theorem weaklyHarmonicOn_iff :
    WeaklyHarmonicOn μ Ω w ↔
      LocallyIntegrableOn w Ω μ ∧ ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • w x ∂μ = 0 :=
  Iff.rfl

/-- A weakly harmonic function on `Ω` is locally integrable on `Ω`. -/
theorem WeaklyHarmonicOn.locallyIntegrableOn (h : WeaklyHarmonicOn μ Ω w) :
    LocallyIntegrableOn w Ω μ := h.1

/-- The identity defining weak harmonicity: `∫ Δφ • w ∂μ = 0` for every test function on `Ω`. -/
theorem WeaklyHarmonicOn.integral_laplacian_smul_eq_zero (h : WeaklyHarmonicOn μ Ω w)
    (φ : 𝓓(Ω, ℝ)) : ∫ x, Δ (φ : E → ℝ) x • w x ∂μ = 0 := h.2 φ

/-- A weakly harmonic function on `Ω` is weakly harmonic on every smaller open set: weak
harmonicity is a local notion. -/
theorem WeaklyHarmonicOn.mono {Ω' : Opens E} (h : WeaklyHarmonicOn μ Ω w) (hΩ : Ω' ≤ Ω) :
    WeaklyHarmonicOn μ Ω' w :=
  ⟨h.locallyIntegrableOn.mono_set hΩ, fun φ ↦ h.integral_laplacian_smul_eq_zero
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩⟩

/-- The zero function is weakly harmonic, for every `μ`. -/
@[simp]
theorem weaklyHarmonicOn_zero : WeaklyHarmonicOn μ Ω (0 : E → F) :=
  ⟨locallyIntegrableOn_zero, fun _ ↦ by simp⟩

/-- Weak harmonicity is preserved by negation. -/
theorem WeaklyHarmonicOn.neg (h : WeaklyHarmonicOn μ Ω w) : WeaklyHarmonicOn μ Ω (-w) :=
  ⟨h.locallyIntegrableOn.neg, fun φ ↦ by
    simp only [Pi.neg_apply, smul_neg, integral_neg, h.integral_laplacian_smul_eq_zero φ,
      neg_zero]⟩

/-- Weak harmonicity is preserved by multiplication by a real scalar. -/
theorem WeaklyHarmonicOn.const_smul (h : WeaklyHarmonicOn μ Ω w) (c : ℝ) :
    WeaklyHarmonicOn μ Ω (c • w) :=
  ⟨h.locallyIntegrableOn.smul c, fun φ ↦ by
    simp only [Pi.smul_apply, smul_comm _ c, integral_smul, h.integral_laplacian_smul_eq_zero φ,
      smul_zero]⟩

/-- **Weak derivatives of weakly harmonic functions are weakly harmonic.** If `w` is weakly
harmonic on `Ω` and `w'` is a weak derivative of `w` in the direction `v` on `Ω`, then `w'` is
weakly harmonic on `Ω`: the Laplacian commutes with `∂_v` on test functions. -/
theorem HasWeakLineDerivOn.weaklyHarmonicOn {w' : E → F} {v : E}
    (h : HasWeakLineDerivOn μ Ω w w' v) (hw : WeaklyHarmonicOn μ Ω w) :
    WeaklyHarmonicOn μ Ω w' := by
  refine ⟨h.locallyIntegrableOn_deriv, fun φ ↦ ?_⟩
  have h' := h.integral_lineDeriv_smul_eq_neg_integral_smul (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ) φ)
  simp only [TestFunction.laplacianCLM_apply] at h'
  rw [← neg_eq_zero, ← h']
  simp_rw [← TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_laplacianCLM,
    TestFunction.laplacianCLM_apply]
  exact hw.integral_laplacian_smul_eq_zero _

section OpensMeasurable

variable [OpensMeasurableSpace E]

/-- The full weak Fréchet derivative of a weakly harmonic function is weakly harmonic.
Each evaluation is a weak directional derivative, and evaluation commutes with integration. -/
theorem HasWeakFDerivOn.weaklyHarmonicOn {W : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω w W) (hw : WeaklyHarmonicOn μ Ω w) :
    WeaklyHarmonicOn μ Ω W := by
  have := h.completeSpace
  refine ⟨h.locallyIntegrableOn_deriv, fun φ => ?_⟩
  ext v
  rw [ContinuousLinearMap.integral_apply (φ.integrable_laplacian_smul le_top
    h.locallyIntegrableOn_deriv) v]
  exact (h.hasWeakLineDerivOn v).weaklyHarmonicOn hw |>.integral_laplacian_smul_eq_zero φ

omit [OpensMeasurableSpace E] in
/-- Replacing `w` by a function agreeing with it almost everywhere on `Ω` preserves weak
harmonicity: only the restriction of `w` to `Ω` is seen. -/
theorem WeaklyHarmonicOn.congr_ae {w' : E → F} (h : WeaklyHarmonicOn μ Ω w)
    (hw : w =ᵐ[μ.restrict Ω] w') : WeaklyHarmonicOn μ Ω w' := by
  refine ⟨h.locallyIntegrableOn.congr hw, fun φ ↦ ?_⟩
  rw [← h.integral_laplacian_smul_eq_zero φ]
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hw] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · rw [image_eq_zero_of_notMem_tsupport fun h' ↦
      hxΩ (φ.tsupport_subset (tsupport_laplacian_subset _ h'))]
    simp

/-- Weak harmonicity is preserved by addition. -/
theorem WeaklyHarmonicOn.add {w₁ w₂ : E → F} (h₁ : WeaklyHarmonicOn μ Ω w₁)
    (h₂ : WeaklyHarmonicOn μ Ω w₂) : WeaklyHarmonicOn μ Ω (w₁ + w₂) := by
  refine ⟨h₁.locallyIntegrableOn.add h₂.locallyIntegrableOn, fun φ ↦ ?_⟩
  simp only [Pi.add_apply, smul_add]
  rw [integral_add (φ.integrable_laplacian_smul le_top h₁.locallyIntegrableOn)
    (φ.integrable_laplacian_smul le_top h₂.locallyIntegrableOn),
    h₁.integral_laplacian_smul_eq_zero φ, h₂.integral_laplacian_smul_eq_zero φ, add_zero]

/-- Weak harmonicity is preserved by subtraction. -/
theorem WeaklyHarmonicOn.sub {w₁ w₂ : E → F} (h₁ : WeaklyHarmonicOn μ Ω w₁)
    (h₂ : WeaklyHarmonicOn μ Ω w₂) : WeaklyHarmonicOn μ Ω (w₁ - w₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Two functions locally integrable on `Ω` with the same distributional Laplacian on `Ω` differ
by a weakly harmonic function. -/
theorem weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq {w₁ w₂ : E → F}
    (h₁ : LocallyIntegrableOn w₁ Ω μ) (h₂ : LocallyIntegrableOn w₂ Ω μ)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • w₁ x ∂μ = ∫ x, Δ (φ : E → ℝ) x • w₂ x ∂μ) :
    WeaklyHarmonicOn μ Ω (w₁ - w₂) := by
  refine ⟨h₁.sub h₂, fun φ ↦ ?_⟩
  simp only [Pi.sub_apply, smul_sub]
  rw [integral_sub (φ.integrable_laplacian_smul le_top h₁)
    (φ.integrable_laplacian_smul le_top h₂), h φ, sub_self]

/-- **Weak harmonicity is a local property**: a function is weakly harmonic on the union of a
family of open sets exactly when it is weakly harmonic on each of them. -/
theorem weaklyHarmonicOn_iSup_iff {ι : Sort*} (V : ι → Opens E) :
    WeaklyHarmonicOn μ (⨆ i, V i) w ↔ ∀ i, WeaklyHarmonicOn μ (V i) w := by
  refine ⟨fun h i ↦ h.mono (le_iSup V i), fun h ↦ ?_⟩
  have hw : LocallyIntegrableOn w (⨆ i, V i : Opens E) μ :=
    locallyIntegrableOn_of_forall_exists_mem_nhdsWithin fun x hx ↦
      let ⟨i, hi⟩ := Opens.mem_iSup.1 hx
      ⟨V i, mem_nhdsWithin_of_mem_nhds ((V i).isOpen.mem_nhds hi), (h i).locallyIntegrableOn⟩
  -- The distributional Laplacian of `w`.
  let T : 𝓓(⨆ i, V i, ℝ) →L[ℝ] F :=
    (Distribution.ofFun _ w μ ⊤).comp (LineDeriv.laplacianCLM ℝ E 𝓓(⨆ i, V i, ℝ))
  have hT (φ : 𝓓(⨆ i, V i, ℝ)) : T φ = ∫ x, Δ (φ : E → ℝ) x • w x ∂μ :=
    (Distribution.ofFun_apply hw (φ := LineDeriv.laplacianCLM ℝ E 𝓓(⨆ i, V i, ℝ) φ)).trans <| by
      simp only [TestFunction.laplacianCLM_apply]
  have hT0 : AddMonoidHom.ofClass T = 0 :=
    AddMonoidHom.eq_zero_of_locally_vanishing _ fun x hx ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
      exact ⟨V i, (V i).isOpen, hi, fun φ hφ ↦ (hT φ).trans <|
        (h i).integral_laplacian_smul_eq_zero ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩⟩
  exact ⟨hw, fun φ ↦ (hT φ).symm.trans (DFunLike.congr_fun hT0 φ)⟩

/-- A continuous linear map of complete real normed spaces preserves weak harmonicity. -/
theorem WeaklyHarmonicOn.clm_comp [CompleteSpace F] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (h : WeaklyHarmonicOn μ Ω w) (L : F →L[ℝ] G) :
    WeaklyHarmonicOn μ Ω (fun x ↦ L (w x)) := by
  refine ⟨L.locallyIntegrableOn_comp h.locallyIntegrableOn, fun φ ↦ ?_⟩
  simpa only [map_smul, h.integral_laplacian_smul_eq_zero φ, map_zero] using
    L.integral_comp_comm (φ.integrable_laplacian_smul le_top h.locallyIntegrableOn)

end OpensMeasurable

variable [BorelSpace E] [μ.IsAddHaarMeasure]

/-- **A harmonic function is weakly harmonic.** -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.weaklyHarmonicOn
    (h : HarmonicOnNhd w Ω) : WeaklyHarmonicOn μ Ω w :=
  ⟨h.contDiffOn.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet,
    h.integral_laplacian_smul_eq_zero⟩

variable {u : E → ℝ}

/-- The Laplacian of a mollification of `u` vanishes at `y` when `u` is weakly harmonic on `Ω`:
if the closed ball of radius `φ.rOut` about `y` lies in `Ω` and `f` agrees with `u` there, then
`Δ (ρ ⋆ f) y = ∫ Δρ(y - t) f(t) dt` is the pairing of `u` with the Laplacian of the test function
`t ↦ ρ(y - t)` on `Ω`, where `ρ` is the normalized bump `φ.normed μ`. -/
private theorem laplacian_normed_convolution_eq_zero
    (hΔ : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = 0) (φ : ContDiffBump (0 : E))
    {f : E → ℝ} (hf : Integrable f μ) {y : E} (hyΩ : closedBall y φ.rOut ⊆ Ω)
    (hfu : EqOn f u (closedBall y φ.rOut)) :
    Δ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) y = 0 := by
  set ρ : E → ℝ := φ.normed μ with hρ_def
  -- The test function `ψ t = ρ (y - t)`, supported in `closedBall y φ.rOut ⊆ Ω`.
  have hy : ∀ t ∈ tsupport ρ, y - t ∈ Ω := fun t ht ↦ hyΩ <| by
    rw [hρ_def, φ.tsupport_normed_eq, mem_closedBall_zero_iff] at ht
    rwa [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
  -- Move the Laplacian onto the bump, then recognize the pairing of `u` with `Δψ`.
  rw [← convolution_flip, HasCompactSupport.laplacian_convolution_right _ φ.hasCompactSupport_normed
    hf.locallyIntegrable φ.contDiff_normed, convolution_def,
    ← hΔ (reflectTranslateTestFunction ρ y φ.contDiff_normed φ.hasCompactSupport_normed hy)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [flip_apply, lsmul_apply, smul_eq_mul]
  rw [laplacian_reflectTranslateTestFunction]
  by_cases ht : t ∈ closedBall y φ.rOut
  · rw [hfu ht]
  · have hρ0 : Δ ρ (y - t) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h ↦ ht ?_
      have h' := tsupport_laplacian_subset ρ h
      rw [hρ_def, φ.tsupport_normed_eq, mem_closedBall_zero_iff, ← dist_eq_norm] at h'
      exact mem_closedBall'.2 h'
    rw [hρ0, zero_mul, zero_mul]

/-- A mollification of `u` is harmonic on every open set `s` whose points `y` have
`closedBall y φ.rOut ⊆ Ω`, provided the mollified function `f` agrees with `u` on those balls and
`u` is weakly harmonic on `Ω`. -/
private theorem harmonicOnNhd_normed_convolution
    (hΔ : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = 0) (φ : ContDiffBump (0 : E))
    {f : E → ℝ} (hf : Integrable f μ) {s : Set E} (hs : IsOpen s)
    (hsΩ : ∀ y ∈ s, closedBall y φ.rOut ⊆ Ω) (hfu : ∀ y ∈ s, EqOn f u (closedBall y φ.rOut)) :
    HarmonicOnNhd (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) s := fun _ hy ↦
  ⟨(φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hf.locallyIntegrable).contDiffAt,
    eventually_of_mem (hs.mem_nhds hy) fun z hz ↦
      laplacian_normed_convolution_eq_zero hΔ φ hf (hsΩ z hz) (hfu z hz)⟩

/-- The mean-value property turns `L¹` closeness into uniform closeness: if `U` is harmonic near
`closedBall y R`, then `U y` differs from the average of `f` over `ball y R` by at most
`‖U - f‖₁ / μ(ball 0 R)`. -/
private theorem dist_setAverage_ball_le_of_harmonicOnNhd {U f : E → ℝ} {y : E} {R : ℝ}
    (hR : 0 < R) (hU : HarmonicOnNhd U (closedBall y R)) (hf : Integrable f μ)
    (hUf : Integrable (U - f) μ) :
    dist (⨍ z in ball y R, f z ∂μ) (U y) ≤
      (μ.real (ball (0 : E) R))⁻¹ * (eLpNorm (U - f) 1 μ).toReal := by
  have hUi : IntegrableOn U (ball y R) μ :=
    (hU.contDiffOn.continuousOn.integrableOn_compact (isCompact_closedBall y R)).mono_set
      ball_subset_closedBall
  rw [← hU.setAverage_ball_eq (μ := μ) hR, dist_eq_norm, ← average_sub hf.integrableOn hUi,
    setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg),
    Measure.addHaar_real_ball_center]
  gcongr
  calc ‖∫ z in ball y R, f z - U z ∂μ‖ ≤ ∫ z in ball y R, ‖(U - f) z‖ ∂μ :=
        (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (ae_of_all _ fun z ↦ by simp [norm_sub_rev]))
    _ ≤ ∫ z, ‖(U - f) z‖ ∂μ := setIntegral_le_integral hUf.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    _ = (eLpNorm (U - f) 1 μ).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hUf.aestronglyMeasurable]
        exact integral_norm_eq_lintegral_eNorm hUf.aestronglyMeasurable

/-- **Weyl's lemma near a point.** If `u` is weakly harmonic on `Ω` and
`closedBall x (3 * R) ⊆ Ω`, then `u` agrees almost everywhere on `ball x R` with a function
harmonic on `ball x R`. -/
private theorem exists_harmonicOnNhd_ball_ae_eq (hu : LocallyIntegrableOn u Ω μ)
    (hΔ : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = 0) {x : E} {R : ℝ} (hR : 0 < R)
    (hxΩ : closedBall x (3 * R) ⊆ Ω) :
    ∃ h : E → ℝ, HarmonicOnNhd h (ball x R) ∧ u =ᵐ[μ.restrict (ball x R)] h := by
  set K := closedBall x (3 * R)
  set f := K.indicator u
  have hf : Integrable f μ :=
    (hu.integrableOn_compact_subset hxΩ (isCompact_closedBall x _)).integrable_indicator
      measurableSet_closedBall
  set φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hR
  have hφR : ∀ n, (φ n).rOut ≤ R := ContDiffBump.rOut_shrinking_le hR
  have hφ0 : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := ContDiffBump.tendsto_rOut_shrinking hR
  set U : ℕ → E → ℝ := fun n ↦ (φ n).normed μ ⋆[lsmul ℝ ℝ, μ] f
  -- Each mollification is harmonic on `ball x (2R)`, where it only sees `u` on `K ⊆ Ω`.
  have hsub : ∀ n, ∀ y ∈ ball x (2 * R), closedBall y (φ n).rOut ⊆ ball x (3 * R) :=
    fun n y hy z hz ↦ by
      rw [mem_ball] at hy ⊢
      linarith [dist_triangle z y x, mem_closedBall.1 hz, hφR n]
  have hUh : ∀ n, HarmonicOnNhd (U n) (ball x (2 * R)) := fun n ↦
    harmonicOnNhd_normed_convolution hΔ (φ n) hf isOpen_ball
      (fun y hy ↦ (hsub n y hy).trans (ball_subset_closedBall.trans hxΩ))
      fun y hy z hz ↦ indicator_of_mem (ball_subset_closedBall (hsub n y hy hz)) u
  -- The mollifications converge to `f` in `L¹`, hence, by the mean-value property, uniformly on
  -- `ball x R` to the averages `h y` of `f` over the balls `ball y R`.
  set h : E → ℝ := fun y ↦ ⨍ z in ball y R, f z ∂μ
  have hL1 : Tendsto (fun n ↦ (μ.real (ball (0 : E) R))⁻¹ * (eLpNorm (U n - f) 1 μ).toReal)
      atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top hφ0
        (memLp_one_iff_integrable.2 hf))).const_mul (μ.real (ball (0 : E) R))⁻¹
  have hunif : TendstoUniformlyOn U h atTop (ball x R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hL1.eventually (gt_mem_nhds hε)] with n hn y hy
    have hyB : closedBall y R ⊆ ball x (2 * R) := fun z hz ↦ by
      rw [mem_ball] at hy ⊢
      linarith [dist_triangle z y x, mem_closedBall.1 hz]
    exact (dist_setAverage_ball_le_of_harmonicOnNhd hR ((hUh n).mono hyB) hf
      (((φ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hf).sub hf)).trans_lt hn
  refine ⟨h, harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
    (Eventually.of_forall fun n ↦ (hUh n).mono (ball_subset_ball (by linarith)))
    hunif.tendstoLocallyUniformlyOn, ?_⟩
  -- By Lebesgue differentiation, `U n → f` almost everywhere, so `h = f = u` a.e. on `ball x R`.
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := μ) (K := 2) hφ0
    (Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hR n).le)
    hf.locallyIntegrable
  rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [hae] with y hy hyx
  have hyK : y ∈ K := ball_subset_closedBall (ball_subset_ball (by linarith) hyx)
  rw [← indicator_of_mem hyK u]
  exact tendsto_nhds_unique hy (hunif.tendsto_at hyx)

/-- **Weyl's lemma.** Let `u` be weakly harmonic on the open set `Ω`: locally integrable there,
with `∫ Δφ • u ∂μ = 0` for every test function `φ ∈ 𝓓(Ω)`. Then `u` agrees almost everywhere on
`Ω` with a function harmonic on `Ω`. -/
private theorem exists_harmonicOnNhd_ae_eq_real (hw : WeaklyHarmonicOn μ Ω u) :
    ∃ v : E → ℝ, HarmonicOnNhd v Ω ∧ u =ᵐ[μ.restrict Ω] v := by
  obtain ⟨hu, hΔ⟩ := hw
  -- Around each point of `Ω`, a ball on which `u` has a harmonic representative.
  have hloc : ∀ x ∈ (Ω : Set E), ∃ R > 0, ∃ h : E → ℝ,
      HarmonicOnNhd h (ball x R) ∧ u =ᵐ[μ.restrict (ball x R)] h := fun x hx ↦ by
    obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
    exact ⟨r / 3, by positivity,
      exists_harmonicOnNhd_ball_ae_eq hu hΔ (by positivity)
        (by rwa [mul_div_cancel₀ _ three_ne_zero])⟩
  choose! R hR h hh hhu using hloc
  -- The glued function: the limit of the averages of `u` over shrinking balls.
  set v : E → ℝ := fun y ↦ limUnder (𝓝[>] (0 : ℝ)) fun r ↦ ⨍ z in ball y r, u z ∂μ
  -- Near `x`, `v` is the local representative `h x`, by its mean-value property.
  have hv : ∀ x ∈ (Ω : Set E), EqOn v (h x) (ball x (R x / 2)) := by
    intro x hx y hy
    have hlim : Tendsto (fun r ↦ ⨍ z in ball y r, u z ∂μ) (𝓝[>] 0) (𝓝 (h x y)) := by
      refine tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT (half_pos (hR x hx)))
        fun r hr ↦ ?_)
      have hsub : closedBall y r ⊆ ball x (R x) := fun z hz ↦ by
        rw [mem_ball] at hy ⊢
        linarith [dist_triangle z y x, mem_closedBall.1 hz, hr.2]
      dsimp only
      rw [setAverage_congr_fun measurableSet_ball ((ae_restrict_iff' measurableSet_ball).1
        (ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hsub) (hhu x hx))),
        ((hh x hx).mono hsub).setAverage_ball_eq hr.1]
    exact hlim.limUnder_eq
  refine ⟨v, fun x hx ↦ ?_, ?_⟩
  · have hev : v =ᶠ[𝓝 x] h x :=
      eventually_of_mem (ball_mem_nhds x (half_pos (hR x hx))) (hv x hx)
    exact (harmonicAt_congr_nhds hev).2 (hh x hx x (mem_ball_self (hR x hx)))
  · -- `u = v` almost everywhere near each point of `Ω`, hence on `Ω`.
    rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff]
    refine measure_null_of_locally_null _ fun x hx ↦ ?_
    obtain ⟨hxΩ, -⟩ := Classical.not_imp.1 hx
    refine ⟨_ ∩ ball x (R x / 2),
      inter_mem_nhdsWithin _ (ball_mem_nhds x (half_pos (hR x hxΩ))), ?_⟩
    have hx' := (ae_restrict_iff' measurableSet_ball).1 (hhu x hxΩ)
    rw [ae_iff] at hx'
    refine measure_mono_null (fun y ⟨hy, hyB⟩ ↦ ?_) hx'
    obtain ⟨-, hyuv⟩ := Classical.not_imp.1 hy
    refine Classical.not_imp.2 ⟨ball_subset_ball (half_le_self (hR x hxΩ).le) hyB, ?_⟩
    rwa [← hv x hxΩ hyB]

/-- **Weyl's lemma with finite-dimensional coefficients.** A weakly harmonic function with
values in a finite-dimensional real normed space agrees almost everywhere with a function
harmonic on the same open set. No differentiability of the original function is assumed. -/
theorem WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq [FiniteDimensional ℝ F]
    (hw : WeaklyHarmonicOn μ Ω w) :
    ∃ v : E → F, HarmonicOnNhd v Ω ∧ w =ᵐ[μ.restrict Ω] v := by
  classical
  let b := Module.finBasis ℝ F
  have hi : ∀ i, ∃ h : E → ℝ, HarmonicOnNhd h Ω ∧
      (fun x => b.repr (w x) i) =ᵐ[μ.restrict Ω] h := fun i => by
    exact exists_harmonicOnNhd_ae_eq_real
      (hw.clm_comp (b.coord i).toContinuousLinearMap)
  choose h hh hae using hi
  refine ⟨fun x => ∑ i, h i x • b i, HarmonicOnNhd.sum fun i _ =>
    (hh i).comp_CLM (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b i)), ?_⟩
  filter_upwards [ae_all_iff.2 hae] with x hx
  conv_lhs => rw [← b.sum_repr (w x)]
  exact Finset.sum_congr rfl fun i _ => by rw [hx i]

/-- **Weyl's lemma for continuous functions.** A function continuous on the open set `Ω` is
harmonic on `Ω` if and only if it is weakly harmonic there: `∫ Δφ • u ∂μ = 0` for every test
function `φ ∈ 𝓓(Ω)`. -/
theorem harmonicOnNhd_iff_weaklyHarmonicOn [FiniteDimensional ℝ F] (hu : ContinuousOn w Ω) :
    HarmonicOnNhd w Ω ↔ WeaklyHarmonicOn μ Ω w := by
  refine ⟨HarmonicOnNhd.weaklyHarmonicOn, fun hw ↦ ?_⟩
  obtain ⟨v, hv, huv⟩ := hw.exists_harmonicOnNhd_ae_eq
  have heq : EqOn w v Ω :=
    Measure.eqOn_open_of_ae_eq huv Ω.isOpen hu hv.contDiffOn.continuousOn
  exact fun x hx ↦ (harmonicAt_congr_nhds
    (eventually_of_mem (Ω.isOpen.mem_nhds hx) heq)).2 (hv x hx)

end TauCeti
