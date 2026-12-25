/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.TemperedDistribution.ChangeOfVariables
public import TauCeti.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# Tempered distributions under linear changes of variables

Let `e` be a continuous linear automorphism of a finite-dimensional real normed space `E`. A
tempered distribution `T` pulls back along `e` to the tempered distribution

`(e^* T) f = |det e|⁻¹ T (f ∘ e⁻¹)`

(`TemperedDistribution.compCLMOfContinuousLinearEquiv`), the case of a linear map of the pullback
`TemperedDistribution.compCLM` along a change of variables. On the distribution of a Schwartz
function `u` it is the distribution of `u ∘ e`, and on the distribution of an `Lᵖ` function `u` it
is the distribution of the `Lᵖ` function `u ∘ e`, of norm `|det e|^{-1/p} ‖u‖_p`, for every
additive Haar measure.

When `E` is an inner product space, the Fourier transform turns `e` into the adjoint `(e⁻¹)†` of its
inverse acting on the frequencies, `𝓕 (e^* T) = |det e|⁻¹ ((e⁻¹)†)^* (𝓕 T)`, as it does for
functions (`ContinuousLinearEquiv.fourier_comp`). Hence `e^*` carries the Fourier multiplier with
symbol `g ∘ e†` to the one with symbol `g`: `T_g (e^* T) = e^* (T_{g ∘ e†} T)`. For the dilation
`e = c • id`, `e† = e`, so dilating a distribution dilates the symbols of the Fourier multipliers
applied to it; this is how dyadic dilations shift Littlewood–Paley blocks.

When `A` is a linear isometry, `|det A| = 1` and the pullback is
`(A^* T) f = T (f ∘ A⁻¹)`. It then commutes with the Fourier transform, since the Fourier
transform of `u ∘ A` is `𝓕 u ∘ A`. Hence it carries the Fourier multiplier with symbol `g` to the
one with symbol `g ∘ A`, so commutes with every Fourier multiplier whose symbol is invariant under
`A`, in particular with the Bessel potentials `J^s`, whose symbol
`(1 + ‖ξ‖ ^ 2) ^ (s / 2)` only depends on `‖ξ‖`. Since `A` preserves Lebesgue measure, the pullback
of an `Lᵖ` function is the `Lᵖ` function `u ∘ A`, of the same norm. Together these say that `A^*`
preserves every Bessel-potential space `H^{s,p}`; the resulting isometries of `H^{s,p}` are built
in `TauCeti.Analysis.Sobolev.BesselPotential.LinearIsometry`. The main example is the reflection
`x ↦ -x`, which relates the bilinear pairings of Schwartz functions on the Fourier side and on the
space side.

## Main declarations

* `TemperedDistribution.compCLMOfContinuousLinearEquiv e`: the pullback `T ↦ e^* T`, the case
  `TemperedDistribution.compCLM_toEquiv` of `TemperedDistribution.compCLM`, with
  `compCLMOfContinuousLinearEquiv_apply_apply`, its value on Schwartz functions
  `compCLMOfContinuousLinearEquiv_toTemperedDistributionCLM`, and functoriality
  `compCLMOfContinuousLinearEquiv_trans`, `compCLMOfContinuousLinearEquiv_refl` and
  `compCLMOfContinuousLinearEquiv_symm_apply_apply`,
  `compCLMOfContinuousLinearEquiv_apply_symm_apply`, its interaction
  `compCLMOfContinuousLinearEquiv_smulLeftCLM` with multiplication by a function, and the chain
  rule `lineDerivOp_compCLMOfContinuousLinearEquiv`: `∂_v (e^* T) = e^* (∂_{e v} T)`.
* `TemperedDistribution.compCLMOfContinuousLinearEquiv_delta`: `e^* δ_{e x} = |det e|⁻¹ δ_x`.
* `TemperedDistribution.isVanishingOn_compCLMOfContinuousLinearEquiv`: if `T` vanishes on `s`, then
  `e^* T` vanishes on `e⁻¹ s`.
* `exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq`:
  on `Lᵖ`, the pullback is the precomposition `u ↦ u ∘ e`, of norm `|det e|^{-1/p} ‖u‖_p`, which
  is `|c|^{-n/p} ‖u‖_p` for a dilation `e = c • id` in dimension `n`
  (`exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq_of_eq_smul`);
  for a dyadic dilation `e = 2^m • id` the weighted norms satisfy
  `2^{js} ‖u ∘ e‖_p = 2^{m(s - n/p)} (2^{ks} ‖u‖_p)` when `j = k + m`
  (`exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_two_rpow_mul_norm_eq`).
* `TemperedDistribution.fourier_compCLMOfContinuousLinearEquiv_eq_smul` and
  `TemperedDistribution.fourierInv_compCLMOfContinuousLinearEquiv_eq_smul`: the Fourier transform
  and its inverse of `e^* T` are `|det e|⁻¹ ((e⁻¹)†)^*` applied to those of `T`.
* `TemperedDistribution.fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq`:
  `T_g (e^* T) = e^* (T_{g ∘ e†} T)`, and for a dilation `e = c • id`,
  `TemperedDistribution.fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq_of_eq_smul`:
  `T_g (e^* T) = e^* (T_{g (c ·)} T)`.
* `TemperedDistribution.isVanishingOn_fourier_compCLMOfContinuousLinearEquiv_of_eq_smul`: for a
  dilation `e = c • id`, `c > 0`, a spectrum in the closed ball of radius `ρ` becomes one in the
  closed ball of radius `c ρ`.
* `TemperedDistribution.compCLMOfContinuousLinearEquiv_linearIsometryEquiv_apply_apply`: for a
  linear isometry, `(A^* T) f = T (f ∘ A⁻¹)`.
* `TemperedDistribution.fourier_compCLMOfContinuousLinearEquiv` and
  `TemperedDistribution.fourierInv_compCLMOfContinuousLinearEquiv`: the Fourier transform and its
  inverse commute with `A^*`.
* `TemperedDistribution.fourierMultiplierCLM_compCLMOfContinuousLinearEquiv`: `A^*` carries the
  Fourier multiplier with symbol `g` to the one with symbol `g ∘ A`, so it commutes with every
  Fourier multiplier with an `A`-invariant symbol, and in particular
  `TemperedDistribution.besselPotential_compCLMOfContinuousLinearEquiv`: every Bessel potential.
* `compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_compMeasurePreserving`: on `Lᵖ`, the
  pullback is precomposition `Lp.compMeasurePreserving`.
* `TemperedDistribution.MemSobolev.compCLMOfContinuousLinearEquiv`: `A^*` preserves `H^{s,p}`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §7.1 (the Fourier
  transform under linear changes of variables).
-/

public noncomputable section

open MeasureTheory FourierTransform SchwartzMap
open scoped ENNReal LineDeriv

namespace TemperedDistribution

variable {E F : Type*}

section Pullback

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

variable (F) in
/-- The **pullback of a tempered distribution along a linear change of variables**: for a
continuous linear automorphism `e` of `E`, `(e^* T) f = |det e|⁻¹ T (f ∘ e⁻¹)`
(`TemperedDistribution.compCLMOfContinuousLinearEquiv_apply_apply`). On the distribution of a
Schwartz function `u` it gives that of `u ∘ e`
(`TemperedDistribution.compCLMOfContinuousLinearEquiv_toTemperedDistributionCLM`). -/
def compCLMOfContinuousLinearEquiv (e : E ≃L[ℝ] E) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  compCLM F e.toEquiv
    (by rw [ContinuousLinearEquiv.coe_toEquiv]; exact e.hasTemperateGrowth)
    (by rw [ContinuousLinearEquiv.coe_toEquiv_symm]; exact e.symm.hasTemperateGrowth)

omit [FiniteDimensional ℝ E] in
/-- The pullback `TemperedDistribution.compCLM` along the equivalence underlying `e` is
`TemperedDistribution.compCLMOfContinuousLinearEquiv e`. -/
theorem compCLM_toEquiv (e : E ≃L[ℝ] E) (hΦ : (e.toEquiv : E → E).HasTemperateGrowth)
    (hΨ : (e.toEquiv.symm : E → E).HasTemperateGrowth) :
    compCLM F e.toEquiv hΦ hΨ = compCLMOfContinuousLinearEquiv F e := by
  rw [compCLMOfContinuousLinearEquiv]

/-- The pullback `e^* T` pairs a Schwartz function `f` with `T` through
`|det e|⁻¹ T (f ∘ e⁻¹)`. -/
theorem compCLMOfContinuousLinearEquiv_apply_apply (e : E ≃L[ℝ] E) (T : 𝓢'(E, F))
    (f : 𝓢(E, ℂ)) :
    compCLMOfContinuousLinearEquiv F e T f =
      ((|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ) •
        T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f) := by
  rw [compCLMOfContinuousLinearEquiv, compCLM_apply_apply, ← map_smul]
  congr 1
  ext y
  have hd : fderiv ℝ (e.toEquiv.symm : E → E) y = (e.symm : E →L[ℝ] E) := by
    rw [ContinuousLinearEquiv.coe_toEquiv_symm]
    exact e.symm.fderiv
  have hdet : LinearMap.det ((e.symm : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (LinearMap.det (e : E →ₗ[ℝ] E))⁻¹ :=
    LinearEquiv.det_coe_symm (e : E ≃ₗ[ℝ] E)
  rw [SchwartzMap.pushforwardCLM_apply, hd, ContinuousLinearMap.det, hdet, abs_inv]
  simp

/-- Pulling back along a composite of linear changes of variables is the composite of the
pullbacks. -/
theorem compCLMOfContinuousLinearEquiv_trans (e₁ e₂ : E ≃L[ℝ] E) (T : 𝓢'(E, F)) :
    compCLMOfContinuousLinearEquiv F (e₁.trans e₂) T =
      compCLMOfContinuousLinearEquiv F e₁ (compCLMOfContinuousLinearEquiv F e₂ T) := by
  have h : (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := by
    ext x
    simp only [Equiv.trans_apply, ContinuousLinearEquiv.coe_toEquiv,
      ContinuousLinearEquiv.trans_apply]
  simp only [compCLMOfContinuousLinearEquiv, h]
  rw [← ContinuousLinearMap.comp_apply, ← compCLM_trans]

/-- The pullback along the identity is the identity. -/
@[simp]
theorem compCLMOfContinuousLinearEquiv_refl (T : 𝓢'(E, F)) :
    compCLMOfContinuousLinearEquiv F (ContinuousLinearEquiv.refl ℝ E) T = T := by
  have h : (ContinuousLinearEquiv.refl ℝ E).toEquiv = Equiv.refl E := by
    ext x
    simp only [ContinuousLinearEquiv.coe_toEquiv, ContinuousLinearEquiv.coe_refl', id_eq,
      Equiv.refl_apply]
  simp only [compCLMOfContinuousLinearEquiv, h, compCLM_refl, ContinuousLinearMap.id_apply]

/-- Pulling back along `e` and then along `e⁻¹` gives back the original distribution. -/
@[simp]
theorem compCLMOfContinuousLinearEquiv_symm_apply_apply (e : E ≃L[ℝ] E) (T : 𝓢'(E, F)) :
    compCLMOfContinuousLinearEquiv F e.symm (compCLMOfContinuousLinearEquiv F e T) = T := by
  simp only [compCLMOfContinuousLinearEquiv, ContinuousLinearEquiv.toLinearEquiv_symm,
    LinearEquiv.toEquiv_symm]
  exact compCLM_symm_compCLM _ _ _ T

/-- Pulling back along `e⁻¹` and then along `e` gives back the original distribution. -/
@[simp]
theorem compCLMOfContinuousLinearEquiv_apply_symm_apply (e : E ≃L[ℝ] E) (T : 𝓢'(E, F)) :
    compCLMOfContinuousLinearEquiv F e (compCLMOfContinuousLinearEquiv F e.symm T) = T := by
  simp only [compCLMOfContinuousLinearEquiv, ContinuousLinearEquiv.toLinearEquiv_symm,
    LinearEquiv.toEquiv_symm]
  exact compCLM_compCLM_symm _ _ _ T

/-- The pullback of `g T` along `e` is `(g ∘ e) e^* T`. If `g` does not have temperate growth,
then neither does `g ∘ e`, and both sides are the junk value `0`. -/
theorem compCLMOfContinuousLinearEquiv_smulLeftCLM (e : E ≃L[ℝ] E) {g : E → ℂ}
    (T : 𝓢'(E, F)) :
    compCLMOfContinuousLinearEquiv F e (smulLeftCLM F g T) =
      smulLeftCLM F (g ∘ e) (compCLMOfContinuousLinearEquiv F e T) := by
  rw [compCLMOfContinuousLinearEquiv, compCLM_smulLeftCLM, ContinuousLinearEquiv.coe_toEquiv]

/-- The point mass at `e x` pulls back along `e` to `|det e|⁻¹` times the point mass at `x`, the
linear case of `TemperedDistribution.compCLM_delta`. -/
theorem compCLMOfContinuousLinearEquiv_delta (e : E ≃L[ℝ] E) (x : E) :
    compCLMOfContinuousLinearEquiv ℂ e (delta (e x)) =
      ((|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ) • delta x := by
  rw [compCLMOfContinuousLinearEquiv, ← ContinuousLinearEquiv.coe_toEquiv, compCLM_delta,
    ContinuousLinearEquiv.coe_toEquiv, e.fderiv, ContinuousLinearMap.det]
  -- The linear map underlying `e` as a continuous linear map is the one underlying `e`.
  rfl

/-- **The chain rule for a linear change of variables.** The derivative of `e^* T` in the
direction `v` is the pullback of the derivative of `T` in the direction `e v`:
`∂_v (T ∘ e) = (∂_{e v} T) ∘ e`. -/
theorem lineDerivOp_compCLMOfContinuousLinearEquiv (e : E ≃L[ℝ] E) (T : 𝓢'(E, F)) (v : E) :
    ∂_{v} (compCLMOfContinuousLinearEquiv F e T) =
      compCLMOfContinuousLinearEquiv F e (∂_{e v} T) := by
  ext f
  rw [lineDerivOp_apply_apply, compCLMOfContinuousLinearEquiv_apply_apply,
    compCLMOfContinuousLinearEquiv_apply_apply, lineDerivOp_apply_apply, map_neg,
    SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, e.symm_apply_apply]

open Distribution in
/-- **Vanishing sets under a linear change of variables.** If `T` vanishes on `s`, then its
pullback `e^* T` vanishes on the preimage `e⁻¹ s`. -/
theorem isVanishingOn_compCLMOfContinuousLinearEquiv (e : E ≃L[ℝ] E) {T : 𝓢'(E, F)}
    {s : Set E} (hT : IsVanishingOn T s) :
    IsVanishingOn (compCLMOfContinuousLinearEquiv F e T) (e ⁻¹' s) := fun f hf ↦ by
  rw [compCLMOfContinuousLinearEquiv_apply_apply, hT, smul_zero]
  -- `f ∘ e⁻¹` is supported in `e (tsupport f) ⊆ s`.
  have h : tsupport (f ∘ e.symm) = e.symm ⁻¹' tsupport f :=
    tsupport_comp_eq_preimage f e.symm.toHomeomorph
  intro x hx
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, h] at hx
  simpa using hf hx

end Pullback

section Embedding

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The pullback of the distribution of a Schwartz function `u` is the distribution of `u ∘ e`,
for every additive Haar measure. -/
@[simp]
theorem compCLMOfContinuousLinearEquiv_toTemperedDistributionCLM (μ : Measure E)
    [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] E) (u : 𝓢(E, F)) :
    compCLMOfContinuousLinearEquiv F e (toTemperedDistributionCLM E F μ u) =
      toTemperedDistributionCLM E F μ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e u) := by
  rw [compCLMOfContinuousLinearEquiv, compCLM_toTemperedDistributionCLM]
  refine congrArg _ (SchwartzMap.ext fun x ↦ ?_)
  rw [SchwartzMap.compCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    ContinuousLinearEquiv.coe_toEquiv]

open scoped ENNReal in
/-- **The pullback on `Lᵖ`.** For every additive Haar measure `μ`, the pullback along a continuous
linear automorphism `e` of the distribution of `u ∈ Lᵖ(μ)` is the distribution of `u ∘ e ∈ Lᵖ(μ)`,
of norm `‖u ∘ e‖_p = |det e|^{-1/p} ‖u‖_p`. -/
theorem exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq
    [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] E) (u : Lp F p μ) :
    ∃ v : Lp F p μ, compCLMOfContinuousLinearEquiv F e (u : 𝓢'(E, F)) = v ∧ v =ᵐ[μ] u ∘ e ∧
      ‖v‖ = |LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ ^ p.toReal⁻¹ * ‖u‖ := by
  have hdet : 0 < |LinearMap.det (e : E →ₗ[ℝ] E)| :=
    abs_pos.2 (e : E ≃ₗ[ℝ] E).isUnit_det'.ne_zero
  obtain ⟨v, hv, hae, -⟩ := exists_compCLM_toTemperedDistribution_eq_and_norm_le μ (φ := e.toEquiv)
    (by rw [ContinuousLinearEquiv.coe_toEquiv]; exact e.hasTemperateGrowth)
    (by rw [ContinuousLinearEquiv.coe_toEquiv_symm]; exact e.symm.hasTemperateGrowth) hdet
    (fun x ↦ by rw [ContinuousLinearEquiv.coe_toEquiv, e.fderiv]; exact le_rfl) u
  rw [ContinuousLinearEquiv.coe_toEquiv] at hae
  refine ⟨v, hv, hae, ?_⟩
  rw [Lp.norm_def, eLpNorm_congr_ae hae, Measure.eLpNorm_comp_continuousLinearEquiv,
    ENNReal.toReal_mul, ← Lp.norm_def]
  simp [← ENNReal.toReal_rpow]

open scoped ENNReal in
/-- **The pullback on `Lᵖ` along a dilation.** If `e` is the dilation `x ↦ c x`, the pullback of
the distribution of `u ∈ Lᵖ(μ)` is the distribution of `u ∘ e ∈ Lᵖ(μ)`, of norm
`‖u ∘ e‖_p = |c|^{-n/p} ‖u‖_p`, where `n` is the dimension of `E`. -/
theorem exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq_of_eq_smul
    [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Measure E) [μ.IsAddHaarMeasure]
    {e : E ≃L[ℝ] E} {c : ℝ} (he : ∀ x, e x = c • x) (u : Lp F p μ) :
    ∃ v : Lp F p μ, compCLMOfContinuousLinearEquiv F e (u : 𝓢'(E, F)) = v ∧ v =ᵐ[μ] u ∘ e ∧
      ‖v‖ = |c| ^ (-(Module.finrank ℝ E / p.toReal)) * ‖u‖ := by
  obtain ⟨v, hv, hae, hnorm⟩ :=
    exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq μ e u
  refine ⟨v, hv, hae, ?_⟩
  have he' : (e : E →ₗ[ℝ] E) = c • LinearMap.id := LinearMap.ext fun x ↦ by simp [he]
  have hdet : |LinearMap.det (e : E →ₗ[ℝ] E)| = |c| ^ (Module.finrank ℝ E : ℝ) := by
    simp [he', LinearMap.det_smul]
  -- `(|c|^n)⁻¹ ^ p⁻¹ = |c| ^ (n * (-1) * p⁻¹)`; the exponents agree.
  rw [hnorm, hdet, ← Real.rpow_neg_one, ← Real.rpow_mul (abs_nonneg c),
    ← Real.rpow_mul (abs_nonneg c)]
  congr 2
  ring

open scoped ENNReal in
/-- **Weighted `Lᵖ` norms under a dyadic dilation.** If `e` is the dilation `x ↦ 2^m x`, the
pullback of the distribution of `u ∈ Lᵖ(μ)` is the distribution of some `v ∈ Lᵖ(μ)` with
`2^{js} ‖v‖_p = 2^{m(s - n/p)} (2^{ks} ‖u‖_p)` whenever `j = k + m`, where `n` is the dimension of
`E`: the factor `2^{-mn/p}` of the change of variables combines with the shift of the weight. -/
theorem exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_two_rpow_mul_norm_eq
    [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Measure E) [μ.IsAddHaarMeasure]
    {e : E ≃L[ℝ] E} {m : ℤ} (he : ∀ x, e x = (2 : ℝ) ^ m • x) {s j k : ℝ} (hjk : j = k + m)
    (u : Lp F p μ) :
    ∃ v : Lp F p μ, compCLMOfContinuousLinearEquiv F e (u : 𝓢'(E, F)) = v ∧
      2 ^ (s * j) * ‖v‖ =
        2 ^ (m * (s - Module.finrank ℝ E / p.toReal)) * (2 ^ (s * k) * ‖u‖) := by
  obtain ⟨v, hv, -, hnorm⟩ :=
    exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq_of_eq_smul μ he u
  refine ⟨v, hv, ?_⟩
  -- The `Lᵖ` norm is multiplied by `(2^m)^{-n/p} = 2^{-mn/p}`; both sides are one power of `2`.
  rw [hnorm, abs_of_pos (zpow_pos two_pos m), ← Real.rpow_intCast_mul zero_le_two, ← mul_assoc,
    ← mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  congr 2
  rw [hjk]
  ring

end Embedding

/-! ### The Fourier transform under linear changes of variables -/

section Fourier

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section TVS

variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The common step of `fourier_compCLMOfContinuousLinearEquiv_eq_smul` and
`fourierInv_compCLMOfContinuousLinearEquiv_eq_smul`: if `Φ` is the transpose of a map `φ` of test
functions with the change of variables law `φ (f ∘ A) = |det A|⁻¹ • φ f ∘ (A⁻¹)†`, then
`Φ (e^* T) = |det e|⁻¹ • ((e⁻¹)†)^* (Φ T)`. -/
private theorem compCLMOfContinuousLinearEquiv_eq_smul_of_comp {Φ : 𝓢'(E, F) → 𝓢'(E, F)}
    {φ : 𝓢(E, ℂ) → 𝓢(E, ℂ)} (hΦ : ∀ T f, Φ T f = T (φ f))
    (hφ : ∀ (A : E ≃L[ℝ] E) (f : 𝓢(E, ℂ)) (y : E),
      φ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f) y =
        |LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ •
          φ f (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y))
    (e : E ≃L[ℝ] E) (T : 𝓢'(E, F)) :
    Φ (compCLMOfContinuousLinearEquiv F e T) =
      ((|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ) •
        compCLMOfContinuousLinearEquiv F e.symm.adjointEquiv (Φ T) := by
  set e' := e.symm.adjointEquiv
  have hne : LinearMap.det (e' : E →ₗ[ℝ] E) ≠ 0 := (e' : E ≃ₗ[ℝ] E).isUnit_det'.ne_zero
  -- On test functions: `φ (f ∘ e'⁻¹) = |det e'| • φ f ∘ e⁻¹`, since `(e'⁻¹)⁻¹† = e'† = e⁻¹`.
  have hf (f : 𝓢(E, ℂ)) : φ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e'.symm f) =
      ((|LinearMap.det (e' : E →ₗ[ℝ] E)| : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm (φ f) := by
    ext ξ
    have hadj : ContinuousLinearMap.adjoint (e' : E →L[ℝ] E) ξ = e.symm ξ := by
      simp [e', ContinuousLinearEquiv.coe_adjointEquiv]
    simp [hφ, hadj, LinearEquiv.det_coe_symm, Complex.coe_smul]
  ext f
  rw [hΦ, compCLMOfContinuousLinearEquiv_apply_apply, smul_apply,
    compCLMOfContinuousLinearEquiv_apply_apply, hΦ, hf, map_smul, smul_smul, smul_smul]
  congr 1
  simp [hne]

/-- **The Fourier transform under a linear change of variables.** The pullback along a continuous
linear automorphism `e` acts on the frequencies by the adjoint of `e⁻¹`:
`𝓕 (e^* T) = |det e|⁻¹ • ((e⁻¹)†)^* (𝓕 T)`. On a Schwartz function this is
`ContinuousLinearEquiv.fourier_comp`. For a linear isometry `(e⁻¹)† = e` and `|det e| = 1`, which
is `TemperedDistribution.fourier_compCLMOfContinuousLinearEquiv`. -/
theorem fourier_compCLMOfContinuousLinearEquiv_eq_smul (e : E ≃L[ℝ] E) (T : 𝓢'(E, F)) :
    𝓕 (compCLMOfContinuousLinearEquiv F e T) =
      ((|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ) •
        compCLMOfContinuousLinearEquiv F e.symm.adjointEquiv (𝓕 T) :=
  compCLMOfContinuousLinearEquiv_eq_smul_of_comp fourier_apply
    (fun A f y ↦ by simp [SchwartzMap.fourier_coe, ContinuousLinearEquiv.fourier_comp]) e T

/-- **The inverse Fourier transform under a linear change of variables**:
`𝓕⁻ (e^* T) = |det e|⁻¹ • ((e⁻¹)†)^* (𝓕⁻ T)`. On a Schwartz function this is
`ContinuousLinearEquiv.fourierInv_comp`. -/
theorem fourierInv_compCLMOfContinuousLinearEquiv_eq_smul (e : E ≃L[ℝ] E) (T : 𝓢'(E, F)) :
    𝓕⁻ (compCLMOfContinuousLinearEquiv F e T) =
      ((|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ) •
        compCLMOfContinuousLinearEquiv F e.symm.adjointEquiv (𝓕⁻ T) :=
  compCLMOfContinuousLinearEquiv_eq_smul_of_comp fourierInv_apply
    (fun A f y ↦ by simp [SchwartzMap.fourierInv_coe, ContinuousLinearEquiv.fourierInv_comp]) e T

end TVS

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Fourier multipliers under a linear change of variables.** The pullback along a continuous
linear automorphism `e` carries the Fourier multiplier with symbol `g ∘ e†` to the one with symbol
`g`: `T_g (e^* T) = e^* (T_{g ∘ e†} T)`. For a dilation `e = c • id` this says that dilating
the variable by `c` dilates the symbol by `c`. For a linear isometry `e† = e⁻¹`, which is
`TemperedDistribution.fourierMultiplierCLM_compCLMOfContinuousLinearEquiv`. -/
theorem fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq (e : E ≃L[ℝ] E) (g : E → ℂ)
    (T : 𝓢'(E, F)) :
    fourierMultiplierCLM F g (compCLMOfContinuousLinearEquiv F e T) =
      compCLMOfContinuousLinearEquiv F e (fourierMultiplierCLM F (g ∘ e.adjointEquiv) T) := by
  set e' := e.symm.adjointEquiv
  -- `e†` and `e'` are inverse to each other, and `(e'⁻¹)† = e†† = e`.
  have hcomp : (g ∘ e.adjointEquiv) ∘ e' = g := funext fun x ↦ by
    simpa [e'] using congrArg g (e.symm.adjoint_symm_adjoint_apply x)
  have hsymm : e'.symm.adjointEquiv = e := by
    ext x
    simp [e', ContinuousLinearEquiv.adjointEquiv_symm, ContinuousLinearEquiv.coe_adjointEquiv]
  have hdet : |LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ * |LinearMap.det (e' : E →ₗ[ℝ] E)|⁻¹ = 1 := by
    have he : LinearMap.det (e.symm : E →ₗ[ℝ] E) = (LinearMap.det (e : E →ₗ[ℝ] E))⁻¹ :=
      LinearEquiv.det_coe_symm (e : E ≃ₗ[ℝ] E)
    have hne : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 := (e : E ≃ₗ[ℝ] E).isUnit_det'.ne_zero
    rw [ContinuousLinearEquiv.det_adjointEquiv, star_trivial, he]
    simp [hne]
  have hsmul (S : 𝓢'(E, F)) : smulLeftCLM F g (compCLMOfContinuousLinearEquiv F e' S) =
      compCLMOfContinuousLinearEquiv F e' (smulLeftCLM F (g ∘ e.adjointEquiv) S) := by
    rw [compCLMOfContinuousLinearEquiv_smulLeftCLM, hcomp]
  rw [fourierMultiplierCLM_apply, fourierMultiplierCLM_apply,
    fourier_compCLMOfContinuousLinearEquiv_eq_smul, map_smul, hsmul, fourierInv_smul,
    fourierInv_compCLMOfContinuousLinearEquiv_eq_smul, hsymm, smul_smul, ← Complex.ofReal_mul,
    hdet]
  simp

/-- **Fourier multipliers under a dilation.** If `e` is the dilation `x ↦ c x`, then
`T_g (e^* T) = e^* (T_{g (c ·)} T)`: dilating the variable by `c` dilates the symbol by `c`, since
`e† = e`. -/
theorem fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq_of_eq_smul {e : E ≃L[ℝ] E}
    {c : ℝ} (he : ∀ x, e x = c • x) (g : E → ℂ) (T : 𝓢'(E, F)) :
    fourierMultiplierCLM F g (compCLMOfContinuousLinearEquiv F e T) =
      compCLMOfContinuousLinearEquiv F e (fourierMultiplierCLM F (fun ξ ↦ g (c • ξ)) T) := by
  have hadj : g ∘ e.adjointEquiv = fun ξ ↦ g (c • ξ) := funext fun ξ ↦ by
    simp [ContinuousLinearEquiv.adjointEquiv_apply_of_eq_smul he]
  rw [fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq, hadj]

open Distribution in
/-- **The spectrum of a dilate.** If `e` is the dilation `x ↦ c x` with `c > 0` and the Fourier
transform of `T` vanishes outside the closed ball of radius `ρ`, then the Fourier transform of the
dilate `e^* T` vanishes outside the closed ball of radius `c ρ`. -/
theorem isVanishingOn_fourier_compCLMOfContinuousLinearEquiv_of_eq_smul {e : E ≃L[ℝ] E} {c : ℝ}
    (he : ∀ x, e x = c • x) (hc : 0 < c) {T : 𝓢'(E, F)} {ρ : ℝ}
    (hT : IsVanishingOn (𝓕 T : 𝓢'(E, F)) (Metric.closedBall 0 ρ)ᶜ) :
    IsVanishingOn (𝓕 (compCLMOfContinuousLinearEquiv F e T) : 𝓢'(E, F))
      (Metric.closedBall 0 (c * ρ))ᶜ := by
  -- `𝓕 (e^* T)` is a multiple of the pullback of `𝓕 T` along `(e⁻¹)† = c⁻¹ • id`.
  have hadj (ξ : E) : e.symm.adjointEquiv ξ = c⁻¹ • ξ := by
    simpa using e.symm.adjointEquiv_apply_of_eq_smul (c := c⁻¹) (fun x ↦ by
      rw [ContinuousLinearEquiv.symm_apply_eq, he, smul_inv_smul₀ hc.ne']) ξ
  have hsub : (Metric.closedBall (0 : E) (c * ρ))ᶜ ⊆
      e.symm.adjointEquiv ⁻¹' (Metric.closedBall 0 ρ)ᶜ := fun ξ hξ ↦ by
    simp only [Set.mem_compl_iff, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      not_le, hadj, norm_smul, norm_inv, Real.norm_of_nonneg hc.le] at hξ ⊢
    rwa [lt_inv_mul_iff₀ hc]
  intro f hf
  rw [fourier_compCLMOfContinuousLinearEquiv_eq_smul, smul_apply,
    isVanishingOn_compCLMOfContinuousLinearEquiv _ hT f (hf.trans hsub), smul_zero]

end Fourier

/-! ### Linear isometries -/

section LinearIsometry

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section TVS

variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

/-- The pullback along a linear isometry `A` is `(A^* T) f = T (f ∘ A⁻¹)`: the Jacobian factor is
`|det A|⁻¹ = 1`. -/
@[simp]
theorem compCLMOfContinuousLinearEquiv_linearIsometryEquiv_apply_apply (A : E ≃ₗᵢ[ℝ] E)
    (T : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv T f =
      T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm.toContinuousLinearEquiv f) := by
  have hdet : |LinearMap.det (A.toContinuousLinearEquiv : E →ₗ[ℝ] E)| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det]
    exact A.toLinearIsometry.normDet_eq_one
  rw [compCLMOfContinuousLinearEquiv_apply_apply, hdet, inv_one, Complex.ofReal_one, one_smul,
    LinearIsometryEquiv.toContinuousLinearEquiv_symm]

variable [MeasurableSpace E] [BorelSpace E]

/-- The Fourier transform commutes with the pullback along a linear isometry:
`𝓕 (A^* T) = A^* (𝓕 T)`. -/
theorem fourier_compCLMOfContinuousLinearEquiv (A : E ≃ₗᵢ[ℝ] E) (T : 𝓢'(E, F)) :
    𝓕 (compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv T) =
      compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv (𝓕 T) := by
  ext f
  simp only [fourier_apply, compCLMOfContinuousLinearEquiv_linearIsometryEquiv_apply_apply,
    SchwartzMap.fourier_compCLMOfContinuousLinearEquiv]

/-- The inverse Fourier transform commutes with the pullback along a linear isometry:
`𝓕⁻ (A^* T) = A^* (𝓕⁻ T)`. -/
theorem fourierInv_compCLMOfContinuousLinearEquiv (A : E ≃ₗᵢ[ℝ] E) (T : 𝓢'(E, F)) :
    𝓕⁻ (compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv T) =
      compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv (𝓕⁻ T) := by
  ext f
  simp only [fourierInv_apply, compCLMOfContinuousLinearEquiv_linearIsometryEquiv_apply_apply,
    SchwartzMap.fourierInv_compCLMOfContinuousLinearEquiv]

end TVS

variable [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The pullback along a linear isometry `A` intertwines Fourier multipliers, carrying the
symbol `g` to `g ∘ A`: `T_{g ∘ A} (A^* T) = A^* (T_g T)`. In particular a Fourier multiplier whose
symbol is invariant under `A` commutes with `A^*`. -/
theorem fourierMultiplierCLM_compCLMOfContinuousLinearEquiv (A : E ≃ₗᵢ[ℝ] E) (g : E → ℂ)
    (T : 𝓢'(E, F)) :
    fourierMultiplierCLM F (g ∘ A) (compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv T) =
      compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv (fourierMultiplierCLM F g T) := by
  rw [fourierMultiplierCLM_apply, fourierMultiplierCLM_apply,
    fourier_compCLMOfContinuousLinearEquiv, ← LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← compCLMOfContinuousLinearEquiv_smulLeftCLM, fourierInv_compCLMOfContinuousLinearEquiv]

/-- The Bessel potential `J^s` commutes with the pullback along a linear isometry. -/
theorem besselPotential_compCLMOfContinuousLinearEquiv (A : E ≃ₗᵢ[ℝ] E) (s : ℝ) (T : 𝓢'(E, F)) :
    besselPotential E F s (compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv T) =
      compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv (besselPotential E F s T) := by
  have h := fourierMultiplierCLM_compCLMOfContinuousLinearEquiv A
    (fun x ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) T
  rw [besselPotential]
  rwa [show (fun x ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) ∘ A =
    fun x ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) from funext fun x ↦ by simp] at h

variable [CompleteSpace F]

/-- On the distribution of an `Lᵖ` function `u`, the pullback along a linear isometry `A` is the
distribution of the `Lᵖ` function `u ∘ A`. -/
theorem compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_compMeasurePreserving
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : E ≃ₗᵢ[ℝ] E) (u : Lp F p (volume : Measure E)) :
    compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv (u : 𝓢'(E, F)) =
      (Lp.compMeasurePreserving A A.measurePreserving u : 𝓢'(E, F)) := by
  rw [compCLMOfContinuousLinearEquiv]
  exact compCLM_toTemperedDistribution_eq_compMeasurePreserving volume _ _ A.measurePreserving u

/-- The pullback along a linear isometry preserves the Bessel-potential space `H^{s,p}`. -/
theorem MemSobolev.compCLMOfContinuousLinearEquiv {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : 𝓢'(E, F)} (hT : MemSobolev s p T) (A : E ≃ₗᵢ[ℝ] E) :
    MemSobolev s p (compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv T) := by
  obtain ⟨u, hu⟩ := hT
  exact ⟨Lp.compMeasurePreserving A A.measurePreserving u, by
    rw [besselPotential_compCLMOfContinuousLinearEquiv, hu,
      compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_compMeasurePreserving]⟩

end LinearIsometry

end TemperedDistribution
