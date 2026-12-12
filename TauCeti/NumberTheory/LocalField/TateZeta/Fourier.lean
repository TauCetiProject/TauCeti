/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.SelfDualMeasure
public import TauCeti.NumberTheory.LocalField.TateZeta.Normalized
import TauCeti.NumberTheory.LocalField.AddChar.Fourier

/-!
# The Fourier transform of an eigendistribution

Let `K` be a nonarchimedean local field with normalized absolute value `|·|`, `ψ` a nontrivial
continuous additive character of `K` and `𝓕 f (y) = ∫ ψ (-(x y)) f x dx` the Fourier transform of
`S(K) = C_c^∞(K, ℂ)` for the self-dual measure of `ψ` (`AddChar.fourierCompactlySupported`). The
**Fourier transform of a distribution** `T` is `T̂ = T ∘ 𝓕`, that is `T̂ f = T (𝓕 f)`; it is the
dual map `(AddChar.fourierCompactlySupported ψ hψ h1).dualMap T`.

Dilating a test function by `a ∈ Kˣ` dilates its transform by `a⁻¹` and multiplies it by `|a|`:
`𝓕 (f (a⁻¹ ·)) = |a| (𝓕 f) (a ·)` (`AddChar.fourierCompactlySupported_compactlySupportedRep`).
Consequently, for a quasi-character `ω` and `ω₁ = |·|`, the transform of an `ω`-eigendistribution
is an `ω⁻¹ ω₁`-eigendistribution, and conversely
(`TauCeti.TateZeta.dualMap_fourierCompactlySupported_mem_eigendistributions_iff`): the Fourier
transform is a linear isomorphism `S′(ω) ≃ S′(ω⁻¹ ω₁)`
(`TauCeti.TateZeta.fourierEigendistributions`). As `ω ↦ ω⁻¹ ω₁` is an involution, applying it
twice returns to `S′(ω)`, where Fourier inversion `𝓕 (𝓕 f) = f (-·)` makes the double transform
the scalar `ω(-1)`.

In particular the transform of Kudla's normalized zeta distribution `z₀(1 - s, ω⁻¹)` lies in
`S′(ω ω_s)`, the space containing `z₀(s, ω)`
(`dualMap_fourierCompactlySupported_normalizedZetaFunctional_mem_eigendistributions` below).
Where `S′(ω ω_s)` is a line (local uniqueness), this makes `z₀(1 - s, ω⁻¹) ∘ 𝓕` a multiple
`ε(s, ω, ψ) z₀(s, ω)` of `z₀(s, ω)`, which is Kudla's definition of the local epsilon factor. The
transform of `δ₀` is the self-dual Haar measure `μ_ψ`, an `ω₁`-eigendistribution, and
conversely `∫ 𝓕 f dμ_ψ = f(0)`.

## Main results

* `AddChar.fourierCompactlySupported_compactlySupportedRep`: `𝓕 (f (a⁻¹ ·)) = |a| (𝓕 f) (a ·)`.
* `AddChar.fourierCompactlySupported_fourierCompactlySupported`: `𝓕 (𝓕 f) = f (-·)` on `S(K)`.
* `TauCeti.TateZeta.dualMap_fourierCompactlySupported_mem_eigendistributions_iff`:
  `T̂ ∈ S′(ω⁻¹ ω₁) ↔ T ∈ S′(ω)`.
* `TauCeti.TateZeta.fourierEigendistributions`: the isomorphism `S′(ω) ≃ S′(ω⁻¹ ω₁)`.
* `TauCeti.TateZeta.dualMap_fourierCompactlySupported_dualMap_of_mem_eigendistributions`:
  `T̂̂ = ω(-1) T` for `T ∈ S′(ω)`.
* `dualMap_fourierCompactlySupported_normalizedZetaFunctional_mem_eigendistributions`, in
  `TauCeti.TateZeta`: `z₀(1 - s, ω⁻¹) ∘ 𝓕 ∈ S′(ω ω_s)`.
* `TauCeti.TateZeta.dualMap_fourierCompactlySupported_evalₗ_zero_apply`,
  `TauCeti.TateZeta.dualMap_fourierCompactlySupported_evalₗ_zero_mem_eigendistributions`: `δ̂₀`
  is the self-dual Haar measure, an `ω₁`-eigendistribution; conversely the Haar measure of `𝓕 f`
  is `f(0)` (`AddChar.integral_fourierCompactlySupported`).

## References

* S. S. Kudla, *Tate's thesis*, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, the Fourier transform of eigendistributions leading to (3.23).
-/

public section

noncomputable section

open MeasureTheory LocallyConstant Representation

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {ψ : AddChar K Circle}

namespace AddChar

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Dilation law for the Fourier transform on `S(K)`.** Translating a test function by a unit,
`f ↦ f (a⁻¹ ·)`, multiplies its Fourier transform by `|a|` and translates it by `a⁻¹`:
`𝓕 (f (a⁻¹ ·)) = |a| (𝓕 f) (a ·)`. -/
theorem fourierCompactlySupported_compactlySupportedRep (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (a : Kˣ) (f : compactlySupported ℂ K E) :
    fourierCompactlySupported ψ hψ h1 (compactlySupportedRep ℂ Kˣ K E a f) =
      ((normalizedAbsoluteValue K (a : K) : ℝ) : ℂ) •
        compactlySupportedRep ℂ Kˣ K E a⁻¹ (fourierCompactlySupported ψ hψ h1 f) := by
  refine compactlySupported.ext fun y ↦ ?_
  have h := fourierIntegral_comp_smul_of_isNonarchimedeanLocalField ψ ψ.selfDualMeasure
    (LinearMap.mul K K) (f : LocallyConstant K E) a⁻¹ y
  simp only [Module.finrank_self, pow_one, Units.val_inv_eq_inv_val, map_inv₀, NNRat.cast_inv,
    inv_inv] at h
  have hf : ⇑(compactlySupportedRep ℂ Kˣ K E a f : LocallyConstant K E) =
      fun v ↦ (f : LocallyConstant K E) (a⁻¹ • v) :=
    funext (compactlySupportedRep_apply_coe a f)
  rw [coe_fourierCompactlySupported_apply, Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply,
    compactlySupportedRep_apply_coe, coe_fourierCompactlySupported_apply, hf, inv_inv,
    Fourier.fourierIntegral_eq_vectorFourierIntegral,
    Fourier.fourierIntegral_eq_vectorFourierIntegral, h, Complex.coe_smul]

/-- **Fourier inversion on `S(K)`**: `𝓕 (𝓕 f) = f (-·)`, the translate of `f` by the unit `-1`. -/
theorem fourierCompactlySupported_fourierCompactlySupported (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (f : compactlySupported ℂ K E) :
    fourierCompactlySupported ψ hψ h1 (fourierCompactlySupported ψ hψ h1 f) =
      compactlySupportedRep ℂ Kˣ K E (-1) f := by
  refine compactlySupported.ext fun x ↦ ?_
  rw [coe_fourierCompactlySupported_apply, coe_fourierCompactlySupported_apply,
    fourierIntegral_fourierIntegral_selfDualMeasure (f := ⇑(f : LocallyConstant K E)) hψ h1
      (f : LocallyConstant K E).isLocallyConstant (mem_compactlySupported.1 f.property),
    compactlySupportedRep_apply_coe]
  simp

end AddChar

namespace TauCeti.TateZeta

open AddChar

variable (hψ : Continuous ψ) (h1 : ψ ≠ 1)

omit [MeasurableSpace K] [BorelSpace K] in
/-- `ω₁(a) = |a|`. -/
private theorem coe_normalizedAbsCpowCharacter_one_apply (a : Kˣ) :
    (normalizedAbsCpowCharacter K 1 a : ℂ) = ((normalizedAbsoluteValue K (a : K) : ℝ) : ℂ) := by
  rw [coe_normalizedAbsCpowCharacter_apply, Complex.cpow_one]

/-- The transform of `T` on a translate: `T̂ (h (a⁻¹ ·)) = |a| T ((𝓕 h) (a ·))`. -/
private theorem dualMap_fourierCompactlySupported_compactlySupportedRep
    (T : Module.Dual ℂ (compactlySupported ℂ K ℂ)) (a : Kˣ) (h : compactlySupported ℂ K ℂ) :
    (fourierCompactlySupported ψ hψ h1).dualMap T (compactlySupportedRep ℂ Kˣ K ℂ a h) =
      (normalizedAbsCpowCharacter K 1 a : ℂ) *
        T (compactlySupportedRep ℂ Kˣ K ℂ a⁻¹ (fourierCompactlySupported ψ hψ h1 h)) := by
  rw [LinearEquiv.dualMap_apply, fourierCompactlySupported_compactlySupportedRep, map_smul,
    smul_eq_mul, coe_normalizedAbsCpowCharacter_one_apply]

/-- **The Fourier transform of an eigendistribution.** For a quasi-character `ω` and `ω₁ = |·|`,
the Fourier transform `T̂ = T ∘ 𝓕` of a distribution `T` on `S(K)` is an
`ω⁻¹ ω₁`-eigendistribution exactly when `T` is an `ω`-eigendistribution. -/
theorem dualMap_fourierCompactlySupported_mem_eigendistributions_iff {ω : Kˣ →* ℂˣ}
    {T : Module.Dual ℂ (compactlySupported ℂ K ℂ)} :
    (fourierCompactlySupported ψ hψ h1).dualMap T ∈
        eigendistributions (ω⁻¹ * (normalizedAbsCpowCharacter K 1 : Kˣ →* ℂˣ)) ↔
      T ∈ eigendistributions ω := by
  simp only [mem_eigendistributions_iff]
  simp only [dualMap_fourierCompactlySupported_compactlySupportedRep]
  simp only [LinearEquiv.dualMap_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
    MonoidHom.coe_ofClass, Units.val_mul, Units.val_inv_eq_inv_val]
  refine ⟨fun hT a g ↦ ?_, fun hT a h ↦ ?_⟩
  · -- Write `g = 𝓕 h` and use the eigenproperty of `T̂` at `a⁻¹`.
    obtain ⟨h, rfl⟩ := (fourierCompactlySupported ψ hψ h1).surjective g
    have := hT a⁻¹ h
    simp only [inv_inv, map_inv, Units.val_inv_eq_inv_val] at this
    rw [mul_comm (ω a : ℂ), mul_assoc] at this
    exact mul_left_cancel₀ (inv_ne_zero (normalizedAbsCpowCharacter K 1 a).ne_zero) this
  · rw [hT, map_inv, Units.val_inv_eq_inv_val]
    ring

/-- **The Fourier transform `S′(ω) ≃ S′(ω⁻¹ ω₁)`**, `T ↦ T ∘ 𝓕`, for a quasi-character `ω` and
`ω₁ = |·|`. -/
def fourierEigendistributions (ω : Kˣ →* ℂˣ) :
    eigendistributions ω ≃ₗ[ℂ]
      eigendistributions (ω⁻¹ * (normalizedAbsCpowCharacter K 1 : Kˣ →* ℂˣ)) :=
  (fourierCompactlySupported ψ hψ h1).dualMap.ofSubmodules _ _ <| by
    ext T
    refine ⟨?_, fun hT ↦ ⟨(fourierCompactlySupported ψ hψ h1).dualMap.symm T, ?_,
      LinearEquiv.apply_symm_apply _ _⟩⟩
    · rintro ⟨T, hT, rfl⟩
      exact (dualMap_fourierCompactlySupported_mem_eigendistributions_iff hψ h1).2 hT
    · exact (dualMap_fourierCompactlySupported_mem_eigendistributions_iff hψ h1).1
        (by rwa [LinearEquiv.apply_symm_apply])

/-- `TauCeti.TateZeta.fourierEigendistributions` sends `T` to `T ∘ 𝓕`. -/
@[simp]
theorem coe_fourierEigendistributions_apply (ω : Kˣ →* ℂˣ) (T : eigendistributions ω) :
    (fourierEigendistributions hψ h1 ω T : Module.Dual ℂ (compactlySupported ℂ K ℂ)) =
      (fourierCompactlySupported ψ hψ h1).dualMap T :=
  (rfl)

/-- **The double transform of an eigendistribution.** For `T ∈ S′(ω)`, Fourier inversion
`𝓕 (𝓕 f) = f (-·)` gives `T̂̂ = ω(-1) T`. -/
theorem dualMap_fourierCompactlySupported_dualMap_of_mem_eigendistributions {ω : Kˣ →* ℂˣ}
    {T : Module.Dual ℂ (compactlySupported ℂ K ℂ)} (hT : T ∈ eigendistributions ω) :
    (fourierCompactlySupported ψ hψ h1).dualMap ((fourierCompactlySupported ψ hψ h1).dualMap T) =
      (ω (-1) : ℂ) • T := by
  ext f
  rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply,
    fourierCompactlySupported_fourierCompactlySupported, mem_eigendistributions_iff.1 hT,
    LinearMap.smul_apply, smul_eq_mul]

/-- **The transform of `z₀(1 - s, ω⁻¹)`.** The Fourier transform of Kudla's normalized zeta
distribution `z₀(1 - s, ω⁻¹)` is an `ω ω_s`-eigendistribution, as is `z₀(s, ω)`. -/
theorem dualMap_fourierCompactlySupported_normalizedZetaFunctional_mem_eigendistributions
    (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) (s : ℂ) :
    (fourierCompactlySupported ψ hψ h1).dualMap (normalizedZetaFunctional ν ω⁻¹ (1 - s)) ∈
      eigendistributions ((ω * normalizedAbsCpowCharacter K s : Kˣ →ₜ* ℂˣ) : Kˣ →* ℂˣ) := by
  have h := (dualMap_fourierCompactlySupported_mem_eigendistributions_iff hψ h1).2
    (normalizedZetaFunctional_mem_eigendistributions ν (1 - s) ω⁻¹)
  -- `ω₁ = ω_{1 - s} ω_s`, so `(ω⁻¹ ω_{1 - s})⁻¹ ω₁ = ω ω_s`.
  rw [← sub_add_cancel 1 s, normalizedAbsCpowCharacter_add, add_sub_cancel_right] at h
  convert h using 2
  ext x
  simp only [MonoidHom.coe_ofClass, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_apply,
    _root_.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
  rw [mul_assoc, inv_mul_cancel_left₀ (Units.ne_zero _)]

/-- **The transform of `δ₀` is the self-dual Haar measure**: `δ̂₀ f = 𝓕 f (0) = ∫ f dμ_ψ`. -/
theorem dualMap_fourierCompactlySupported_evalₗ_zero_apply (f : compactlySupported ℂ K ℂ) :
    (fourierCompactlySupported ψ hψ h1).dualMap (compactlySupported.evalₗ ℂ ℂ (0 : K)) f =
      ∫ x, (f : LocallyConstant K ℂ) x ∂ψ.selfDualMeasure := by
  simp [Fourier.fourierIntegral_def]

/-- **The transform of `δ₀` is an `ω₁`-eigendistribution**, `ω₁ = |·|`: the self-dual Haar
measure scales by `|a|` under `x ↦ a x`. -/
theorem dualMap_fourierCompactlySupported_evalₗ_zero_mem_eigendistributions :
    (fourierCompactlySupported ψ hψ h1).dualMap (compactlySupported.evalₗ ℂ ℂ (0 : K)) ∈
      eigendistributions (normalizedAbsCpowCharacter K 1 : Kˣ →* ℂˣ) := by
  convert (dualMap_fourierCompactlySupported_mem_eigendistributions_iff hψ h1).2
    (evalₗ_zero_mem_eigendistributions_one (G₀ := K)) using 2
  exact MonoidHom.ext fun x ↦ by simp

end TauCeti.TateZeta
