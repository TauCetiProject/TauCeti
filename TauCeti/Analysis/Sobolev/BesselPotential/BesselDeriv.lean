/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Fourier.RieszDerivative.L2
public import TauCeti.Analysis.Sobolev.BesselPotential.ComplexOrder

/-!
# Bessel derivatives of Schwartz functions

The order-`s` Bessel derivative `SchwartzMap.besselDeriv s` is the Fourier multiplier with symbol
`⟨ξ⟩ ^ s = (1 + ‖ξ‖ ^ 2) ^ (s / 2)` on Schwartz space. It is the real-order case of the
complex-order Bessel potential `SchwartzMap.besselPotentialCLM`, the simp normal form of
`SchwartzMap.besselPotentialCLM (s : ℂ)` (`SchwartzMap.besselPotentialCLM_ofReal_eq_besselDeriv`).
It is therefore Mathlib's Bessel potential `TemperedDistribution.besselPotential` restricted to
Schwartz functions (`SchwartzMap.toTemperedDistributionCLM_besselDeriv`), so with
Mathlib's normalization of the Fourier transform it is `(1 - (2π)⁻² Δ) ^ (s / 2)`, not
`(1 - Δ) ^ (s / 2)`. Unlike the Riesz derivative `SchwartzMap.rieszDeriv`, whose symbol
`(2π‖ξ‖) ^ s` is singular at the origin, the Bessel derivative maps Schwartz space to itself at
every real order, and the `H^{s,p}` norm of a Schwartz function `f` is the `Lᵖ` norm of `J^s f`.

## Main declarations

* `SchwartzMap.besselDeriv`: the Bessel derivative `J^s` as a continuous linear map of
  Schwartz space.
* `SchwartzMap.fourier_besselDeriv_apply`: on the Fourier side, `J^s` is multiplication by
  `⟨ξ⟩ ^ s`.
* `SchwartzMap.besselPotentialCLM_ofReal_eq_besselDeriv`: the complex-order Bessel potential at the
  real order `s` is `J^s`.
* `SchwartzMap.toTemperedDistributionCLM_besselDeriv`: `J^s` is Mathlib's
  `TemperedDistribution.besselPotential` on Schwartz functions.
* `SchwartzMap.besselDeriv_zero`, `SchwartzMap.besselDeriv_besselDeriv`: `J⁰ = 1` and
  `J^s J^t = J^{s + t}`; `SchwartzMap.besselPotentialCLM_besselDeriv_apply` and
  `SchwartzMap.besselDeriv_besselPotentialCLM_apply` compose `J^s` with complex orders.
* `SchwartzMap.norm_toBesselPotentialSpaceCLM_besselDeriv`: `‖J^s u‖_{H^r} = ‖u‖_{H^{r + s}}`.
* `SchwartzMap.besselDeriv_two`: `J² = 1 - (2π)⁻² Δ`.
* `SchwartzMap.besselDeriv_fourierMultiplierCLM`, `SchwartzMap.besselDeriv_compSubConstCLM`,
  `SchwartzMap.besselDeriv_compCLMOfContinuousLinearEquiv`: `J^s` commutes with every Fourier
  multiplier, with translations and with linear isometries.
* `SchwartzMap.eLpNorm_besselDeriv_two`: Plancherel, `‖J^s f‖₂ = ‖⟨ξ⟩ ^ s 𝓕 f‖₂`.
* `SchwartzMap.eLpNorm_rieszDeriv_two_le`: for `s ≥ 0`, `‖D^s f‖₂ ≤ (2π) ^ s ‖J^s f‖₂`, because
  `(2π‖ξ‖) ^ s ≤ (2π) ^ s ⟨ξ⟩ ^ s`.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §3
  (the Bessel potentials).
-/

public section

open FourierTransform MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap Laplacian LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace SchwartzMap

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The **Bessel derivative** `J^s` of order `s` on Schwartz functions: the complex-order Bessel
potential `SchwartzMap.besselPotentialCLM` at the real order `s`, i.e. the Fourier multiplier with
symbol `⟨ξ⟩ ^ s = (1 + ‖ξ‖ ^ 2) ^ (s / 2)`. It is `(1 - (2π)⁻² Δ) ^ (s / 2)`, Mathlib's Bessel
potential `TemperedDistribution.besselPotential` restricted to Schwartz space. -/
noncomputable def besselDeriv (s : ℝ) : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  besselPotentialCLM (s : ℂ)

/-- At a real order `s`, the complex-order Bessel potential is the Bessel derivative. This is the
simp normal form of the real-order Bessel potential. -/
@[simp]
theorem besselPotentialCLM_ofReal_eq_besselDeriv (s : ℝ) :
    besselPotentialCLM (E := E) (F := F) (s : ℂ) = besselDeriv s :=
  (rfl)

/-- The Bessel derivative is the Fourier multiplier with symbol `(1 + ‖ξ‖ ^ 2) ^ (s / 2)`. -/
theorem besselDeriv_eq_fourierMultiplierCLM (s : ℝ) :
    besselDeriv (E := E) (F := F) s =
      fourierMultiplierCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
  besselPotentialCLM_ofReal s

/-- **The Bessel derivative on the Fourier side**:
`𝓕 (J^s f) ξ = (1 + ‖ξ‖ ^ 2) ^ (s / 2) • 𝓕 f ξ`. -/
@[simp]
theorem fourier_besselDeriv_apply (s : ℝ) (f : 𝓢(E, F)) (ξ : E) :
    𝓕 (besselDeriv s f) ξ = (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 f ξ := by
  rw [besselDeriv_eq_fourierMultiplierCLM]
  exact fourier_fourierMultiplierCLM_apply (by fun_prop) f ξ

/-- Bessel derivatives commute with the Laplacian: `J^s (Δ f) = Δ (J^s f)`. -/
theorem besselDeriv_laplacian (s : ℝ) (f : 𝓢(E, F)) :
    besselDeriv s (Δ f) = Δ (besselDeriv s f) := by
  rw [besselDeriv_eq_fourierMultiplierCLM]
  exact fourierMultiplierCLM_laplacian _ f

/-- **Bessel derivatives commute with linear isometries**: for a linear isometric equivalence `A`,
`J^s (f ∘ A) = (J^s f) ∘ A`. In particular `J^s` commutes with rotations. -/
@[simp]
theorem besselDeriv_compCLMOfContinuousLinearEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (A : W ≃ₗᵢ[ℝ] E) (s : ℝ) (f : 𝓢(E, F)) :
    besselDeriv s (compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv f) =
      compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv (besselDeriv s f) := by
  simp only [besselDeriv_eq_fourierMultiplierCLM]
  have h := fourierMultiplierCLM_compCLMOfContinuousLinearEquiv A
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f
  have hA : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) ∘ A =
      fun ξ : W ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := by
    ext ξ
    simp
  rwa [hA] at h

variable [CompleteSpace F]

/-- The Bessel derivative of order zero is the identity. -/
@[simp]
theorem besselDeriv_zero : besselDeriv (E := E) (F := F) 0 = ContinuousLinearMap.id ℂ _ := by
  rw [besselDeriv, Complex.ofReal_zero, besselPotentialCLM_zero]

/-- **Bessel derivatives compose by adding their orders**: `J^s (J^t f) = J^{s + t} f`, at all
real orders. -/
@[simp]
theorem besselDeriv_besselDeriv (s t : ℝ) (f : 𝓢(E, F)) :
    besselDeriv s (besselDeriv t f) = besselDeriv (s + t) f := by
  simp only [besselDeriv, besselPotentialCLM_besselPotentialCLM_apply, Complex.ofReal_add, add_comm]

/-- A Bessel potential of complex order `w` after a Bessel derivative adds the orders:
`J^w (J^t f) = J^{t + w} f`. -/
@[simp]
theorem besselPotentialCLM_besselDeriv_apply (w : ℂ) (t : ℝ) (f : 𝓢(E, F)) :
    besselPotentialCLM w (besselDeriv t f) = besselPotentialCLM (t + w) f :=
  besselPotentialCLM_besselPotentialCLM_apply (t : ℂ) w f

/-- A Bessel derivative after a Bessel potential of complex order `z` adds the orders:
`J^s (J^z f) = J^{z + s} f`. -/
@[simp]
theorem besselDeriv_besselPotentialCLM_apply (s : ℝ) (z : ℂ) (f : 𝓢(E, F)) :
    besselDeriv s (besselPotentialCLM z f) = besselPotentialCLM (z + s) f :=
  besselPotentialCLM_besselPotentialCLM_apply z (s : ℂ) f

/-- The Bessel derivative of a Schwartz function is Mathlib's Bessel potential
`TemperedDistribution.besselPotential E F s` of the corresponding tempered distribution. -/
theorem toTemperedDistributionCLM_besselDeriv (s : ℝ) (u : 𝓢(E, F)) :
    (besselDeriv s u : 𝓢'(E, F)) = besselPotential E F s (u : 𝓢'(E, F)) :=
  toTemperedDistributionCLM_besselPotentialCLM_ofReal s u

/-- The `Lᵖ` part of a Schwartz function in `H^{r,p}` is its Bessel derivative of order `r`. -/
theorem toLp_toBesselPotentialSpaceCLM_eq_besselDeriv (r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢(E, F)) :
    (toBesselPotentialSpaceCLM r p u).toLp = (besselDeriv r u).toLp p :=
  toLp_toBesselPotentialSpaceCLM_eq_besselPotentialCLM r p u

/-- Bessel derivatives compose by adding their orders: `J^s ∘ J^t = J^{s + t}`. -/
theorem besselDeriv_comp_besselDeriv (s t : ℝ) :
    besselDeriv (E := E) (F := F) s ∘L besselDeriv t = besselDeriv (s + t) := by
  ext1 f
  exact besselDeriv_besselDeriv s t f

/-- The Bessel derivative of order two is the differential operator `1 - (2π)⁻² Δ`. -/
theorem besselDeriv_two (f : 𝓢(E, F)) :
    besselDeriv 2 f = f - ((2 * Real.pi) ^ 2)⁻¹ • Δ f := by
  rw [← fourierMultiplierCLM_one_add_norm_sq, besselDeriv_eq_fourierMultiplierCLM]
  norm_num

/-- **Bessel derivatives commute with Fourier multipliers**: `J^s (T_g f) = T_g (J^s f)` for every
symbol `g` of temperate growth. -/
theorem besselDeriv_fourierMultiplierCLM {g : E → ℂ} (hg : g.HasTemperateGrowth) (s : ℝ)
    (f : 𝓢(E, F)) :
    besselDeriv s (fourierMultiplierCLM F g f) = fourierMultiplierCLM F g (besselDeriv s f) := by
  have hs : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [besselDeriv_eq_fourierMultiplierCLM, fourierMultiplierCLM_fourierMultiplierCLM_apply hs hg,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hg hs, mul_comm]

/-- Bessel derivatives commute with directional derivatives: `J^s (∂_m f) = ∂_m (J^s f)`. -/
theorem besselDeriv_lineDerivOp (s : ℝ) (m : E) (f : 𝓢(E, F)) :
    besselDeriv s (∂_{m} f) = ∂_{m} (besselDeriv s f) := by
  have hm : (inner ℝ · m : E → ℝ).HasTemperateGrowth := by fun_prop
  simp only [lineDeriv_eq_fourierMultiplierCLM, map_smul, ← fourierMultiplierCLM_ofReal ℂ hm]
  rw [besselDeriv_fourierMultiplierCLM (by fun_prop)]

/-- **Bessel derivatives commute with translations**: `J^s (f (· - a)) = (J^s f) (· - a)`. -/
@[simp]
theorem besselDeriv_compSubConstCLM (s : ℝ) (f : 𝓢(E, F)) (a : E) :
    besselDeriv s (f.compSubConstCLM ℂ a) = (besselDeriv s f).compSubConstCLM ℂ a := by
  rw [besselDeriv_eq_fourierMultiplierCLM]
  exact fourierMultiplierCLM_compSubConstCLM (by fun_prop) f a

end NormedSpace

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The `H^r` norm of `J^s u` is the `H^{r + s}` norm of `u`. -/
@[simp]
theorem norm_toBesselPotentialSpaceCLM_besselDeriv (r s : ℝ) (u : 𝓢(E, F)) :
    ‖toBesselPotentialSpaceCLM r 2 (besselDeriv s u)‖ =
      ‖toBesselPotentialSpaceCLM (r + s) 2 u‖ := by
  rw [besselDeriv, norm_toBesselPotentialSpaceCLM_besselPotentialCLM, Complex.ofReal_re]

/-- **Plancherel's theorem for Bessel derivatives**: `‖J^s f‖₂ = ‖⟨ξ⟩ ^ s 𝓕 f‖₂`. -/
theorem eLpNorm_besselDeriv_two (s : ℝ) (f : 𝓢(E, F)) :
    eLpNorm (besselDeriv s f) 2 volume =
      eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 f ξ) 2 volume := by
  have hw : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have h := norm_toBesselPotentialSpaceCLM s f
  rw [← BesselPotentialSpace.norm_toLp_eq, toLp_toBesselPotentialSpaceCLM_eq_besselDeriv,
    norm_toLp, ENNReal.toReal_eq_toReal_iff'
    ((besselDeriv s f).eLpNorm_lt_top 2 volume).ne] at h
  · exact h
  · rw [← eLpNorm_congr_ae (.of_forall (smulLeftCLM_apply_apply hw (𝓕 f)))]
    exact (eLpNorm_lt_top _ 2 volume).ne

end InnerProductSpace

/-- **The Riesz derivative is bounded by the Bessel derivative in `L²`**: for `s ≥ 0`,
`‖D^s f‖₂ ≤ (2π) ^ s ‖J^s f‖₂`. -/
theorem eLpNorm_rieszDeriv_two_le (f : 𝓢(E, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    eLpNorm (f.rieszDeriv s) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ s) * eLpNorm (besselDeriv s f) 2 volume := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have hs' : -(Module.finrank ℝ E : ℝ) / 2 < s := by
    have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    linarith
  have h : besselPotential E ℂ s ((f.toLp 2 : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      (((besselDeriv s f).toLp 2 : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
      toTemperedDistributionCLM_besselDeriv]
  have hle := (f.isRieszDerivOf_toLp hs').eNorm_le_of_besselPotential_eq hs.le h
  rw [Lp.eNorm_toLp, Lp.eNorm_def] at hle
  refine hle.trans_eq ?_
  rw [eLpNorm_congr_ae ((besselDeriv s f).coeFn_toLp two_ne_zero volume)]

end SchwartzMap
