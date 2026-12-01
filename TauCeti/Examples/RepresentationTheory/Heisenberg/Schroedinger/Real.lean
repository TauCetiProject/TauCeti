/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Lp

/-!
# The real Schrödinger model on `L²(ℝ)` and the Gaussian

Checks on the Schrödinger representation `LinearMap.schroedingerLp` of the real Heisenberg group
on `L²(ℝ)`, for the pairing `B u y = u y` and the character `ψ t = exp (2π i t)`, so that
`ρψ(t, (x, y)) φ (u) = ψ (t + u y + x y / 2) φ (u + x)`, applied to the Gaussian
`G u = exp (-π u²)`.

* The central element `(t, 0, 0)` acts by the scalar `ψ t`.
* Translation `(0, (x, 0))` takes `G` to `u ↦ exp (-π (u + x)²)`, with the same `L²` norm.
* Changing a representative on a null set does not change the `L²` vector.
* Translation by one takes `G` to `u ↦ exp (-π (u + 1)²)`, which is not `G`: an identity operator
  fails this check.
* Modulation `(0, (0, 1))` takes `G` to `u ↦ ψ u exp (-π u²)`, with the positive sign in the
  character.
-/

public section

noncomputable section

open MeasureTheory Multiplicative Real
open scoped ENNReal

attribute [local instance] TauCeti.trivialMulDistribMulAction

namespace TauCeti.SchroedingerRealExamples

/-- The character `ψ t = exp (2π i t)` of `ℝ`, with values in `ℂ`. -/
def ψ : AddChar ℝ ℂ :=
  Circle.coeHom.compAddChar Real.fourierChar

/-- `ψ` is the Fourier character `𝐞` of Mathlib, viewed in `ℂ`. -/
theorem ψ_apply' (t : ℝ) : ψ t = (Real.fourierChar t : ℂ) :=
  (rfl)

/-- `ψ t = exp (2π i t)`. -/
theorem ψ_apply (t : ℝ) : ψ t = Complex.exp (2 * π * t * Complex.I) := by
  rw [ψ_apply', Real.fourierChar_apply]
  push_cast
  ring_nf

/-- `ψ` is unitary. -/
theorem norm_ψ (t : ℝ) : ‖ψ t‖ = 1 := by
  rw [ψ_apply', Circle.norm_coe]

/-- `ψ` is continuous. -/
theorem continuous_ψ : Continuous ψ := by
  rw [ψ, MonoidHom.coe_compAddChar]
  exact continuous_subtypeVal.comp Real.continuous_fourierChar

/-- The pairing `B u y = u y` on `ℝ × ℝ`. -/
abbrev B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ

/-- The modulations `u ↦ ψ (u y)` are measurable. -/
theorem aestronglyMeasurable_modulation (y : ℝ) :
    AEStronglyMeasurable (fun u ↦ ψ (B u y)) volume := by
  simp only [B, LinearMap.mul_apply']
  exact (continuous_ψ.comp (continuous_id.mul continuous_const)).aestronglyMeasurable

/-- The real Heisenberg group, in the half-form convention. -/
abbrev H := (⅟(2 : ℝ) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension

/-- The Schrödinger representation on `L²(ℝ)`. -/
abbrev ρ := B.schroedingerLp ψ ℂ volume 2 norm_ψ aestronglyMeasurable_modulation

/-- The Gaussian `exp (-π u²)` lies in `L²(ℝ)`. -/
theorem memLp_gaussian (x : ℝ) :
    MemLp (fun u : ℝ ↦ (Real.exp (-π * (u + x) ^ 2) : ℂ)) 2 volume := by
  have hc : Continuous fun u : ℝ ↦ (Real.exp (-π * (u + x) ^ 2) : ℂ) := by fun_prop
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
  have := (integrable_exp_neg_mul_sq (b := 2 * π) (by positivity)).comp_add_right x
  refine this.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_exp, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The class of `u ↦ exp (-π (u + x)²)` in `L²(ℝ)`. -/
abbrev gaussian (x : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_gaussian x).toLp _

/-- The centre `(t, 0, 0)` acts by the scalar `ψ t`. -/
example (t : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ρ (FactorSet.inl _ (ofAdd t) : H) f = ψ t • f := by
  simp [ρ]

/-- Translation `(0, (x, 0))` takes the Gaussian to `u ↦ exp (-π (u + x)²)`. -/
theorem ρ_translation_gaussian (x : ℝ) : ρ (⟨1, ofAdd (x, 0)⟩ : H) (gaussian 0) = gaussian x := by
  rw [ρ, gaussian, LinearMap.schroedingerLp_toLp]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun u ↦ by
    simp [LinearMap.schroedinger_apply])

/-- Translation preserves the `L²` norm of the Gaussian. -/
example (x : ℝ) : ‖gaussian x‖ = ‖gaussian 0‖ := by
  rw [← ρ_translation_gaussian, ρ, LinearMap.norm_schroedingerLp_apply]

/-- Changing a representative on a null set does not change the `L²` vector. -/
example (hf : MemLp (Function.update (fun u : ℝ ↦ (Real.exp (-π * (u + 0) ^ 2) : ℂ)) 0 5) 2
      volume) :
    hf.toLp _ = gaussian 0 :=
  MemLp.toLp_congr _ _ ((Measure.ae_ne volume 0).mono fun _ hu ↦ Function.update_of_ne hu _ _)

/-- Translation by one moves the Gaussian: the identity operator fails the translation check. -/
example : ρ (⟨1, ofAdd (1, 0)⟩ : H) (gaussian 0) ≠ gaussian 0 := by
  rw [ρ_translation_gaussian]
  intro h
  have hae := (MemLp.toLp_eq_toLp_iff _ _).mp h
  have heq := (Continuous.ae_eq_iff_eq volume (by fun_prop) (by fun_prop)).mp hae
  have h0 := congrFun heq 0
  simp only [zero_add, Complex.ofReal_inj] at h0
  norm_num at h0

/-- Modulation `(0, (0, 1))` takes the Gaussian to `u ↦ ψ u exp (-π u²)`, with the positive sign
in the character. -/
example : ρ (⟨1, ofAdd (0, 1)⟩ : H) (gaussian 0) =ᵐ[volume]
    fun u ↦ ψ u * Real.exp (-π * u ^ 2) := by
  filter_upwards [LinearMap.coeFn_schroedingerLp norm_ψ aestronglyMeasurable_modulation
    (⟨1, ofAdd (0, 1)⟩ : H) (gaussian 0), (memLp_gaussian 0).coeFn_toLp] with u h1 h2
  rw [h1, LinearMap.schroedinger_apply]
  simp only [toAdd_ofAdd, add_zero, h2]
  simp

end TauCeti.SchroedingerRealExamples
