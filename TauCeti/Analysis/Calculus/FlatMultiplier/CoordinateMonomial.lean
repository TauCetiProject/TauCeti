/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Calculus.FlatMultiplier.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Calculus.FlatMultiplier.Puncture

/-!
# Dividing flat functions by coordinate monomials

Let `f` be a smooth function on an open set `U` of `ℂⁿ`, flat on the union of the coordinate
hyperplanes `zᵢ = 0`, `i ∈ s`: all its derivatives vanish there. Then `f` can be divided by any
monomial in the coordinates `zᵢ` and their conjugates, and multiplied by any powers of the
logarithms `log |zᵢ|²`: the function
`∏ᵢ (zᵢ ^ aᵢ (conj zᵢ) ^ bᵢ)⁻¹ (log |zᵢ|²) ^ cᵢ • f`, extended by zero on the hyperplanes, is smooth
on `U` (`TauCeti.contDiffOn_indicator_prod_inv_mul_log_pow_smul`) and again flat on them
(`TauCeti.iteratedFDeriv_indicator_prod_inv_mul_log_pow_smul_eq_zero`). Division by a monomial is
the case `c = 0`, and multiplication by powers of logarithms the case `a = b = 0`. Flatness cannot
be omitted: `1 / z` and `log |z|²` are unbounded at `0`.

The product of these factors is a multiplier of flat functions in the sense of
`TauCeti.IsFlatMultiplierOn` (`TauCeti.isFlatMultiplierOn_prod_inv_mul_log_pow`): each factor is the
pullback, by a coordinate projection, of a multiplier along `{0}` in one complex variable.

These are the local estimates which compare smooth forms with logarithmic growth along a normal
crossings divisor with the holomorphic logarithmic forms.

## References

* J. I. Burgos, *A `C^∞` logarithmic Dolbeault complex*, Compositio Math. 92 (1994), 61–86,
  Proposition 4.1.
-/

public section

open Set
open scoped ComplexConjugate ContDiff

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The product over `i ∈ s` of the factors `(zᵢ ^ aᵢ (conj zᵢ) ^ bᵢ)⁻¹ (log |zᵢ|²) ^ cᵢ` is a
multiplier of flat functions along the union of the coordinate hyperplanes `zᵢ = 0`, `i ∈ s`. -/
theorem isFlatMultiplierOn_prod_inv_mul_log_pow (s : Finset ι) (a b c : ι → ℕ) (U : Set (ι → ℂ)) :
    IsFlatMultiplierOn (fun z : ι → ℂ ↦ ∏ i ∈ s, (z i ^ a i * conj (z i) ^ b i)⁻¹ *
      (Real.log (‖z i‖ ^ 2) : ℂ) ^ c i) {z | ∃ i ∈ s, z i = 0} U := by
  classical
  refine (IsFlatMultiplierOn.prod (fun i hi ↦ ?_) isOpen_univ).mono subset_rfl (subset_univ U)
  -- Each factor is the pullback of a function of one complex variable by a coordinate projection.
  have hz := isFlatMultiplierOn_inv_pow (𝕜 := ℂ) (a i) univ
  have hconj : IsFlatMultiplierOn (fun z : ℂ ↦ (conj z ^ b i)⁻¹) {0} univ := by
    simpa using (isFlatMultiplierOn_inv_pow (𝕜 := ℂ) (b i) univ).continuousLinearMap_comp
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) isOpen_univ
  have hlog : IsFlatMultiplierOn (fun z : ℂ ↦ (Real.log (‖z‖ ^ 2) : ℂ)) {0} univ := by
    simpa [Real.log_pow] using (isFlatMultiplierOn_log_norm (E := ℂ) univ).continuousLinearMap_comp
      ((2 : ℝ) • Complex.ofRealCLM) isOpen_univ
  have h := (((hz.mul hconj isOpen_univ).mul (hlog.pow isOpen_univ (c i))
    isOpen_univ).comp_continuousLinearMap (ContinuousLinearMap.proj (R := ℝ) i)
      (ContinuousLinearMap.single ℝ (fun _ : ι ↦ ℂ) i) fun v ↦ by simp).mono
      (B := {z | ∃ i ∈ s, z i = 0}) (W := univ) (fun z hz ↦ ⟨i, hi, by simpa using hz⟩) (by simp)
  simpa only [mul_inv, ContinuousLinearMap.proj_apply] using h

section Smul

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {U : Set (ι → ℂ)} {f : (ι → ℂ) → F} {s : Finset ι}

/-- **Division of a flat function by a coordinate monomial, with logarithms: smoothness.** Let `f`
be smooth on the open set `U` of `ℂⁿ`, with all derivatives zero on the coordinate hyperplanes
`zᵢ = 0`, `i ∈ s`. Then the product of `f` with the factors
`(zᵢ ^ aᵢ (conj zᵢ) ^ bᵢ)⁻¹ (log |zᵢ|²) ^ cᵢ`, `i ∈ s`, extended by zero on these hyperplanes, is
smooth on `U`. -/
theorem contDiffOn_indicator_prod_inv_mul_log_pow_smul (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hflat : ∀ z ∈ U, ∀ i ∈ s, z i = 0 → ∀ n, iteratedFDeriv ℝ n f z = 0) (a b c : ι → ℕ) :
    ContDiffOn ℝ ∞ ({z : ι → ℂ | ∃ i ∈ s, z i = 0}ᶜ.indicator fun z ↦
      (∏ i ∈ s, (z i ^ a i * conj (z i) ^ b i)⁻¹ * (Real.log (‖z i‖ ^ 2) : ℂ) ^ c i) • f z) U :=
  (isFlatMultiplierOn_prod_inv_mul_log_pow s a b c U).contDiffOn_indicator_smul hU hf
    fun z ⟨hz, i, hi, hzi⟩ ↦ hflat z hz i hi hzi

/-- **Division of a flat function by a coordinate monomial, with logarithms: flatness.** In the
situation of `contDiffOn_indicator_prod_inv_mul_log_pow_smul`, all derivatives of the extension by
zero vanish on the coordinate hyperplanes `zᵢ = 0`, `i ∈ s`. -/
theorem iteratedFDeriv_indicator_prod_inv_mul_log_pow_smul_eq_zero (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hflat : ∀ z ∈ U, ∀ i ∈ s, z i = 0 → ∀ n, iteratedFDeriv ℝ n f z = 0) (a b c : ι → ℕ)
    {z : ι → ℂ} (hz : z ∈ U) {i : ι} (hi : i ∈ s) (hzi : z i = 0) (n : ℕ) :
    iteratedFDeriv ℝ n ({z : ι → ℂ | ∃ i ∈ s, z i = 0}ᶜ.indicator fun z ↦
      (∏ i ∈ s, (z i ^ a i * conj (z i) ^ b i)⁻¹ * (Real.log (‖z i‖ ^ 2) : ℂ) ^ c i) • f z) z =
        0 :=
  (isFlatMultiplierOn_prod_inv_mul_log_pow s a b c U).iteratedFDeriv_indicator_smul_eq_zero hU hf
    (fun z ⟨hz, i, hi, hzi⟩ ↦ hflat z hz i hi hzi) ⟨hz, i, hi, hzi⟩ n

end Smul

end TauCeti
