/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Puncture
public import TauCeti.Analysis.Calculus.FlatMultiplier.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiffZPow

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
`TauCeti.IsFlatMultiplierOn` (`TauCeti.isFlatMultiplierOn_prod_inv_mul_log_pow`). In one variable
this comes from the punctured symbols of `TauCeti.IsPuncturedSymbol`, whose derivatives are bounded
by powers of the distance to the puncture (`TauCeti.IsPuncturedSymbol.isFlatMultiplierOn`).

These are the local estimates which compare smooth forms with logarithmic growth along a normal
crossings divisor with the holomorphic logarithmic forms.

## References

* J. I. Burgos, *A `C^∞` logarithmic Dolbeault complex*, Compositio Math. 92 (1994), 61–86,
  Proposition 4.1.
-/

public section

open Metric Set
open scoped ComplexConjugate ContDiff

namespace TauCeti

/-! ### One variable -/

/-- A punctured symbol which is smooth on `U` away from the origin is a multiplier of flat functions
along `{0}`. -/
theorem IsPuncturedSymbol.isFlatMultiplierOn {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ℓ : ℝ} {φ : E → G} {U : Set E}
    (hφ : IsPuncturedSymbol ℓ φ) (hs : ∀ x ∈ U \ {0}, ContDiffAt ℝ ∞ φ x) :
    IsFlatMultiplierOn φ {0} U where
  contDiffAt := hs
  exists_isBigO x hx n := by
    obtain rfl : x = 0 := hx.2
    -- `D^n φ` is `O(‖y‖ ^ (ℓ - n))`, and `-N ≤ ℓ - n` for some natural number `N`.
    obtain ⟨N, hN⟩ := exists_nat_ge (n - ℓ)
    refine ⟨N, ?_⟩
    simp only [closure_singleton, infDist_singleton, dist_zero_right]
    refine ((hφ.mono (m := n - N) (by linarith)).isBigO_iteratedFDeriv n).congr_right fun y ↦ ?_
    rw [show (n : ℝ) - N - n = -(N : ℝ) by ring, Real.rpow_neg (norm_nonneg y),
      Real.rpow_natCast, inv_pow]

/-- The inverse of a power of the variable is a multiplier of flat functions along `{0}`. -/
theorem isFlatMultiplierOn_inv_pow {𝕜 : Type*} [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜]
    (n : ℕ) (U : Set 𝕜) : IsFlatMultiplierOn (fun z : 𝕜 ↦ (z ^ n)⁻¹) {0} U := by
  have h := isPuncturedSymbol_zpow (𝕜 := 𝕜) (-n)
  simp only [zpow_neg, zpow_natCast] at h
  refine h.isFlatMultiplierOn fun z hz ↦ ?_
  simpa using (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := z)).zpow (m := -n) (Or.inl hz.2)

/-- The logarithm of the norm is a multiplier of flat functions along `{0}`. -/
theorem isFlatMultiplierOn_log_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set E) : IsFlatMultiplierOn (fun z : E ↦ Real.log ‖z‖) {0} U :=
  (isPuncturedSymbol_log_norm neg_one_lt_zero).isFlatMultiplierOn fun _ hz ↦
    (contDiffAt_norm ℝ hz.2).log (norm_ne_zero_iff.2 hz.2)

/-! ### Inverse coordinate monomials with logarithms -/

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
