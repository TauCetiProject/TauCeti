/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Absolute
public import TauCeti.RingTheory.Norm.Charpoly.Primitive
import TauCeti.Analysis.Polynomial.MahlerMeasure

/-!
# Relative heights from characteristic polynomials

The Mahler measure of `TauCeti.primitiveCharpoly x` is the relative multiplicative height
`Height.mulHeight₁ x`. In particular, the relative height is its positive integer leading
coefficient times `∏ σ : K →+* ℂ, max 1 ‖σ x‖`. This separates the exact integer contribution
to the height from the archimedean factors, which can be enclosed using rational boxes.
The characteristic polynomial retains the correct multiplicities even when `x` does not
generate `K`.

## References

* J. R. Doyle, D. Krumm, *Computing algebraic numbers of bounded height*, §2 and §4.1.
* C. Smyth, *The Mahler measure of algebraic numbers: a survey* (2008), §1.
-/

public section

open Polynomial Module NumberField Height IntermediateField

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- The relative multiplicative height is the Mahler measure of the primitive integral
characteristic polynomial, with the multiplicity `[K : ℚ(x)]` included. -/
theorem mulHeight₁_eq_mapMahlerMeasure_primitiveCharpoly (x : K) :
    mulHeight₁ x = (primitiveCharpoly x).mapMahlerMeasure (Int.castRingHom ℂ) := by
  rw [Polynomial.mapMahlerMeasure_eq, primitiveCharpoly_def, Polynomial.map_pow,
    Polynomial.mahlerMeasure_pow, ← mahlerMeasure_def, mahlerMeasure_eq_absMulHeight₁_pow,
    ← pow_mul, ← adjoin.finrank (IsIntegral.of_finite ℚ x),
    finrank_mul_finrank, absMulHeight₁_pow_finrank]

/-- The relative height is the exact leading coefficient times the product of the
archimedean factors over every complex embedding of the number field. -/
theorem mulHeight₁_eq_leadingCoeff_mul_prod_embeddings (x : K) :
    mulHeight₁ x = ((primitiveCharpoly x).leadingCoeff : ℝ) *
      ∏ σ : K →+* ℂ, max 1 ‖σ x‖ := by
  rw [mulHeight₁_eq_mapMahlerMeasure_primitiveCharpoly, Polynomial.mapMahlerMeasure_eq,
    map_primitiveCharpoly_eq_prod_embeddings, Polynomial.mahlerMeasure_mul,
    Polynomial.mahlerMeasure_const]
  have hlc : (0 : ℝ) < (primitiveCharpoly x).leadingCoeff := by
    exact_mod_cast leadingCoeff_primitiveCharpoly_pos x
  rw [Complex.norm_intCast, abs_of_pos hlc]
  simp [Polynomial.mahlerMeasure_finset_prod, Polynomial.mahlerMeasure_X_sub_C]

/-- The entire contribution of the finite places to the relative height is the positive
integer leading coefficient of the primitive characteristic polynomial. -/
theorem finprod_max_finitePlace_eq_leadingCoeff_primitiveCharpoly (x : K) :
    ∏ᶠ v : FinitePlace K, max (v x) 1 = (primitiveCharpoly x).leadingCoeff := by
  have harch : (∏ v : InfinitePlace K, max (v x) 1 ^ v.mult) =
      ∏ σ : K →+* ℂ, max 1 ‖σ x‖ := by
    rw [← InfinitePlace.prod_comp_mk]
    simp [InfinitePlace.apply, max_comm]
  have h := mulHeight₁_eq_leadingCoeff_mul_prod_embeddings x
  rw [NumberField.mulHeight₁_eq, harch, mul_comm] at h
  exact mul_right_cancel₀ (Finset.prod_pos fun _ _ ↦
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne' h

/-! In an ambient field of degree two, `1/2` has relative height four. -/

example (hK : finrank ℚ K = 2) : mulHeight₁ (1 / 2 : K) = 4 := by
  rw [mulHeight₁_eq_mapMahlerMeasure_primitiveCharpoly]
  have h := primitiveCharpoly_ratCast (K := K) (1 / 2)
  norm_num [hK] at h
  rw [h, Polynomial.mapMahlerMeasure_eq, Polynomial.map_pow, Polynomial.mahlerMeasure_pow]
  have hM : ((2 : ℂ[X]) * X - 1).mahlerMeasure = 2 := by
    simpa [sub_eq_add_neg, C_ofNat] using Polynomial.mahlerMeasure_C_mul_X_add_C (2 : ℂ) (-1)
  norm_num [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, hM]

end TauCeti
