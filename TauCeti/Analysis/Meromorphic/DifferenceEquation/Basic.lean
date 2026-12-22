/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Meromorphic.LaurentSeries.Vector
public import TauCeti.Analysis.Meromorphic.Rescale

/-!
# Normalized meromorphic difference operators

For a constant matrix `C` and a natural exponent `d`, the normalized operator
`rescaleSubMonomial q d C` acts on meromorphic vector germs at zero by
`x ↦ x(qz) - z^d C x(z)`; it is the negative-slope operator for `d > 0` and the slope-zero
operator for `d = 0`. The normalized positive-slope operator `monomialMulRescaleSub q d D`
acts by `x ↦ z^d D x(qz) - x(z)`. This file defines both operators and proves their Laurent
coefficient recurrences.
-/

public noncomputable section

open HahnSeries
open scoped Matrix

namespace TauCeti.meromorphicGerms

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]

local notation "K" => meromorphicGerms 𝕜 0

/-- The normalized equation for a system with matrix `z^d C`, as a map over the
constant field. -/
def rescaleSubMonomial (q : 𝕜ˣ) (d : ℕ) (C : Matrix ι ι 𝕜) :
    (ι → K) →ₗ[𝕜] (ι → K) :=
  LinearMap.pi (fun i ↦ (rescale q).toLinearMap.comp (LinearMap.proj i : (ι → K) →ₗ[𝕜] K)) -
    (coordinate (0 : 𝕜) ^ d) •
      LinearMap.pi (fun i ↦ ∑ j, C i j • (LinearMap.proj j : (ι → K) →ₗ[𝕜] K))

/-- The normalized difference operator in vector coordinates. -/
@[simp]
theorem rescaleSubMonomial_apply (q : 𝕜ˣ) (d : ℕ) (C : Matrix ι ι 𝕜) (x : ι → K) (i : ι) :
    rescaleSubMonomial q d C x i = rescale q (x i) -
      coordinate (0 : 𝕜) ^ d * ∑ j, C i j • x j := by
  simp [rescaleSubMonomial, smul_eq_mul]

/-- The Laurent coefficient of the normalized difference operator in each coordinate. -/
theorem coeff_laurentSeries_rescaleSubMonomial (q : 𝕜ˣ) (d : ℕ) (C : Matrix ι ι 𝕜)
    (x : ι → K) (i : ι) (m : ℤ) :
    (laurentSeries 0 (rescaleSubMonomial q d C x i)).coeff m =
      (q : 𝕜) ^ m * (laurentSeries 0 (x i)).coeff m -
        ∑ j, C i j * (laurentSeries 0 (x j)).coeff (m - d) := by
  simp only [rescaleSubMonomial_apply, map_sub, map_mul, map_pow, laurentSeries_coordinate,
    HahnSeries.coeff_sub, laurentSeries_rescale, TauCeti.LaurentSeries.coeff_rescale,
    Units.val_zpow_eq_zpow_val]
  congr 1
  rw [← RatFunc.single_one_eq_pow, coeff_single_mul, one_mul, map_sum, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun j _ ↦ coeff_laurentSeries_smul (C i j) (x j) (m - d)

/-- The Laurent coefficient vector of `rescaleSubMonomial q d C x` in degree `m`. -/
theorem vectorLaurentCoeff_rescaleSubMonomial (q : 𝕜ˣ) (d : ℕ) (C : Matrix ι ι 𝕜)
    (x : ι → K) (m : ℤ) :
    vectorLaurentCoeff m (rescaleSubMonomial q d C x) =
      (q : 𝕜) ^ m • vectorLaurentCoeff m x - C *ᵥ vectorLaurentCoeff (m - d) x := by
  ext i
  simpa only [vectorLaurentCoeff_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct] using coeff_laurentSeries_rescaleSubMonomial q d C x i m

/-- The normalized positive-slope operator `x ↦ z^d D x(qz) - x(z)`. When `D` is invertible, it
is the normalized equation for the system with matrix `z^(-d) D⁻¹`. -/
def monomialMulRescaleSub (q : 𝕜ˣ) (d : ℕ) (D : Matrix ι ι 𝕜) :
    (ι → K) →ₗ[𝕜] (ι → K) :=
  (coordinate (0 : 𝕜) ^ d) •
    LinearMap.pi (fun i ↦ ∑ j, D i j • ((rescale q).toLinearMap.comp
      (LinearMap.proj j : (ι → K) →ₗ[𝕜] K))) -
    LinearMap.id

/-- The normalized positive-slope difference operator in vector coordinates. -/
@[simp]
theorem monomialMulRescaleSub_apply (q : 𝕜ˣ) (d : ℕ) (D : Matrix ι ι 𝕜) (x : ι → K) (i : ι) :
    monomialMulRescaleSub q d D x i =
      coordinate (0 : 𝕜) ^ d * ∑ j, D i j • rescale q (x j) - x i := by
  simp [monomialMulRescaleSub, smul_eq_mul]

/-- The normalized positive-slope operator in matrix form: `x ↦ z^d D x(qz) - x`, where `D` acts
through its entrywise image in the meromorphic germs. -/
theorem monomialMulRescaleSub_eq_mulVec (q : 𝕜ˣ) (d : ℕ) (D : Matrix ι ι 𝕜) (x : ι → K) :
    monomialMulRescaleSub q d D x =
      coordinate (0 : 𝕜) ^ d • (D.map (algebraMap 𝕜 K)).mulVec (rescale q ∘ x) - x := by
  funext i
  rw [Pi.sub_apply, Pi.smul_apply, monomialMulRescaleSub_apply, smul_eq_mul]
  simp [Matrix.mulVec, dotProduct, Algebra.smul_def]

/-- The Laurent coefficient of the normalized positive-slope operator in each coordinate. -/
theorem coeff_laurentSeries_monomialMulRescaleSub (q : 𝕜ˣ) (d : ℕ) (D : Matrix ι ι 𝕜)
    (x : ι → K) (i : ι) (m : ℤ) :
    (laurentSeries 0 (monomialMulRescaleSub q d D x i)).coeff m =
      (q : 𝕜) ^ (m - d) * ∑ j, D i j * (laurentSeries 0 (x j)).coeff (m - d) -
        (laurentSeries 0 (x i)).coeff m := by
  simp only [monomialMulRescaleSub_apply, map_sub, map_mul, map_pow, laurentSeries_coordinate,
    HahnSeries.coeff_sub]
  congr 1
  rw [← RatFunc.single_one_eq_pow, coeff_single_mul, one_mul, map_sum, HahnSeries.coeff_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_laurentSeries_smul, laurentSeries_rescale, TauCeti.LaurentSeries.coeff_rescale,
    Units.val_zpow_eq_zpow_val]
  ring

/-- The Laurent coefficient vector of `monomialMulRescaleSub q d D x` in degree `m`. -/
theorem vectorLaurentCoeff_monomialMulRescaleSub (q : 𝕜ˣ) (d : ℕ) (D : Matrix ι ι 𝕜)
    (x : ι → K) (m : ℤ) :
    vectorLaurentCoeff m (monomialMulRescaleSub q d D x) =
      (q : 𝕜) ^ (m - d) • (D *ᵥ vectorLaurentCoeff (m - d) x) - vectorLaurentCoeff m x := by
  ext i
  simpa only [vectorLaurentCoeff_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Finset.mul_sum] using coeff_laurentSeries_monomialMulRescaleSub q d D x i m

end TauCeti.meromorphicGerms
