/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.LSeries.GaussianTheta.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.NumberTheory.LSeries.GaussianTheta.Poisson

/-!
# Inversion of Dirichlet theta sums

Poisson summation exchanges a periodic coefficient function with its inverse finite Fourier
transform. For a primitive nonprincipal Dirichlet character `χ` modulo `N` that transform is
`τ(χ) / N` times `χ⁻¹`, which gives the theta transformation
`θ_χ(1 / (N t)) = ε(χ) θ_{χ⁻¹}(t)` with the root number `ε(χ) = τ(χ) / (i ^ j √N)`
(`DirichletCharacter.IsPrimitive.gaussianThetaSeries_one_div`). As `|ε(χ)| = 1` and the theta
series of `χ⁻¹` is the conjugate of that of `χ`, the absolute value of `θ_χ` is invariant under
`t ↦ 1 / (N t)`. This symmetry permits folding the Mellin integral on the critical line at
the inverse square root of the conductor.

## References

* H. Davenport, *Multiplicative Number Theory*, 2nd edition, Graduate Texts in Mathematics 74,
  Springer (1980), chapter 9.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*
  (2007), §10.1.

The normalization of the absolute-value formula is that of `New.norm_thetaSeries_inv` in
`grh/src/Lib/Analytic/DirichletTheta.lean` of `lsernau/grh-lean` (revision `72fead1`). The
Poisson formula uses `DirichletCharacter.gaussianTheta_eq_invDFT` and
`DirichletCharacter.IsPrimitive.invDFT_apply`.
-/

public section

open Complex TauCeti
open scoped ComplexConjugate Real ZMod

local notation "W" j:arg t:arg => ((t ^ j * Real.exp (-Real.pi * t ^ 2) : ℝ) : ℂ)

namespace DirichletCharacter

/-- For a weight with the parity of the character, the bilateral Gaussian sum is twice its
positive-index part plus the term at zero. Only degree zero can contribute at zero. -/
theorem tsum_gaussian_eq_zero_add_two_mul_tsum_succ {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {j : ℕ} (hpar : χ (-1) = (-1) ^ j) {t : ℝ} (ht : t ≠ 0) :
    (∑' n : ℤ, χ n * W j ((n : ℝ) * t)) =
      (if j = 0 then χ 0 else 0) + 2 * ∑' n : ℕ, χ (n + 1 : ℕ) * W j ((n + 1 : ℕ) * t) := by
  have heven : (fun n : ℤ ↦ χ n * W j ((n : ℝ) * t)).Even := by
    intro n
    have hw (x : ℝ) : W j (-x) = (-1 : ℂ) ^ j * W j x := by
      rw [neg_pow x, neg_sq, mul_assoc, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one]
    have hχneg : χ (-(n : ZMod N)) = (-1 : ℂ) ^ j * χ n := by
      rw [← neg_one_mul (n : ZMod N), map_mul, hpar]
    have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
      rw [← mul_pow]
      simp
    simp only [Int.cast_neg]
    rw [neg_mul (n : ℝ) t, hw, hχneg]
    calc
      _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (χ n * W j ((n : ℝ) * t)) := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven (ZMod.summable_periodic_gaussian χ j ht)]
  rw [← tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ χ n * W j ((n : ℝ) * t))]
  simp only [Int.cast_zero, Int.cast_natCast, zero_mul, two_nsmul, ← two_mul]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj, zero_pow hj]

/-- **The theta transformation.** For a primitive nonprincipal character `χ` modulo `N` whose
parity is that of the weight, the normalized theta series satisfies
`θ_χ(1 / (N t)) = ε(χ) θ_{χ⁻¹}(t)`, where `ε(χ)` is the root number `τ(χ) / (i ^ j √N)`.
Both sides vanish if `t ≤ 0`. -/
theorem IsPrimitive.gaussianThetaSeries_one_div {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hχ₀ : χ ≠ 1)
    (j : Fin 2) (hpar : χ (-1) = (-1) ^ j.val) (t : ℝ) :
    gaussianThetaSeries j (fun n ↦ χ n) (1 / (N * t)) =
      rootNumber χ * gaussianThetaSeries j (fun n ↦ χ⁻¹ n) t := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  simp only [gaussianThetaSeries_def]
  rcases le_or_gt t 0 with ht | ht
  · rw [Real.sqrt_eq_zero_of_nonpos ht, Real.sqrt_eq_zero_of_nonpos
      (one_div_nonpos.mpr (mul_nonpos_of_nonneg_of_nonpos hN.le ht))]
    simp
  have hv : 0 < 1 / ((N : ℝ) * t) := one_div_pos.mpr (mul_pos hN ht)
  have hNv : 1 / ((N : ℝ) * (1 / (N * t))) = t := by field_simp
  -- Poisson summation at the scale `1 / (N t)`, where the inverse Fourier transform of `χ` is
  -- `τ(χ) / N` times `χ⁻¹`.
  have hP := χ.gaussianTheta_eq_invDFT hχ₀ j hpar hv
  rw [hNv, gaussianTheta_def j (fun n ↦ 𝓕⁻ (χ : ZMod N → ℂ) n)] at hP
  simp_rw [hχ.invDFT_apply, mul_assoc (gaussSum χ ZMod.stdAddChar / (N : ℂ))] at hP
  rw [tsum_mul_left, ← gaussianTheta_def j (fun n ↦ χ⁻¹ n) t] at hP
  classical
  have hI : I ^ (if χ.Even then 0 else 1) = I ^ j.val := by
    fin_cases j
    · have he : χ.Even := by
        rw [DirichletCharacter.Even, hpar]
        simp
      simp [he]
    · have hodd : ¬χ.Even := fun he ↦ by
        rw [DirichletCharacter.Even, hpar] at he
        norm_num at he
      simp [hodd]
  have hsqrt : (N : ℂ) ^ (1 / 2 : ℂ) = ((√(N : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_sqrt_eq_cpow (Nat.cast_nonneg N), ofReal_natCast]
  have hnegI : (-I) ^ j.val = (I ^ j.val)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow])
  -- The real scalars: `√(1 / (N t)) / (1 / (N t)) / N = √t / √N`.
  have hr : √(1 / ((N : ℝ) * t)) / (1 / (N * t)) / N = √t / √(N : ℝ) := by
    rw [Real.sqrt_div' _ (mul_pos hN ht).le, Real.sqrt_one, Real.sqrt_mul hN.le]
    field_simp
    exact (Real.sq_sqrt ht.le).symm
  have hr' : ((√(1 / ((N : ℝ) * t)) : ℝ) : ℂ) / ((1 / ((N : ℝ) * t) : ℝ) : ℂ) / (N : ℂ) =
      ((√t : ℝ) : ℂ) / ((√(N : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast hr
  rw [hP, rootNumber, hI, hsqrt, hnegI]
  calc
    _ = (((√(1 / ((N : ℝ) * t)) : ℝ) : ℂ) / ((1 / ((N : ℝ) * t) : ℝ) : ℂ) / (N : ℂ)) *
        ((I ^ j.val)⁻¹ * gaussSum χ ZMod.stdAddChar * gaussianTheta j (fun n ↦ χ⁻¹ n) t) := by
      ring
    _ = _ := by
      rw [hr']
      ring

/-- The norm of the normalized theta series of a primitive nonprincipal character, with
matching parity, is invariant under `t ↦ 1 / (N * t)`. Both norms vanish if `t ≤ 0`. -/
theorem IsPrimitive.norm_gaussianThetaSeries_inv {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hχ₀ : χ ≠ 1)
    (j : Fin 2) (hpar : χ (-1) = (-1) ^ j.val) (t : ℝ) :
    ‖gaussianThetaSeries j (fun n ↦ χ n) t‖ =
      ‖gaussianThetaSeries j (fun n ↦ χ n) (1 / (N * t))‖ := by
  have hconj : (fun n : ℕ ↦ χ⁻¹ n) = fun n : ℕ ↦ conj (χ n) :=
    funext fun n ↦ by rw [← MulChar.star_apply', Complex.star_def]
  rw [hχ.gaussianThetaSeries_one_div hχ₀ j hpar t, norm_mul, norm_rootNumber hχ, one_mul,
    hconj, gaussianThetaSeries_conj, norm_conj]

end DirichletCharacter
