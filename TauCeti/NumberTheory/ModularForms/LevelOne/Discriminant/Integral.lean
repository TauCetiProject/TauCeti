/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import TauCeti.NumberTheory.ModularForms.LevelOne.Discriminant.Ratio
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Integral
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Eta

/-!
# Discriminant ratios as Siegel products, and their integrality

For an integral matrix `A` of positive determinant `n`, the discriminant ratio
`φ_A(τ) = n¹² (c τ + d)⁻¹² Δ(A τ) / Δ(τ)` (`TauCeti.ModularForm.discriminantRatio`) is a twelfth
power of a product of Siegel functions, up to an integer factor. For `A = diag(n, 1)` the product
of the Siegel functions `g_{(0, k/n)}`, `0 < k < n`, is the eta quotient `iⁿ⁻¹ n (η(n τ) / η(τ))²`
(`TauCeti.ModularForm.prod_siegelFunction_zero_div_eq_eta`), whose twelfth power is
`n¹² Δ(n τ) / Δ(τ)`:

`φ_{diag(n, 1)}(τ) = (∏_{0 < k < n} g_{(0, k/n)}(τ))¹²`.

A general `A` has elementary divisors `c ∣ c m` with `c² m = n`, so the Smith normal form gives
`A ∈ SL(2, ℤ) diag(c m, c) δ` with `δ ∈ SL(2, ℤ)` (the factor `S` exchanges the two diagonal
entries). Since `φ_A(τ) = φ_B(δ τ)` for `A = g B δ`, this gives
`φ_A(τ) = c¹² (∏_{0 < k < m} g_{(0, k/m)}(δ τ))¹²`.

The Siegel functions are integral over `ℤ[j]` (`TauCeti.ModularForm.isIntegral_siegelFunction_div`)
and `j(δ τ) = j(τ)`, so `φ_A(τ)` is integral over every ring over which `j(τ)` is. At an imaginary
quadratic point `τ`, `j(τ)` is an algebraic integer, hence so is every `φ_A(τ)`. This makes the
ratios usable as weights in congruences at CM points: if `A` has prime determinant `p` and fixes
`τ`, with multiplier `π = c τ + d`, then `φ_A(τ) = π'¹²` for the conjugate `π'` of `π`, and the
other `p` ratios are algebraic integers multiplying to `± π¹²`
(`TauCeti.ModularForm.exists_mem_reps_prod_erase_discriminantRatio_eq`).

## Main results

* `TauCeti.ModularForm.discriminantRatio_diagonal_one_eq_prod_siegelFunction`:
  `φ_{diag(n, 1)}(τ) = (∏_{0 < k < n} g_{(0, k/n)}(τ))¹²`.
* `TauCeti.ModularForm.exists_discriminantRatio_eq_pow_mul_prod_siegelFunction`: every `φ_A` is
  `c¹² (∏_{0 < k < m} g_{(0, k/m)} ∘ δ)¹²` with `c² m = n` and `δ ∈ SL(2, ℤ)`.
* `TauCeti.ModularForm.isIntegral_discriminantRatio_apply`: if `j(τ)` is integral over `R`, so is
  `φ_A(τ)`.
* `TauCeti.ModularForm.isIntegral_discriminantRatio_of_quadratic`: at imaginary quadratic points
  the discriminant ratios are algebraic integers.

## References

* D. S. Kubert, S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Chapter 2 (Siegel functions, their products and their integrality over `ℤ[j]`).
* S. Lang, *Elliptic Functions*, 2nd ed., Springer, 1987, Chapter 5 (the modular equation and
  the matrices of determinant `n`).
-/

public section

open Complex Matrix UpperHalfPlane FixedDetMatrices
open scoped MatrixGroups ModularForm

namespace TauCeti.ModularForm

local notation "Δ" => _root_.ModularForm.discriminant

variable {n : ℕ} [NeZero n]

/-- The discriminant ratio of `diag(n, 1)`: `φ(τ) = n¹² Δ(n τ) / Δ(τ)`. -/
theorem discriminantRatio_diagonal_one_apply (τ : ℍ) :
    discriminantRatio (FixedDetMatrix.diagonal (n : ℤ) 1 (mul_one _)) τ =
      (n : ℂ) ^ 12 * (Δ (scaleGL n • τ) / Δ τ) := by
  rw [discriminantRatio_apply, toGLReal_diagonal_one, denom_scaleGL, _root_.one_zpow, mul_one]

/-- **The discriminant ratio of `diag(n, 1)` is a product of Siegel functions**:
`n¹² Δ(n τ) / Δ(τ) = (∏_{0 < k < n} g_{(0, k/n)}(τ))¹²`. -/
theorem discriminantRatio_diagonal_one_eq_prod_siegelFunction (τ : ℍ) :
    discriminantRatio (FixedDetMatrix.diagonal (n : ℤ) 1 (mul_one _)) τ =
      (∏ k ∈ Finset.Ico 1 n, siegelFunction ![0, (k : ℝ) / n] τ) ^ 12 := by
  have hI : (I ^ (n - 1)) ^ 12 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, show I ^ 12 = (I ^ 4) ^ 3 by ring, I_pow_four, one_pow,
      one_pow]
  rw [discriminantRatio_diagonal_one_apply, prod_siegelFunction_zero_div_eq_eta (NeZero.pos n)
    τ.im_pos, mul_pow, mul_pow, hI, one_mul, ← pow_mul, div_pow]
  simp only [_root_.ModularForm.discriminant, coe_scaleGL_smul]

/-- The discriminant ratio of `diag(c m, c)`, a matrix of determinant `c² m`, is `c¹²` times that of
`diag(m, 1)`: both send `τ` to `m τ`. -/
private theorem discriminantRatio_diagonal_mul_apply {c m : ℕ} [NeZero m]
    (h : ((c * m : ℕ) : ℤ) * c = n) (τ : ℍ) :
    discriminantRatio (FixedDetMatrix.diagonal ((c * m : ℕ) : ℤ) (c : ℤ) h) τ =
      (c : ℂ) ^ 12 * discriminantRatio (FixedDetMatrix.diagonal (m : ℤ) 1 (mul_one _)) τ := by
  set B := FixedDetMatrix.diagonal ((c * m : ℕ) : ℤ) (c : ℤ) h
  have hc : c ≠ 0 := by
    rintro rfl
    exact NeZero.ne (n : ℤ) (by simpa using h.symm)
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc
  have hdet : 0 < (toGLReal (NeZero.ne (n : ℤ)) B).det.val :=
    det_toGLReal_pos (by exact_mod_cast NeZero.pos n) B
  have hden : denom (toGLReal (NeZero.ne (n : ℤ)) B) τ = c := by
    simp [B, UpperHalfPlane.denom, coe_toGLReal]
  have hsmul : toGLReal (NeZero.ne (n : ℤ)) B • τ = scaleGL m • τ := by
    refine UpperHalfPlane.ext ?_
    rw [coe_smul_of_det_pos hdet, coe_scaleGL_smul, hden]
    simp only [B, UpperHalfPlane.num, coe_toGLReal, FixedDetMatrix.val_diagonal, map_apply,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      Int.cast_zero, ofReal_zero, add_zero]
    push_cast
    field_simp
  have hn : (n : ℂ) = c ^ 2 * m := by
    have := congrArg (fun z : ℤ ↦ (z : ℂ)) h
    push_cast at this
    rw [← this]
    ring
  rw [discriminantRatio_apply, discriminantRatio_diagonal_one_apply, hsmul, hden, hn]
  field_simp

/-- **Every discriminant ratio is a power of an integer times a Siegel product**: for every
integral matrix `A` of determinant `n` there are `c, m` with `c² m = n` and `δ ∈ SL(2, ℤ)` such
that `φ_A(τ) = c¹² (∏_{0 < k < m} g_{(0, k/m)}(δ τ))¹²` for every `τ`. Here `c` and `c m` are the
elementary divisors of `A`, so that `A ∈ SL(2, ℤ) diag(c m, c) δ`. -/
theorem exists_discriminantRatio_eq_pow_mul_prod_siegelFunction
    (A : FixedDetMatrix (Fin 2) ℤ n) :
    ∃ c m : ℕ, c ^ 2 * m = n ∧ ∃ δ : SL(2, ℤ), ∀ τ : ℍ, discriminantRatio A τ =
      (c : ℂ) ^ 12 *
        (∏ k ∈ Finset.Ico 1 m, siegelFunction ![0, (k : ℝ) / m] ((δ • τ : ℍ) : ℂ)) ^ 12 := by
  obtain ⟨g, δ, c', m', hc', hm', hA⟩ := exists_SL_mul_diagonal_mul_eq_of_det_pos A.val
    (by rw [A.property]; exact_mod_cast NeZero.pos n)
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le hc'.le
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm'.le
  have : NeZero m := ⟨by omega⟩
  have hB : ((c * m : ℕ) : ℤ) * c = n := by
    have := congrArg Matrix.det hA
    rw [A.property, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, det_fin_two_of] at this
    push_cast
    linear_combination this
  refine ⟨c, m, by exact_mod_cast (by rw [← hB]; push_cast; ring : ((c ^ 2 * m : ℕ) : ℤ) = n), δ,
    fun τ ↦ ?_⟩
  have hA' : A.val = g * (FixedDetMatrix.diagonal ((c * m : ℕ) : ℤ) (c : ℤ) hB).val * δ := by
    rw [← hA, FixedDetMatrix.val_diagonal]
    push_cast
    rfl
  rw [discriminantRatio_apply_of_val_eq_mul_mul hA', discriminantRatio_diagonal_mul_apply,
    discriminantRatio_diagonal_one_eq_prod_siegelFunction]

/-- **Discriminant ratios are integral over `ℤ[j]`.** For every integral matrix `A` of positive
determinant and every `τ`, if `j(τ)` is integral over `R`, so is `φ_A(τ)`. -/
theorem isIntegral_discriminantRatio_apply {R : Type*} [CommRing R] [Algebra R ℂ] {τ : ℍ}
    (hj : IsIntegral R (j τ)) (A : FixedDetMatrix (Fin 2) ℤ n) :
    IsIntegral R (discriminantRatio A τ) := by
  obtain ⟨c, m, -, δ, h⟩ := exists_discriminantRatio_eq_pow_mul_prod_siegelFunction A
  have hj' : IsIntegral R (j (δ • τ)) := by rwa [j_smul_SL2Z]
  rw [h τ]
  refine ((isIntegral_natCast c).pow 12).mul ((IsIntegral.prod _ fun k _ ↦ ?_).pow 12)
  convert isIntegral_siegelFunction_div_apply (N := m) hj' ![0, (k : ℤ)] using 2
  ext i
  fin_cases i <;> simp

/-- **Discriminant ratios at imaginary quadratic points are algebraic integers.** If `τ` satisfies
an integral quadratic equation `a τ² + b τ + c = 0` with `a ≠ 0`, then `φ_A(τ)` is an algebraic
integer for every integral matrix `A` of positive determinant. -/
theorem isIntegral_discriminantRatio_of_quadratic {τ : ℍ} {a b c : ℤ} (ha : a ≠ 0)
    (hτ : (a : ℂ) * τ ^ 2 + b * τ + c = 0) (A : FixedDetMatrix (Fin 2) ℤ n) :
    IsIntegral ℤ (discriminantRatio A τ) :=
  isIntegral_discriminantRatio_apply (isIntegral_j_of_quadratic ha hτ) A

end TauCeti.ModularForm
