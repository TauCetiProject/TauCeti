/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.Exponential.ContDiff
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Exponential alternant quotients

For distinct `b₁, …, bₙ` the quotient of alternants

`det [exp (aᵢ bⱼ)] / det [bᵢ ^ j]`

is symmetric in the `bⱼ`, so it is a function of the monic polynomial `∏ⱼ (X - bⱼ)`. This file
extends it to an entire function of the coefficients of that polynomial, read as a function of a
square matrix `Z` through its characteristic polynomial. The value at a matrix with eigenvalues
`b₁, …, bₙ`, repeated or not, satisfies the **bialternant formula**

`det (vandermonde b) * expAlternantQuotient a Z = det [exp (aᵢ bⱼ)]`.

The definition avoids division. Let `C` be the companion matrix of the characteristic polynomial of
`Z` (`Matrix.charpolyCompanion`), and `e₀` the first basis vector. If `z` is a root, then
`(1, z, …, z^(n-1))` is a left eigenvector of `C`, so `∑ₖ z^k (exp (c C) e₀)ₖ = exp (c z)`. In other
words, the vector `exp (c C) e₀` lists the coefficients of a polynomial of degree less than `n` that
interpolates `z ↦ exp (c z)` at the roots. The quotient is the determinant of the matrix whose
columns are these vectors for `c = a₁, …, aₙ`.

`TauCeti.monicAlternantQuotient` is the analogous construction with powers `z ^ lᵢ` in place of the
exponentials `exp (aᵢ z)`; it is a polynomial in the coefficients.

## Main definitions

* `Matrix.expAlternantQuotient`: the exponential alternant quotient at a square matrix;
  `Matrix.expAlternantQuotient_def` is its defining formula.

## Main results

* `Matrix.det_vandermonde_mul_expAlternantQuotient`: the bialternant formula.
* `Matrix.expAlternantQuotient_congr_charpoly`: the quotient depends only on the characteristic
  polynomial of the matrix.
* `Matrix.pow_mul_prod_factorial_mul_expAlternantQuotient`: the value at a matrix with eigenvalues
  `b, 0, …, 0`, where the bialternant formula degenerates, as a Vandermonde determinant with its
  last column replaced by `(exp (aᵢ b))ᵢ`.
* `Matrix.differentiable_expAlternantQuotient`: the quotient is differentiable in the entries of the
  matrix, so it is entire over `ℂ`; `Matrix.continuous_expAlternantQuotient`: it is continuous.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Oxford University
  Press (1995), §I.3, for quotients of alternants.
-/

public section

noncomputable section

open Matrix Polynomial

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The **exponential alternant quotient** at an `n × n` matrix `Z` with parameters `a₁, …, aₙ`: the
determinant of the matrix whose `i`-th column is `exp (aᵢ C) e₀`, for `C` the companion matrix of
the characteristic polynomial of `Z`. If `Z` has distinct eigenvalues `bⱼ`, it is
`det [exp (aᵢ bⱼ)] / det (vandermonde b)`; see `Matrix.det_vandermonde_mul_expAlternantQuotient`. -/
def expAlternantQuotient (a : Fin n → 𝕜) (Z : Matrix (Fin n) (Fin n) 𝕜) : 𝕜 :=
  det (of fun k i : Fin n ↦
    (NormedSpace.exp (a i • Z.charpolyCompanion) *ᵥ fun l ↦ if (l : ℕ) = 0 then 1 else 0) k)

/-- The defining formula of the exponential alternant quotient. -/
theorem expAlternantQuotient_def (a : Fin n → 𝕜) (Z : Matrix (Fin n) (Fin n) 𝕜) :
    expAlternantQuotient a Z = det (of fun k i : Fin n ↦
      (NormedSpace.exp (a i • Z.charpolyCompanion) *ᵥ fun l ↦ if (l : ℕ) = 0 then 1 else 0) k) :=
  (rfl)

/-- The exponential alternant quotient depends only on the characteristic polynomial. -/
theorem expAlternantQuotient_congr_charpoly (a : Fin n → 𝕜) {Z W : Matrix (Fin n) (Fin n) 𝕜}
    (h : Z.charpoly = W.charpoly) : expAlternantQuotient a Z = expAlternantQuotient a W := by
  rw [expAlternantQuotient_def, expAlternantQuotient_def, charpolyCompanion_congr h]

/-- At a root `z` of the characteristic polynomial, the polynomial with coefficients
`exp (c C) e₀` takes the value `exp (c z)`. -/
private theorem sum_pow_mul_exp_smul_charpolyCompanion {Z : Matrix (Fin n) (Fin n) 𝕜} {z : 𝕜}
    (hz : Z.charpoly.IsRoot z) (c : 𝕜) :
    ∑ k : Fin n, z ^ (k : ℕ) * (NormedSpace.exp (c • Z.charpolyCompanion) *ᵥ
      fun l ↦ if (l : ℕ) = 0 then 1 else 0) k = NormedSpace.exp (c * z) := by
  have : NeZero n := ⟨by rintro rfl; simp at hz⟩
  let v : Fin n → 𝕜 := fun i ↦ z ^ (i : ℕ)
  have hv : (c • Z.charpolyCompanion)ᵀ *ᵥ v = (c * z) • v := by
    rw [mulVec_transpose, vecMul_smul, vecMul_charpolyCompanion_of_isRoot hz, smul_smul]
  have hexp : v ᵥ* NormedSpace.exp (c • Z.charpolyCompanion) = NormedSpace.exp (c * z) • v := by
    rw [← mulVec_transpose, ← exp_transpose, exp_mulVec_of_mulVec_eq_smul hv]
  have he : (fun l : Fin n ↦ if (l : ℕ) = 0 then (1 : 𝕜) else 0) = Pi.single 0 1 := by
    refine funext fun l ↦ ?_
    simp only [Pi.single_apply, Fin.val_eq_zero_iff]
  calc _ = v ⬝ᵥ (NormedSpace.exp (c • Z.charpolyCompanion) *ᵥ Pi.single 0 1) := by
        rw [he, dotProduct]
    _ = NormedSpace.exp (c * z) := by
        rw [dotProduct_mulVec, hexp, dotProduct_single_one]
        simp [v]

/-- **The bialternant formula** for the exponential alternant quotient: if `b` enumerates the
eigenvalues of `Z`, then `det (vandermonde b)` times the quotient at `Z` is `det [exp (aᵢ bⱼ)]`. -/
theorem det_vandermonde_mul_expAlternantQuotient (a : Fin n → 𝕜) {Z : Matrix (Fin n) (Fin n) 𝕜}
    {b : Fin n → 𝕜} (hb : Z.IsEigenvalueEnumeration b) :
    (vandermonde b).det * expAlternantQuotient a Z =
      det (of fun i j ↦ NormedSpace.exp (a i * b j)) := by
  rw [expAlternantQuotient_def, ← det_mul, ← det_transpose (of fun i j ↦ NormedSpace.exp _)]
  congr 1
  ext j i
  simpa only [transpose_apply, Matrix.mul_apply, vandermonde_apply, of_apply] using
    sum_pow_mul_exp_smul_charpolyCompanion (hb.eval_charpoly j) (a i)

/-! ### Matrices with eigenvalues `b, 0, …, 0` -/

/-- If the eigenvalues of `Z` are `b, 0, …, 0`, the powers of the companion matrix `C` of its
characteristic polynomial move `e₀` along the basis vectors `e₀, e₁, …, eₙ` and then stay on the
line of `eₙ`, so the entry of `C ^ k e₀` at a coordinate `l < n` is `1` if `k = l` and `0`
otherwise. -/
private theorem charpolyCompanion_pow_apply_zero_of_lt {Z : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    {b : 𝕜} (hZ : Z.IsEigenvalueEnumeration (Fin.cons b 0)) (k : ℕ) {l : Fin (n + 1)}
    (hl : (l : ℕ) < n) : (Z.charpolyCompanion ^ k) l 0 = if k = l then 1 else 0 := by
  have hcoeff (l : ℕ) (hl : l < n) : Z.charpoly.coeff l = 0 := by
    have hp : Z.charpoly = (X - C b) * X ^ n := by
      rw [isEigenvalueEnumeration_iff_charpoly_eq_prod.1 hZ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, map_zero, sub_zero,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hp, coeff_mul_X_pow', ite_eq_right hl.not_ge]
  induction k generalizing l with
  | zero => simp only [pow_zero, Matrix.one_apply, Fin.ext_iff, Fin.val_zero, @eq_comm ℕ 0]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [charpolyCompanion_apply, hcoeff l hl, neg_zero, ite_self]
    cases l using Fin.cases with
    | zero => simp
    | succ m =>
      have hm : (m : ℕ) < n := by simp at hl; omega
      rw [Finset.sum_eq_single m.castSucc]
      · simp [ih (l := m.castSucc) (by simp [hm])]
      · intro j _ hj
        rw [ite_eq_right_iff.2, zero_mul]
        simp only [Fin.val_succ, add_left_inj]
        exact fun h ↦ (hj (Fin.ext (by simpa using h.symm))).elim
      · simp

/-- If the eigenvalues of `Z` are `b, 0, …, 0`, the coordinate `l < n` of `exp (c C) e₀` is
`c ^ l / l!`: it is the coefficient of `z ^ l` in the Taylor expansion of `exp (c z)` at the
`n`-fold root `0`. -/
private theorem exp_smul_charpolyCompanion_mulVec_apply_of_lt
    {Z : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} {b : 𝕜}
    (hZ : Z.IsEigenvalueEnumeration (Fin.cons b 0)) (c : 𝕜) {l : Fin (n + 1)} (hl : (l : ℕ) < n) :
    (NormedSpace.exp (c • Z.charpolyCompanion) *ᵥ fun l ↦ if (l : ℕ) = 0 then 1 else 0) l =
      c ^ (l : ℕ) / (l : ℕ).factorial := by
  have h := exp_series_hasSum_exp_apply (c • Z.charpolyCompanion) l 0
  simp only [smul_pow, Matrix.smul_apply, charpolyCompanion_pow_apply_zero_of_lt hZ _ hl,
    smul_eq_mul, mul_ite, mul_one, mul_zero, smul_ite, smul_zero] at h
  have he : NormedSpace.exp (c • Z.charpolyCompanion) l 0 =
      ((l : ℕ).factorial⁻¹ : ℚ) • c ^ (l : ℕ) := by
    rw [h.unique (hasSum_single (l : ℕ) fun k hk ↦ ite_eq_right hk), ite_eq_left rfl]
  calc _ = NormedSpace.exp (c • Z.charpolyCompanion) l 0 := by
        simp [mulVec, dotProduct, Fin.val_eq_zero_iff]
    _ = _ := by
        rw [he, Rat.smul_def]
        push_cast
        ring

/-- **The exponential alternant quotient at a matrix with eigenvalues `b, 0, …, 0`.** Then
`b ^ n (∏_{k<n} k!)` times the quotient is the determinant of the Vandermonde matrix of `a` with its
last column `(aᵢ ^ n)ᵢ` replaced by `(exp (aᵢ b))ᵢ`. -/
theorem pow_mul_prod_factorial_mul_expAlternantQuotient (a : Fin (n + 1) → 𝕜)
    {Z : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} {b : 𝕜}
    (hZ : Z.IsEigenvalueEnumeration (Fin.cons b 0)) :
    b ^ n * (∏ k ∈ Finset.range n, (k.factorial : 𝕜)) * expAlternantQuotient a Z =
      ((vandermonde a).updateCol (Fin.last n) fun i ↦ NormedSpace.exp (a i * b)).det := by
  set v : Fin (n + 1) → Fin (n + 1) → 𝕜 := fun i ↦
    NormedSpace.exp (a i • Z.charpolyCompanion) *ᵥ fun l ↦ if (l : ℕ) = 0 then 1 else 0
  -- `W` is upper triangular: it scales the first `n` coordinates by `k!` and pairs the
  -- coordinates with the powers of the root `b` in the last column.
  set W : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := of fun l k ↦
    if (k : ℕ) = n then b ^ (l : ℕ) else if l = k then ((k : ℕ).factorial : 𝕜) else 0
  have hW : W.det = b ^ n * ∏ k ∈ Finset.range n, (k.factorial : 𝕜) := by
    have htri : W.IsUpperTriangular := fun l k hkl ↦ by
      have hk : (k : ℕ) ≠ n := by have := l.is_lt; simp only [id] at hkl; omega
      have hlk : l ≠ k := fun h ↦ by simp [h] at hkl
      simp [W, hk, hlk]
    have hdiag (i : Fin n) : W i.castSucc i.castSucc = ((i : ℕ).factorial : 𝕜) := by
      simp [W, i.is_lt.ne]
    rw [det_of_isUpperTriangular htri, Fin.prod_univ_castSucc,
      Finset.prod_congr rfl fun i _ ↦ hdiag i,
      Fin.prod_univ_eq_prod_range (fun k ↦ (k.factorial : 𝕜)), mul_comm]
    simp [W]
  have hMW : (of fun k i ↦ v i k)ᵀ * W =
      (vandermonde a).updateCol (Fin.last n) fun i ↦ NormedSpace.exp (a i * b) := by
    ext i k
    simp only [Matrix.mul_apply, transpose_apply, of_apply]
    by_cases hk : (k : ℕ) = n
    · obtain rfl : k = Fin.last n := Fin.ext hk
      have hroot : Z.charpoly.IsRoot b := by simpa using hZ.eval_charpoly 0
      simp only [W, of_apply, Fin.val_last, ↓reduceIte, updateCol_self]
      simpa only [mul_comm (v i _)] using sum_pow_mul_exp_smul_charpolyCompanion hroot (a i)
    · have hk' : (k : ℕ) < n := by have := k.is_lt; omega
      rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [W, hk, hl]) (by simp),
        updateCol_ne (fun h ↦ hk (by simp [h]))]
      simp only [W, of_apply, hk, ↓reduceIte, v,
        exp_smul_charpolyCompanion_mulVec_apply_of_lt hZ (a i) hk', vandermonde_apply]
      field_simp
  rw [← hMW, det_mul, det_transpose, hW, expAlternantQuotient_def, mul_comm]

open scoped Matrix.Norms.Elementwise in
/-- The exponential alternant quotient is differentiable along every family of matrices with
differentiable entries. -/
theorem differentiable_expAlternantQuotient (a : Fin n → 𝕜) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] {Z : V → Matrix (Fin n) (Fin n) 𝕜}
    (hZ : ∀ i j, Differentiable 𝕜 fun v ↦ Z v i j) :
    Differentiable 𝕜 fun v ↦ expAlternantQuotient a (Z v) := by
  have hcoeff := differentiable_charpoly_coeff hZ
  have hC : Differentiable 𝕜 fun v ↦ (Z v).charpolyCompanion := by
    refine differentiable_pi'' fun i ↦ differentiable_pi'' fun j ↦ ?_
    simp only [charpolyCompanion_apply]
    split_ifs <;> fun_prop
  have hE (i k l : Fin n) : Differentiable 𝕜 fun v ↦
      NormedSpace.exp (a i • (Z v).charpolyCompanion) k l := by
    have h := (TauCeti.contDiff_matrix_exp (𝕜 := 𝕜) (R := 𝕜) (k := 1)).differentiable one_ne_zero
      |>.comp (hC.const_smul (a i))
    exact fun v ↦ differentiableAt_pi.1 (differentiableAt_pi.1 (h v) k) l
  refine differentiable_det.comp (differentiable_pi'' fun k ↦ differentiable_pi'' fun i ↦ ?_)
  simp only [of_apply, mulVec, dotProduct]
  exact .fun_sum fun l _ ↦ (hE i k l).mul_const _

/-- The exponential alternant quotient is a continuous function of the matrix. -/
@[fun_prop]
theorem continuous_expAlternantQuotient (a : Fin n → 𝕜) : Continuous (expAlternantQuotient a) :=
  (differentiable_expAlternantQuotient a (V := Fin n → Fin n → 𝕜) (Z := of)
    fun i j ↦ by simp only [of_apply]; fun_prop).continuous

end Matrix
