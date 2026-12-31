/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Lame.Polynomial
public import TauCeti.Algebra.Polynomial.Sequence
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence.LinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Matrix representations of the Lamé operator and the tridiagonal matrix of type `u`

For any type `(s, c, d)`, a matrix representing the shifted Lamé operator in the first
`n + 1` terms of a polynomial sequence relates coefficient vectors to Lamé polynomials.
This gives the eigenvalues and eigenvectors for type `u` here and for types `s` and `c` in
`TauCeti.Analysis.SpecialFunctions.Lame.Matrix.Odd`.

## The matrix of type `u`

For real `ν` and modulus `k`, let (DLMF 29.3.11–29.3.12)

* `α₀ = (ν − 1)(ν + 2)k²` and `α_p = ½(ν − 2p − 1)(ν + 2p + 2)k²` for `p ≥ 1`,
* `β_p = 4p²(2 − k²)`,
* `γ_p = ½(ν − 2p + 2)(ν + 2p − 1)k²`,

and let `M` be the `(n + 1) × (n + 1)` tridiagonal matrix with diagonal `β₀, …, β_n`, entries
`α₀, …, α_{n−1}` above it and `γ₁, …, γ_n` below it (DLMF 29.15.2). These are the coefficients of
the three-term recurrence satisfied by the Fourier coefficients of the Lamé functions `Ec^{2m}_ν`
in the angle `φ = π/2 − am z`, and `H = 2h − ν(ν + 1)k²` is the corresponding spectral parameter
(DLMF 29.3.9, 29.6.2).

For `ν = 2n` the entry `γ_{n+1}` vanishes, allowing truncation, and `M` is the matrix of the
eigenvalue problem of the Lamé polynomials `P(sn²)` of type `u` and order `2n` in the basis
`½, cos 2φ, …, cos 2nφ`, that is, `½, T₂(sn), …, T_{2n}(sn)` with the Chebyshev polynomials `T`
(DLMF §29.15(i)). Concretely, for `k ≠ 0` and `k² < 1`:

* the eigenvalues of `M` are the `n + 1` simple real numbers `2h − 2n(2n + 1)k²`, where `h` runs
  over the eigenvalues of the Lamé polynomials of type `u` and order `2n` (DLMF 29.15.3, 29.15.7);
* an eigenvector `(A₀, A₂, …, A_{2n})` of `M` gives the Lamé polynomial
  `½A₀ + Σ_{p=1}^{n} A_{2p} T_{2p}(sn z) = ½A₀ + Σ_{p=1}^{n} A_{2p} cos 2pφ`
  (DLMF 29.15.1, 29.15.43).

## Main definitions

* `TauCeti.shiftedLamePolynomialOperator ν k s c d` is `2L − ν(ν + 1)k²` for the Lamé
  polynomial operator `L` of type `(s, c, d)`.
* `TauCeti.lameAlpha`, `TauCeti.lameBeta`, `TauCeti.lameGamma`: the coefficients `α_p`, `β_p`,
  `γ_p` of DLMF 29.3.11–29.3.12.
* `TauCeti.lameUMatrix ν k n`: the tridiagonal matrix `M` of DLMF 29.15.2.

## Main results

* `Polynomial.Sequence.mulVec_eq_smul_iff_lamePolynomialOperator_sum_eq`,
  `Polynomial.Sequence.isLamePolynomial_sum_of_mulVec_eq_smul`,
  `Polynomial.Sequence.exists_mulVec_eq_smul_of_isLamePolynomial`: for any type, the eigenvectors
  of a matrix representing the shifted Lamé operator in a polynomial sequence are the coefficient
  vectors of the eigenvectors of `L` and of the Lamé polynomials.
* `Polynomial.Sequence.eval_charpoly_eq_zero_iff_exists_isLamePolynomial`: for any type, a matrix
  representing the shifted Lamé operator in a polynomial sequence has the shifted Lamé
  eigenvalues as its real characteristic roots when `k ≠ 0` and `k² < 1`.
* `Polynomial.Sequence.two_mul_add_lameTypeDegree_eq_of_represents`: for `k ≠ 0` such an
  `(n + 1) × (n + 1)` matrix exists only for `ν = 2n + s + c + d`.
* `TauCeti.exists_strictMono_charpoly_eq_prod_of_isLamePolynomial`: for `k ≠ 0`, `k² < 1`
  and `ν = 2n + s + c + d`,
  if all shifted Lamé eigenvalues `2h − shift` are roots of the characteristic polynomial of an
  `(n + 1) × (n + 1)` matrix, it equals `∏_{m=0}^{n} (X − (2e_m − shift))`, where
  `e₀ < ⋯ < e_n` enumerate the Lamé eigenvalues.
* `TauCeti.shiftedLamePolynomialOperator_chebyshevT_comp`: in the variable `ξ = sn²`, the operator
  `2L − ν(ν + 1)k²` of type `u` acts on the Chebyshev polynomials `T_q(2ξ − 1)`, which are
  `cos 2qφ`, by the three-term rule with the coefficients `α`, `β`, `γ`.
* `TauCeti.exists_isLamePolynomial_of_lameUMatrix_mulVec_eq_smul`: an eigenvector of
  `lameUMatrix (2n) k n` with eigenvalue `H` gives a Lamé polynomial of type `u` and order `2n` with
  eigenvalue `(H + 2n(2n + 1)k²)/2`, in Chebyshev and in Fourier form.
* `TauCeti.exists_lameUMatrix_mulVec_eq_smul_of_isLamePolynomial`: conversely, the Fourier
  coefficients of a Lamé polynomial of type `u` and order `2n` with eigenvalue `h` form an
  eigenvector of `lameUMatrix (2n) k n` with eigenvalue `2h − 2n(2n + 1)k²`.
* `TauCeti.eval_charpoly_lameUMatrix_eq_zero_iff`: the real roots of the characteristic polynomial
  of `lameUMatrix (2n) k n` are exactly the `2h − 2n(2n + 1)k²` for the eigenvalues `h` of type
  `u`.
* `TauCeti.exists_strictMono_charpoly_lameUMatrix_eq_prod`: this characteristic polynomial is
  `∏_{m=0}^{n} (X − (2e_m − 2n(2n + 1)k²))` for the increasing enumeration `e₀ < ⋯ < e_n` of these
  eigenvalues, so its roots are real and simple.

## Implementation notes

With `y = 2ξ − 1 = cos 2φ`, the type-`u` operator `2L − ν(ν + 1)k²` is
`(2 − k²)(−4(1 − y²)D² + 4yD) + k²(4y(1 − y²)D² − 4y²D + 2(1 − y²)D + ν(ν + 1)y)` in `D = d/dy`.
The differential equation of `T_q`, the formula for `(1 − y²)T_q'` and the recurrence
`2yT_q = T_{q+1} + T_{q−1}` turn this into the three-term rule. The polynomials
`½, T₁(2ξ − 1), …, T_n(2ξ − 1)` have degrees `0, …, n`, so they form a basis of the polynomials of
degree at most `n` (`Polynomial.Sequence`), and the three-term rule says that `M` is the matrix of
`2L − ν(ν + 1)k²` in this basis when `γ_{n+1} = 0`.

## References

* NIST *Digital Library of Mathematical Functions*, §29.3(iii), 29.3.9–29.3.12, and §29.15(i),
  29.15.1–29.15.7 and 29.15.43, <https://dlmf.nist.gov/29.15>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., §23.41.
-/

public section

noncomputable section

open Polynomial
open Polynomial.Chebyshev (T)
open scoped Matrix Real

namespace TauCeti

open TauCeti.Real (jacobiSn jacobiAm)

/-- The coefficient `α_p` of DLMF 29.3.11: `(ν − 1)(ν + 2)k²` for `p = 0` and
`½(ν − 2p − 1)(ν + 2p + 2)k²` for `p ≥ 1`. -/
def lameAlpha (ν k : ℝ) (p : ℕ) : ℝ :=
  if p = 0 then (ν - 1) * (ν + 2) * k ^ 2 else (ν - 2 * p - 1) * (ν + 2 * p + 2) * k ^ 2 / 2

/-- The coefficient `β_p = 4p²(2 − k²)` of DLMF 29.3.12. -/
def lameBeta (k : ℝ) (p : ℕ) : ℝ :=
  4 * p ^ 2 * (2 - k ^ 2)

/-- The coefficient `γ_p = ½(ν − 2p + 2)(ν + 2p − 1)k²` of DLMF 29.3.12. -/
def lameGamma (ν k : ℝ) (p : ℕ) : ℝ :=
  (ν - 2 * p + 2) * (ν + 2 * p - 1) * k ^ 2 / 2

/-- The `(n + 1) × (n + 1)` tridiagonal matrix `M` of DLMF 29.15.2, with diagonal `β₀, …, β_n`,
entries `α₀, …, α_{n−1}` above the diagonal and `γ₁, …, γ_n` below it. -/
def lameUMatrix (ν k : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  jacobiMatrix (lameAlpha ν k) (lameBeta k) (lameGamma ν k) (n + 1)

@[simp]
theorem lameAlpha_zero (ν k : ℝ) : lameAlpha ν k 0 = (ν - 1) * (ν + 2) * k ^ 2 := by
  simp [lameAlpha]

theorem lameAlpha_of_ne_zero (ν k : ℝ) {p : ℕ} (hp : p ≠ 0) :
    lameAlpha ν k p = (ν - 2 * p - 1) * (ν + 2 * p + 2) * k ^ 2 / 2 := by
  simp [lameAlpha, hp]

theorem lameBeta_def (k : ℝ) (p : ℕ) : lameBeta k p = 4 * p ^ 2 * (2 - k ^ 2) := (rfl)

theorem lameGamma_def (ν k : ℝ) (p : ℕ) :
    lameGamma ν k p = (ν - 2 * p + 2) * (ν + 2 * p - 1) * k ^ 2 / 2 := (rfl)

theorem lameUMatrix_def (ν k : ℝ) (n : ℕ) :
    lameUMatrix ν k n = jacobiMatrix (lameAlpha ν k) (lameBeta k) (lameGamma ν k) (n + 1) := (rfl)

/-- For `ν = 2n` the coefficient `γ_{n+1}` vanishes, so the recurrence of the Fourier
coefficients of type `u` admits truncation at `p = n`. -/
@[simp]
theorem lameGamma_two_mul_add_one (k : ℝ) (n : ℕ) : lameGamma (2 * n) k (n + 1) = 0 := by
  rw [lameGamma_def]
  push_cast
  ring

/-- The matrix `M` for `ν = 2` and `n = 1`. For example, at `k² = ½` it is `[[0, 2], [3/2, 6]]`,
with characteristic polynomial `H² − 6H − 3`. -/
theorem lameUMatrix_two_one (k : ℝ) :
    lameUMatrix 2 k 1 = !![0, 4 * k ^ 2; 3 * k ^ 2, 4 * (2 - k ^ 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lameUMatrix_def, jacobiMatrix_apply, lameAlpha_zero, lameBeta_def, lameGamma_def]
  ring

/-- The operator `2L − ν(ν + 1)k²` on `ℝ[X]`, where `L = lamePolynomialOperator ν k s c d`.
An eigenvector of `L` with eigenvalue `h` has eigenvalue `H = 2h − ν(ν + 1)k²` for this operator
(DLMF 29.3.9). -/
def shiftedLamePolynomialOperator (ν k : ℝ) (s c d : Bool) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (2 : ℝ) • lamePolynomialOperator ν k s c d - (ν * (ν + 1) * k ^ 2) • LinearMap.id

/-- The defining formula of `shiftedLamePolynomialOperator`. -/
theorem shiftedLamePolynomialOperator_def (ν k : ℝ) (s c d : Bool) :
    shiftedLamePolynomialOperator ν k s c d =
      (2 : ℝ) • lamePolynomialOperator ν k s c d - (ν * (ν + 1) * k ^ 2) • LinearMap.id := (rfl)

/-- Evaluation of the shifted Lamé operator on a polynomial. -/
@[simp] theorem shiftedLamePolynomialOperator_apply (ν k : ℝ) (s c d : Bool) (P : ℝ[X]) :
    shiftedLamePolynomialOperator ν k s c d P =
      (2 : ℝ) • lamePolynomialOperator ν k s c d P - (ν * (ν + 1) * k ^ 2) • P := (rfl)

/-- **The type-`u` operator on Chebyshev polynomials.** In the variable `ξ = sn²`, where
`cos 2φ = 2ξ − 1` for `φ = π/2 − am z`, the operator `2L − ν(ν + 1)k²`, with
`L = lamePolynomialOperator ν k false false false`, sends `T_q(2ξ − 1)` to
`½(ν − 2q)(ν + 2q + 1)k² T_{q+1}(2ξ − 1) + 4q²(2 − k²) T_q(2ξ − 1) +
½(ν + 2q)(ν − 2q + 1)k² T_{q−1}(2ξ − 1)`. This is the three-term recurrence of the cosine
coefficients of Lamé's equation in its trigonometric form (DLMF 29.6.3–29.6.4). -/
theorem shiftedLamePolynomialOperator_chebyshevT_comp (ν k : ℝ) (q : ℤ) :
    shiftedLamePolynomialOperator ν k false false false ((T ℝ q).comp (2 * X - 1)) =
      ((ν - 2 * q) * (ν + 2 * q + 1) * k ^ 2 / 2) • (T ℝ (q + 1)).comp (2 * X - 1) +
        (4 * q ^ 2 * (2 - k ^ 2)) • (T ℝ q).comp (2 * X - 1) +
        ((ν + 2 * q) * (ν - 2 * q + 1) * k ^ 2 / 2) • (T ℝ (q - 1)).comp (2 * X - 1) := by
  -- The Chebyshev differential equation, the formula for `(1 - y²) T_q'` and the recurrence,
  -- all at `y = 2ξ - 1`.
  have h1 := congrArg (fun p : ℝ[X] ↦ p.comp (2 * X - 1))
    (Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) q)
  have h2 := congrArg (fun p : ℝ[X] ↦ p.comp (2 * X - 1))
    (Chebyshev.one_sub_X_sq_mul_derivative_T_eq_poly_in_T (R := ℝ) (q - 1))
  have h3 := congrArg (fun p : ℝ[X] ↦ p.comp (2 * X - 1)) (Chebyshev.T_add_one ℝ q)
  have hu : C (2⁻¹ : ℝ) * 2 = 1 := by
    rw [← C_ofNat, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
    mul_comp, sub_comp, one_comp, pow_comp, X_comp, intCast_comp, ofNat_comp, add_comp,
    sub_add_cancel] at h1 h2 h3
  rw [shiftedLamePolynomialOperator_apply, lamePolynomialOperator_apply]
  simp only [smul_eq_C_mul, derivative_comp, derivative_mul, derivative_ofNat, derivative_X,
    derivative_one, Bool.toNat_false, Nat.cast_zero, lameTypeDegree_def, div_eq_mul_inv,
    map_sub, map_add, map_mul, map_ofNat, map_pow, map_intCast, map_one, map_zero]
  push_cast [C_0] at h2 ⊢
  linear_combination
    (-4 * (2 - C k ^ 2) + 4 * C k ^ 2 * (2 * X - 1)) * h1 + 2 * C k ^ 2 * h2 -
      C (2⁻¹ : ℝ) * C k ^ 2 * (C ν * (C ν + 1) - 4 * (q : ℝ[X]) ^ 2 - 2 * q) * h3 -
      (C k ^ 2 * (C ν * (C ν + 1) - 4 * (q : ℝ[X]) ^ 2 - 2 * q) * (2 * X - 1) *
          (T ℝ q).comp (2 * X - 1) + 2 * C k ^ 2 * q * (T ℝ (q - 1)).comp (2 * X - 1)) * hu

/-! ### From a matrix representation to Lamé eigenvalues -/

section

variable {n : ℕ} {k : ℝ} {s c d : Bool} (S : Polynomial.Sequence ℝ)
  {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- If `M` represents the shifted operator in the first `n + 1` terms of `S`, its eigenvector
equation is the Lamé operator equation with eigenvalue `(H + ν(ν + 1)k²)/2`. -/
theorem _root_.Polynomial.Sequence.mulVec_eq_smul_iff_lamePolynomialOperator_sum_eq {ν : ℝ}
    (hM : M.Represents (S ∘ Fin.val) (shiftedLamePolynomialOperator ν k s c d))
    (A : Fin (n + 1) → ℝ) (H : ℝ) :
    M *ᵥ A = H • A ↔ lamePolynomialOperator ν k s c d (∑ i, A i • S i) =
      ((H + ν * (ν + 1 : ℝ) * k ^ 2) / 2) • ∑ i, A i • S i := by
  have hinj :=
    (S.linearIndependent.comp _ (Fin.val_injective (n := n + 1))).fintypeLinearCombination_injective
  rw [← hinj.eq_iff, map_smul, hM.congr_fun A, Fintype.linearCombination_apply,
    shiftedLamePolynomialOperator_apply, sub_eq_iff_eq_add, ← add_smul]
  simp only [Function.comp_apply]
  constructor
  · intro he
    rw [div_eq_inv_mul, ← smul_smul, ← he, inv_smul_smul₀ (two_ne_zero (α := ℝ))]
  · intro he
    rw [he, smul_smul, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]

variable {ν : ℕ}
  (hM : M.Represents (S ∘ Fin.val) (shiftedLamePolynomialOperator ν k s c d))

include hM

/-- For `k ≠ 0` and `k² < 1`, a nonzero eigenvector of the shifted operator matrix gives
the coefficients in `S` of a Lamé polynomial with eigenvalue `(H + ν(ν + 1)k²)/2`. -/
theorem _root_.Polynomial.Sequence.isLamePolynomial_sum_of_mulVec_eq_smul
    (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) {A : Fin (n + 1) → ℝ} {H : ℝ} (hA : A ≠ 0)
    (he : M *ᵥ A = H • A) :
    IsLamePolynomial ν k ((H + ν * (ν + 1 : ℝ) * k ^ 2) / 2) s c d (∑ i, A i • S i) := by
  rw [isLamePolynomial_iff_hasEigenvector hk₀ hk, Module.End.hasEigenvector_iff,
    Module.End.mem_eigenspace_iff]
  refine ⟨(S.mulVec_eq_smul_iff_lamePolynomialOperator_sum_eq hM A H).mp he, ?_⟩
  intro hz
  apply hA
  apply (S.linearIndependent.comp _ Fin.val_injective).fintypeLinearCombination_injective
  simpa only [map_zero, Fintype.linearCombination_apply, Function.comp_apply] using hz

/-- For `ν ≤ 2n + s + c + d` and every real `k`, the coefficients of a Lamé polynomial in `S`
form a nonzero eigenvector of the shifted operator matrix with eigenvalue `2h − ν(ν + 1)k²`. -/
theorem _root_.Polynomial.Sequence.exists_mulVec_eq_smul_of_isLamePolynomial
    (hm : ν ≤ 2 * n + lameTypeDegree s c d) {h : ℝ} {P : ℝ[X]}
    (hP : IsLamePolynomial ν k h s c d P) :
    ∃ A, A ≠ 0 ∧ M *ᵥ A = (2 * h - ν * (ν + 1 : ℝ) * k ^ 2) • A ∧
      ∑ i, A i • S i = P := by
  have hd := hP.two_mul_natDegree_add_lameTypeDegree
  have hdeg : P.natDegree < n + 1 := by omega
  obtain ⟨A, rfl⟩ := S.exists_sum_fin_smul_eq
    (fun i _ ↦ isUnit_iff_ne_zero.2 (leadingCoeff_ne_zero.2 (S.ne_zero i)))
    (degree_le_natDegree.trans_lt (by exact_mod_cast hdeg) : P.degree < ↑(n + 1 : ℕ))
  refine ⟨A, fun h0 ↦ hP.ne_zero (by simp [h0]), ?_, rfl⟩
  rw [S.mulVec_eq_smul_iff_lamePolynomialOperator_sum_eq hM, sub_add_cancel,
    mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))]
  exact Module.End.mem_eigenspace_iff.1 hP.hasEigenvector.1

/-- For `k ≠ 0`, the shifted operator of order `ν` and type `(s, c, d)` has an
`(n + 1) × (n + 1)` matrix in the first terms of `S` only if `ν = 2n + s + c + d`. -/
theorem _root_.Polynomial.Sequence.two_mul_add_lameTypeDegree_eq_of_represents (hk₀ : k ≠ 0) :
    2 * n + lameTypeDegree s c d = ν := by
  -- compare the coefficients of `ξ^{n+1}` in the last column
  have h := congrArg (fun P : ℝ[X] ↦ P.coeff (n + 1)) (Matrix.represents_iff'.1 hM (Fin.last n))
  have h0 (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : n < j) : (S i).coeff j = 0 :=
    coeff_eq_zero_of_degree_lt (by rw [S.degree_eq]; exact_mod_cast hi.trans_lt hj)
  have hS : (S n).coeff n ≠ 0 := coeff_ne_zero_of_eq_degree (S.degree_eq n)
  simp only [Function.comp_apply, Fin.val_last, finsetSum_coeff, smul_eq_mul,
    AddMonoidAlgebra.coeff_smul_apply, shiftedLamePolynomialOperator_apply, coeff_sub,
    coeff_succ_lamePolynomialOperator,
    h0 n le_rfl _ (Nat.lt_succ_self n), h0 n le_rfl (n + 2) (by omega),
    h0 _ (Nat.le_of_lt_succ (Fin.is_lt _)) _ (Nat.lt_succ_self n), mul_zero,
    Finset.sum_const_zero, add_zero, sub_zero] at h
  have h1 : ((ν : ℝ) - (2 * n + lameTypeDegree s c d)) * (ν + (2 * n + lameTypeDegree s c d) + 1) =
      0 := by
    refine (mul_eq_zero.1 ?_).resolve_right (mul_ne_zero (pow_ne_zero 2 hk₀) hS)
    linear_combination -h / 2
  have h2 := (mul_eq_zero.1 h1).resolve_right (by positivity)
  exact_mod_cast (sub_eq_zero.1 h2).symm

/-- For `k ≠ 0` and `k² < 1`, the real roots of the characteristic polynomial of the shifted
operator matrix are precisely the shifted Lamé eigenvalues `2h − ν(ν + 1)k²`. -/
theorem _root_.Polynomial.Sequence.eval_charpoly_eq_zero_iff_exists_isLamePolynomial
    (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) (H : ℝ) :
    M.charpoly.eval H = 0 ↔
      ∃ P, IsLamePolynomial ν k ((H + ν * (ν + 1 : ℝ) * k ^ 2) / 2) s c d P := by
  rw [← IsRoot.def, Matrix.isRoot_charpoly_iff_exists_mulVec_eq_smul]
  constructor
  · rintro ⟨A, hA, he⟩
    exact ⟨_, S.isLamePolynomial_sum_of_mulVec_eq_smul hM hk₀ hk hA he⟩
  · rintro ⟨P, hP⟩
    obtain ⟨A, hA, he, -⟩ :=
      S.exists_mulVec_eq_smul_of_isLamePolynomial hM
        (S.two_mul_add_lameTypeDegree_eq_of_represents hM hk₀).ge hP
    refine ⟨A, hA, he.trans ?_⟩
    congr 1
    ring

end

/-! ### The basis `½, T₁(2ξ − 1), T₂(2ξ − 1), …` -/

/-- The polynomial `½` for `q = 0` and `T_q(2ξ − 1)` for `q ≥ 1`; at `ξ = sn²(z)` it is
`½` or `cos 2qφ`, `φ = π/2 − am z`. -/
private def lameUBasis (q : ℕ) : ℝ[X] :=
  (if q = 0 then 1 / 2 else 1 : ℝ) • (T ℝ q).comp (2 * X - 1)

private theorem lameUBasis_zero : lameUBasis 0 = (1 / 2 : ℝ) • 1 := by
  simp [lameUBasis]

private theorem lameUBasis_succ (q : ℕ) :
    lameUBasis (q + 1) = (T ℝ (q + 1)).comp (2 * X - 1) := by
  simp [lameUBasis]

private theorem leadingCoeff_lameUBasis_ne_zero (q : ℕ) : (lameUBasis q).leadingCoeff ≠ 0 := by
  have h : (2 * X - 1 : ℝ[X]).natDegree = 1 := by compute_degree!
  have hT : (T ℝ q).leadingCoeff ≠ 0 := by simp
  rw [lameUBasis, smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_comp (by rw [h]; norm_num)]
  refine mul_ne_zero (by split_ifs <;> norm_num) (mul_ne_zero hT (pow_ne_zero _ ?_))
  rw [leadingCoeff, h]
  simp [coeff_one]

private theorem natDegree_lameUBasis (q : ℕ) : (lameUBasis q).natDegree = q := by
  have h : (2 * X - 1 : ℝ[X]).natDegree = 1 := by compute_degree!
  rw [lameUBasis, smul_eq_C_mul, natDegree_C_mul (by split_ifs <;> norm_num), natDegree_comp, h,
    Chebyshev.natDegree_T]
  simp

/-- The polynomials `lameUBasis q` as a sequence of polynomials of degrees `0, 1, 2, …`. -/
private def lameUSeq : Polynomial.Sequence ℝ where
  elems' := lameUBasis
  degree_eq' q := by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.1 (leadingCoeff_lameUBasis_ne_zero q)),
      natDegree_lameUBasis]

private theorem lameUSeq_apply (q : ℕ) : lameUSeq q = lameUBasis q := (rfl)

/-- The shifted operator on the basis `lameUBasis`: the column `q` of `M`. -/
private theorem lameUOperator_lameUBasis (ν k : ℝ) (q : ℕ) :
    shiftedLamePolynomialOperator ν k false false false (lameUBasis q) =
      lameGamma ν k (q + 1) • lameUBasis (q + 1) + lameBeta k q • lameUBasis q +
        if q = 0 then 0 else lameAlpha ν k (q - 1) • lameUBasis (q - 1) := by
  rcases q with _ | _ | q
  · -- `T_{-1} = T_1`, and the factor `½` of the constant term.
    have key := shiftedLamePolynomialOperator_chebyshevT_comp ν k 0
    simp only [Int.cast_zero, zero_add, zero_sub, Chebyshev.T_neg_one, Chebyshev.T_zero,
      Chebyshev.T_one, one_comp] at key
    rw [lameUBasis_zero, map_smul, key, lameUBasis_succ, lameGamma_def, lameBeta_def]
    simp only [ite_true, add_zero, Nat.cast_zero, zero_add, Nat.cast_one, Chebyshev.T_one,
      X_comp]
    module
  · have key := shiftedLamePolynomialOperator_chebyshevT_comp ν k 1
    simp only [Int.cast_one, sub_self, Chebyshev.T_zero, one_comp] at key
    simp only [lameUBasis_succ, lameUBasis_zero, Nat.cast_zero, zero_add, Nat.cast_one,
      one_ne_zero, ite_false, Nat.sub_self, lameAlpha_zero, lameGamma_def, lameBeta_def, key]
    norm_num
    module
  · have key := shiftedLamePolynomialOperator_chebyshevT_comp ν k ((q + 1 : ℕ) + 1)
    simp only [lameUBasis_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, lameGamma_def, lameBeta_def,
      lameAlpha_of_ne_zero _ _ (Nat.succ_ne_zero q), key]
    push_cast
    rw [add_sub_cancel_right, show (q : ℤ) + 2 + 1 = q + 1 + 1 + 1 by ring]
    module

/-- The polynomial `½A₀ + Σ_{p=1}^{n} A_{2p} T_p(2ξ − 1)` with the coordinates `A_{2p} = A p`. -/
private def lameUSum (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ[X] :=
  Fintype.linearCombination ℝ fun i : Fin (n + 1) ↦ lameUBasis i

private theorem lameUSum_apply (n : ℕ) (A : Fin (n + 1) → ℝ) :
    lameUSum n A = ∑ i, A i • lameUBasis i :=
  Fintype.linearCombination_apply ℝ _ A

private theorem lameUMatrix_represents (k : ℝ) (n : ℕ) :
    (lameUMatrix (2 * n) k n).Represents (fun i : Fin (n + 1) ↦ lameUSeq i)
      (shiftedLamePolynomialOperator ((2 * n : ℕ) : ℝ) k false false false) := by
  rw [lameUMatrix_def]
  push_cast
  exact jacobiMatrix_represents _ _ _ (v := lameUSeq)
    (fun j _ ↦ by simpa only [lameUSeq_apply] using lameUOperator_lameUBasis (2 * n) k j)
    (by rw [lameGamma_two_mul_add_one, zero_smul])

/-- The value at `ξ = sn²(z)` of `lameUSum n A`, in Chebyshev form (DLMF 29.15.43). -/
private theorem eval_lameUSum (n : ℕ) (A : Fin (n + 1) → ℝ) (x : ℝ) :
    (lameUSum n A).eval (x ^ 2) =
      A 0 / 2 + ∑ p : Fin n, A p.succ * (T ℝ (2 * ((p : ℕ) + 1) : ℤ)).eval x := by
  have hT (q : ℕ) : ((T ℝ q).comp (2 * X - 1)).eval (x ^ 2) = (T ℝ (2 * q : ℤ)).eval x := by
    rw [show (2 * q : ℤ) = q * 2 by ring, Chebyshev.T_mul, Chebyshev.T_two, eval_comp, eval_comp]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_one, eval_pow]
  rw [lameUSum_apply, eval_finsetSum, Fin.sum_univ_succ]
  simp only [lameUBasis, eval_smul, hT, smul_eq_mul]
  simp only [Fin.val_zero, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    one_mul, ite_true, Nat.cast_zero, mul_zero, Chebyshev.T_zero, eval_one, Nat.cast_add,
    Nat.cast_one]
  ring

/-- The value at `ξ = sn²(z)` of `lameUSum n A`, in Chebyshev form and in Fourier form
`½A₀ + Σ_{p=1}^{n} A_{2p} cos 2pφ`, `φ = π/2 − am z` (DLMF 29.15.1, 29.15.43). -/
private theorem eval_lameUSum_jacobiSn (n : ℕ) (A : Fin (n + 1) → ℝ) (k z : ℝ) :
    (lameUSum n A).eval (jacobiSn k z ^ 2) =
        A 0 / 2 + ∑ p : Fin n, A p.succ * (T ℝ (2 * ((p : ℕ) + 1) : ℤ)).eval (jacobiSn k z) ∧
      (lameUSum n A).eval (jacobiSn k z ^ 2) =
        A 0 / 2 +
          ∑ p : Fin n, A p.succ * Real.cos (2 * ((p : ℕ) + 1) * (π / 2 - jacobiAm k z)) := by
  refine ⟨eval_lameUSum n A _, ?_⟩
  rw [eval_lameUSum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [TauCeti.Real.jacobiSn_def, ← Real.cos_pi_div_two_sub, Chebyshev.T_real_cos]
  push_cast
  ring_nf

/-! ### Eigenvectors and eigenvalues of `M` -/

variable {k : ℝ}

/-- **An eigenvector of `M` gives a Lamé polynomial of type `u`** (DLMF 29.15.1–29.15.7,
29.15.43). Let `k ≠ 0`, `k² < 1`, and let `(A₀, A₂, …, A_{2n})`, here `A p = A_{2p}`, be a nonzero
vector with `M A = H A` for `M = lameUMatrix (2n) k n`. Then there is a Lamé polynomial `P(sn²)` of
type `u` and order `2n` with eigenvalue `h = (H + 2n(2n + 1)k²)/2`, and
`P(sn² z) = ½A₀ + Σ_{p=1}^{n} A_{2p} T_{2p}(sn z) = ½A₀ + Σ_{p=1}^{n} A_{2p} cos 2pφ`
with `φ = π/2 − am z`. -/
theorem exists_isLamePolynomial_of_lameUMatrix_mulVec_eq_smul (hk₀ : k ≠ 0) (hk : k ^ 2 < 1)
    {n : ℕ} {H : ℝ} {A : Fin (n + 1) → ℝ} (hA : A ≠ 0)
    (hMA : lameUMatrix (2 * n) k n *ᵥ A = H • A) :
    ∃ P : ℝ[X], IsLamePolynomial (2 * n) k ((H + 2 * n * (2 * n + 1) * k ^ 2) / 2)
        false false false P ∧
      ∀ z, P.eval (jacobiSn k z ^ 2) =
          A 0 / 2 + ∑ p : Fin n, A p.succ * (T ℝ (2 * ((p : ℕ) + 1) : ℤ)).eval (jacobiSn k z) ∧
        P.eval (jacobiSn k z ^ 2) =
          A 0 / 2 +
            ∑ p : Fin n, A p.succ * Real.cos (2 * ((p : ℕ) + 1) * (π / 2 - jacobiAm k z)) := by
  refine ⟨lameUSum n A, ?_, eval_lameUSum_jacobiSn n A k⟩
  rw [lameUSum_apply]
  simpa only [lameUSeq_apply, Nat.cast_mul, Nat.cast_ofNat] using
    lameUSeq.isLamePolynomial_sum_of_mulVec_eq_smul
      (lameUMatrix_represents k n) hk₀ hk hA hMA

/-- **A Lamé polynomial of type `u` gives an eigenvector of `M`** (DLMF 29.15.1–29.15.7, 29.15.43),
the converse of `exists_isLamePolynomial_of_lameUMatrix_mulVec_eq_smul`. Let `P` be a Lamé
polynomial of type `u` and order `2n` with eigenvalue `h`, for any real `k`. Then there is a nonzero
vector `(A₀, A₂, …, A_{2n})`, here `A p = A_{2p}`, with `M A = (2h − 2n(2n + 1)k²) A` for
`M = lameUMatrix (2n) k n`, whose entries are the Fourier coefficients of `P`:
`P(sn² z) = ½A₀ + Σ_{p=1}^{n} A_{2p} T_{2p}(sn z) = ½A₀ + Σ_{p=1}^{n} A_{2p} cos 2pφ`
with `φ = π/2 − am z`. -/
theorem exists_lameUMatrix_mulVec_eq_smul_of_isLamePolynomial {n : ℕ} {h : ℝ}
    {P : ℝ[X]} (hP : IsLamePolynomial (2 * n) k h false false false P) :
    ∃ A : Fin (n + 1) → ℝ, A ≠ 0 ∧
      lameUMatrix (2 * n) k n *ᵥ A = (2 * h - 2 * n * (2 * n + 1) * k ^ 2) • A ∧
      ∀ z, P.eval (jacobiSn k z ^ 2) =
          A 0 / 2 + ∑ p : Fin n, A p.succ * (T ℝ (2 * ((p : ℕ) + 1) : ℤ)).eval (jacobiSn k z) ∧
        P.eval (jacobiSn k z ^ 2) =
          A 0 / 2 +
            ∑ p : Fin n, A p.succ * Real.cos (2 * ((p : ℕ) + 1) * (π / 2 - jacobiAm k z)) := by
  obtain ⟨A, hA, he, rfl⟩ :=
    lameUSeq.exists_mulVec_eq_smul_of_isLamePolynomial
      (lameUMatrix_represents k n) (by simp [lameTypeDegree_def]) hP
  refine ⟨A, hA, ?_, ?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using he
  · simpa only [lameUSum_apply, lameUSeq_apply] using eval_lameUSum_jacobiSn n A k

/-- **The eigenvalues of `M` are the Lamé eigenvalues of type `u`** (DLMF 29.15.7): for `k ≠ 0` and
`k² < 1`, a real `H` is a root of the characteristic polynomial of `lameUMatrix (2n) k n` exactly
when `(H + 2n(2n + 1)k²)/2` is the eigenvalue of a Lamé polynomial of type `u` and order `2n`. -/
theorem eval_charpoly_lameUMatrix_eq_zero_iff (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) (n : ℕ) (H : ℝ) :
    (lameUMatrix (2 * n) k n).charpoly.eval H = 0 ↔
      ∃ P, IsLamePolynomial (2 * n) k ((H + 2 * n * (2 * n + 1) * k ^ 2) / 2)
        false false false P := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    lameUSeq.eval_charpoly_eq_zero_iff_exists_isLamePolynomial
      (lameUMatrix_represents k n) hk₀ hk H

/-- Let `k ≠ 0`, `k² < 1` and `ν = 2n + s + c + d`. Suppose that for each Lamé eigenvalue
`h` of order `ν` and type `(s, c, d)`, the number `2h − shift` is a characteristic root of the
`(n + 1) × (n + 1)` matrix `M`. Then these eigenvalues have an increasing enumeration
`e₀ < ⋯ < e_n` and the characteristic polynomial is `∏ₘ (X − (2eₘ − shift))`. -/
theorem exists_strictMono_charpoly_eq_prod_of_isLamePolynomial (hk₀ : k ≠ 0) (hk : k ^ 2 < 1)
    {s c d : Bool} {ν n : ℕ} (hm : 2 * n + lameTypeDegree s c d = ν)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (shift : ℝ)
    (hroot : ∀ H, (∃ P, IsLamePolynomial ν k ((H + shift) / 2) s c d P) →
      M.charpoly.eval H = 0) :
    ∃ e : Fin (n + 1) → ℝ, StrictMono e ∧
      Set.range e = {h : ℝ | ∃ P, IsLamePolynomial ν k h s c d P} ∧
      M.charpoly = ∏ m, (X - C (2 * e m - shift)) := by
  obtain ⟨e, he, hrange⟩ := exists_strictMono_range_eq_setOf_isLamePolynomial hk₀ hk hm
  refine ⟨e, he, hrange, ?_⟩
  -- A monic polynomial of degree `n + 1` with `n + 1` distinct roots `H_m` is `∏ (X - H_m)`.
  refine eq_prod_X_sub_C_of_monic_of_isRoot (Matrix.charpoly_monic _)
    (by simp [Matrix.charpoly_natDegree_eq_dim])
    (fun i _ j _ hij ↦ he.injective (by simpa using hij)) fun m _ ↦ ?_
  apply hroot
  rw [show (2 * e m - shift + shift) / 2 = e m by ring]
  exact hrange.subset (Set.mem_range_self m)

/-- **The characteristic polynomial of `M`** (DLMF 29.15.3, 29.15.7): for `k ≠ 0` and `k² < 1`, if
`e₀ < ⋯ < e_n` are the eigenvalues of the Lamé polynomials of type `u` and order `2n`, then the
characteristic polynomial of `lameUMatrix (2n) k n` is `∏_{m=0}^{n} (X − H_m)` with
`H_m = 2e_m − 2n(2n + 1)k²`. In particular its roots are real and simple. -/
theorem exists_strictMono_charpoly_lameUMatrix_eq_prod (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) (n : ℕ) :
    ∃ e : Fin (n + 1) → ℝ, StrictMono e ∧
      Set.range e = {h : ℝ | ∃ P, IsLamePolynomial (2 * n) k h false false false P} ∧
      (lameUMatrix (2 * n) k n).charpoly =
        ∏ m, (X - C (2 * e m - 2 * n * (2 * n + 1) * k ^ 2)) :=
  exists_strictMono_charpoly_eq_prod_of_isLamePolynomial hk₀ hk
    (by simp [lameTypeDegree_def]) _ _
    (fun H ↦ (eval_charpoly_lameUMatrix_eq_zero_iff hk₀ hk n H).2)

end TauCeti
