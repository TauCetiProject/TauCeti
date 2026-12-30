/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Permutation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Constructions.Pi.Sum

/-!
# De Bruijn's integration formulas

## Paired columns

Let `φ i`, `ψ i`, for `i < 2 N`, be functions on a sigma-finite measure space. For points
`x 0, …, x (N - 1)`, consider the determinant of size `2 N` whose row `i` is

`φ i (x 0), ψ i (x 0), φ i (x 1), ψ i (x 1), …, φ i (x (N - 1)), ψ i (x (N - 1))`.

Its integral over all `N` points is `N!` times the Pfaffian of the `2 N × 2 N` alternating matrix of
the integrals `∫ x, φ i x * ψ k x - φ k x * ψ i x ∂μ`. Only the integrability of these skew
products is needed, not that of the single products `φ i * ψ k`. With `ψ i` the derivative of `φ i`
this is the integral that turns the partition function of a symplectic random matrix ensemble into
a Pfaffian, as Andréief's identity turns that of a unitary ensemble into a determinant.

## A determinant times a Pfaffian

Let `φ i`, `i < 2 N`, be functions on a sigma-finite measure space and let `S` be an antisymmetric
kernel such that the products `φ i x * S x y * φ k y` are integrable in `(x, y)` for `i ≠ k`. Then
the integral over `2 N` points of `det [φ i (x j)] * pf [S (x i) (x j)]` is `(2 N)!` times the
Pfaffian of the matrix of the double integrals `∫∫ φ i x * S x y * φ k y`. With
`S x y = sign (y - x)`, this is the integral that turns the partition function of an orthogonal
random matrix ensemble into a Pfaffian.

## Main results

* `MeasureTheory.integrable_det_fromCols_interleave`: the determinant is integrable.
* `MeasureTheory.integral_det_fromCols_interleave`: de Bruijn's formula for paired columns.
* `MeasureTheory.transpose_of_integral_mul_mul_eq_neg`: the matrix of the double integrals is
  skew-symmetric.
* `MeasureTheory.integrable_det_mul_pfaffian`, `MeasureTheory.integral_det_mul_pfaffian`: the
  integrability and de Bruijn's formula for a determinant times a Pfaffian.

## References

* N. G. de Bruijn, *On some multiple integrals involving determinants*, J. Indian Math. Soc. 19
  (1955), 133–151.
-/

public section

open Finset Matrix TauCeti

namespace MeasureTheory

variable {N : ℕ} {E 𝕜 : Type*} [RCLike 𝕜] {φ ψ : Fin (2 * N) → E → 𝕜}

/-- The determinant with columns `φ (x j), ψ (x j)` is, up to the factor `2 ^ N`, a signed sum of
products of functions of one variable. -/
private theorem det_eq_inv_two_pow_mul_sum (x : Fin N → E) :
    ((fromCols (of fun i j ↦ φ i (x j)) (of fun i j ↦ ψ i (x j))).submatrix id
        (finSumFinInterleaveEquiv N).symm).det =
      (2 ^ N)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * N)), ((σ.sign : ℤ) : 𝕜) *
        ∏ j, (φ (σ (finSumFinInterleaveEquiv N (.inl j))) (x j) *
            ψ (σ (finSumFinInterleaveEquiv N (.inr j))) (x j) -
          φ (σ (finSumFinInterleaveEquiv N (.inr j))) (x j) *
            ψ (σ (finSumFinInterleaveEquiv N (.inl j))) (x j)) := by
  rw [eq_inv_mul_iff_mul_eq₀ (by positivity),
    two_pow_mul_det_fromCols_submatrix_finSumFinInterleaveEquiv]
  simp only [of_apply]

variable [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]

/-- If the skew products `φ i * ψ k - φ k * ψ i` are integrable, then the determinant of size `2 N`
with columns `φ · (x 0), ψ · (x 0), …, φ · (x (N - 1)), ψ · (x (N - 1))` is integrable in
`x : Fin N → E`. -/
theorem integrable_det_fromCols_interleave
    (h : ∀ i k, Integrable (fun x ↦ φ i x * ψ k x - φ k x * ψ i x) μ) :
    Integrable (fun x : Fin N → E ↦
      ((fromCols (of fun i j ↦ φ i (x j)) (of fun i j ↦ ψ i (x j))).submatrix id
        (finSumFinInterleaveEquiv N).symm).det) (Measure.pi fun _ ↦ μ) := by
  simp only [det_eq_inv_two_pow_mul_sum]
  exact (integrable_finsetSum _ fun σ _ ↦
    (Integrable.fintype_prod fun j ↦ h (σ (finSumFinInterleaveEquiv N (.inl j)))
      (σ (finSumFinInterleaveEquiv N (.inr j)))).const_mul _).const_mul _

/-- **De Bruijn's formula.** If the skew products `φ i * ψ k - φ k * ψ i` are integrable, then the
integral over `x : Fin N → E` of the determinant of size `2 N` with columns
`φ · (x 0), ψ · (x 0), …, φ · (x (N - 1)), ψ · (x (N - 1))` is `N!` times the Pfaffian of the matrix
of the integrals `∫ x, φ i x * ψ k x - φ k x * ψ i x ∂μ`. -/
theorem integral_det_fromCols_interleave
    (h : ∀ i k, Integrable (fun x ↦ φ i x * ψ k x - φ k x * ψ i x) μ) :
    ∫ x : Fin N → E, ((fromCols (of fun i j ↦ φ i (x j)) (of fun i j ↦ ψ i (x j))).submatrix id
        (finSumFinInterleaveEquiv N).symm).det ∂Measure.pi (fun _ ↦ μ) =
      N.factorial * (of fun i k ↦ ∫ x, φ i x * ψ k x - φ k x * ψ i x ∂μ).pfaffian := by
  set A : Matrix (Fin (2 * N)) (Fin (2 * N)) 𝕜 :=
    of fun i k ↦ ∫ x, φ i x * ψ k x - φ k x * ψ i x ∂μ with hA
  have hAt : Aᵀ = -A := by
    ext i k
    simp only [hA, transpose_apply, Matrix.neg_apply, of_apply, ← integral_neg, neg_sub]
  simp only [det_eq_inv_two_pow_mul_sum]
  rw [integral_const_mul, inv_mul_eq_iff_eq_mul₀ (by positivity), ← mul_assoc,
    ← sum_sign_mul_prod_eq_two_pow_mul_factorial_mul_pfaffian hAt,
    integral_finsetSum _ fun σ _ ↦ (Integrable.fintype_prod fun j ↦
      h (σ (finSumFinInterleaveEquiv N (.inl j)))
        (σ (finSumFinInterleaveEquiv N (.inr j)))).const_mul _]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod fun j y ↦
    φ (σ (finSumFinInterleaveEquiv N (.inl j))) y * ψ (σ (finSumFinInterleaveEquiv N (.inr j))) y -
      φ (σ (finSumFinInterleaveEquiv N (.inr j))) y * ψ (σ (finSumFinInterleaveEquiv N (.inl j))) y]
  simp only [hA, of_apply]

/-! ### A determinant times a Pfaffian -/

omit [MeasurableSpace E] in
/-- Up to the factor `2 ^ N * N!`, the product of a determinant and a Pfaffian is a sum over the
relabellings of the points of products over the pairs of points. -/
private theorem two_pow_mul_det_mul_pfaffian (φ : Fin (2 * N) → E → 𝕜) {S : E → E → 𝕜}
    (hS : ∀ x y, S y x = -S x y) (x : Fin (2 * N) → E) :
    2 ^ N * N.factorial * ((of fun i j ↦ φ i (x j)).det * (of fun i j ↦ S (x i) (x j)).pfaffian) =
      ∑ σ : Equiv.Perm (Fin (2 * N)), ∑ τ : Equiv.Perm (Fin (2 * N)), ((τ.sign : ℤ) : 𝕜) * ∏ j,
        (φ (τ (finSumFinInterleaveEquiv N (.inl j))) (x (σ (finSumFinInterleaveEquiv N (.inl j)))) *
          S (x (σ (finSumFinInterleaveEquiv N (.inl j))))
            (x (σ (finSumFinInterleaveEquiv N (.inr j)))) *
          φ (τ (finSumFinInterleaveEquiv N (.inr j)))
            (x (σ (finSumFinInterleaveEquiv N (.inr j))))) := by
  have hSt : (of fun i j ↦ S (x i) (x j))ᵀ = -of fun i j ↦ S (x i) (x j) := by
    ext i j
    exact hS _ _
  rw [mul_left_comm, ← sum_sign_mul_prod_eq_two_pow_mul_factorial_mul_pfaffian hSt, Finset.mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  -- The sign of `σ` turns the determinant into that at the relabelled points.
  rw [← mul_assoc, mul_comm (det _), ← det_permute', det_apply', sum_mul]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [mul_assoc, ← (finSumFinInterleaveEquiv N).prod_comp, Fintype.prod_sum_type,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun j _ ↦ ?_)
  simp only [submatrix_apply, of_apply, id]
  ring

omit [SigmaFinite μ] in
/-- For an s-finite measure `μ` and an antisymmetric kernel `S`, the matrix of the integrals
`∫ φ i x * S x y * φ k y ∂(μ × μ)` is skew-symmetric. -/
theorem transpose_of_integral_mul_mul_eq_neg [SFinite μ] {ι : Type*} (φ : ι → E → 𝕜) {S : E → E → 𝕜}
    (hS : ∀ x y, S y x = -S x y) : (of fun i k ↦ ∫ p : E × E, φ i p.1 * S p.1 p.2 *
    φ k p.2 ∂μ.prod μ)ᵀ = -of fun i k ↦ ∫ p : E × E, φ i p.1 * S p.1 p.2 * φ k p.2 ∂μ.prod μ := by
  ext i k
  simp only [transpose_apply, Matrix.neg_apply, of_apply]
  rw [← integral_prod_swap, ← integral_neg]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [Prod.fst_swap, Prod.snd_swap, hS p.1 p.2]
  ring

/-- The products over the pairs of points in the expansion `two_pow_mul_det_mul_pfaffian` are
integrable. The two functions of a pair have different indices. -/
private theorem integrable_prod_pair {S : E → E → 𝕜}
    (h : ∀ i k, i ≠ k → Integrable (fun p : E × E ↦ φ i p.1 * S p.1 p.2 * φ k p.2) (μ.prod μ))
    (τ : Equiv.Perm (Fin (2 * N))) :
    Integrable (fun p : Fin N → E × E ↦ ∏ j, φ (τ (finSumFinInterleaveEquiv N (.inl j))) (p j).1 *
      S (p j).1 (p j).2 * φ (τ (finSumFinInterleaveEquiv N (.inr j))) (p j).2)
      (Measure.pi fun _ ↦ μ.prod μ) :=
  Integrable.fintype_prod fun _ ↦
    h _ _ (((finSumFinInterleaveEquiv N).trans τ).injective.ne Sum.inl_ne_inr)

/-- The terms of the expansion `two_pow_mul_det_mul_pfaffian` are integrable. -/
private theorem integrable_sign_mul_prod {S : E → E → 𝕜}
    (h : ∀ i k, i ≠ k → Integrable (fun p : E × E ↦ φ i p.1 * S p.1 p.2 * φ k p.2) (μ.prod μ))
    (σ τ : Equiv.Perm (Fin (2 * N))) :
    Integrable (fun x : Fin (2 * N) → E ↦ ((τ.sign : ℤ) : 𝕜) * ∏ j,
      (φ (τ (finSumFinInterleaveEquiv N (.inl j))) (x (σ (finSumFinInterleaveEquiv N (.inl j)))) *
        S (x (σ (finSumFinInterleaveEquiv N (.inl j))))
          (x (σ (finSumFinInterleaveEquiv N (.inr j)))) *
        φ (τ (finSumFinInterleaveEquiv N (.inr j)))
          (x (σ (finSumFinInterleaveEquiv N (.inr j)))))) (Measure.pi fun _ ↦ μ) :=
  ((measurePreserving_pi_pair ((finSumFinInterleaveEquiv N).trans σ)
    fun _ ↦ μ).integrable_comp_of_integrable (integrable_prod_pair h τ)).const_mul _

/-- If `μ` is σ-finite, `S` is antisymmetric and the products `φ i x * S x y * φ k y`, `i ≠ k`, are
integrable for `μ × μ`, then `det [φ i (x j)] * pf [S (x i) (x j)]` is integrable in
`x : Fin (2 * N) → E` for the product measure. -/
theorem integrable_det_mul_pfaffian {S : E → E → 𝕜} (hS : ∀ x y, S y x = -S x y)
    (h : ∀ i k, i ≠ k → Integrable (fun p : E × E ↦ φ i p.1 * S p.1 p.2 * φ k p.2) (μ.prod μ)) :
    Integrable (fun x : Fin (2 * N) → E ↦ (of fun i j ↦ φ i (x j)).det *
      (of fun i j ↦ S (x i) (x j)).pfaffian) (Measure.pi fun _ ↦ μ) := by
  have hc : (2 ^ N * N.factorial : 𝕜) ≠ 0 := by positivity
  refine (integrable_const_mul_iff hc.isUnit _).1 ?_
  simp only [two_pow_mul_det_mul_pfaffian φ hS]
  exact integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦
    integrable_sign_mul_prod h σ τ

/-- **De Bruijn's formula for a determinant times a Pfaffian.** Let `μ` be σ-finite, let `S` be
antisymmetric and let the products `φ i x * S x y * φ k y`, `i ≠ k`, be integrable for `μ × μ`. Then
the integral over `x : Fin (2 * N) → E` of `det [φ i (x j)] * pf [S (x i) (x j)]` is `(2 * N)!`
times the Pfaffian of the matrix of the integrals `∫ φ i x * S x y * φ k y ∂(μ × μ)`. -/
theorem integral_det_mul_pfaffian {S : E → E → 𝕜} (hS : ∀ x y, S y x = -S x y)
    (h : ∀ i k, i ≠ k → Integrable (fun p : E × E ↦ φ i p.1 * S p.1 p.2 * φ k p.2) (μ.prod μ)) :
    ∫ x : Fin (2 * N) → E, (of fun i j ↦ φ i (x j)).det * (of fun i j ↦ S (x i) (x j)).pfaffian
        ∂Measure.pi (fun _ ↦ μ) =
      (2 * N).factorial *
        (of fun i k ↦ ∫ p : E × E, φ i p.1 * S p.1 p.2 * φ k p.2 ∂μ.prod μ).pfaffian := by
  set A : Matrix (Fin (2 * N)) (Fin (2 * N)) 𝕜 :=
    of fun i k ↦ ∫ p : E × E, φ i p.1 * S p.1 p.2 * φ k p.2 ∂μ.prod μ
  have hAt : Aᵀ = -A := transpose_of_integral_mul_mul_eq_neg φ hS
  have hterm (σ τ : Equiv.Perm (Fin (2 * N))) : ∫ x : Fin (2 * N) → E, ∏ j,
      (φ (τ (finSumFinInterleaveEquiv N (.inl j))) (x (σ (finSumFinInterleaveEquiv N (.inl j)))) *
        S (x (σ (finSumFinInterleaveEquiv N (.inl j))))
          (x (σ (finSumFinInterleaveEquiv N (.inr j)))) *
        φ (τ (finSumFinInterleaveEquiv N (.inr j)))
          (x (σ (finSumFinInterleaveEquiv N (.inr j))))) ∂Measure.pi (fun _ ↦ μ) =
      ∏ j, A (τ (finSumFinInterleaveEquiv N (.inl j)))
        (τ (finSumFinInterleaveEquiv N (.inr j))) := by
    have hmp := measurePreserving_pi_pair ((finSumFinInterleaveEquiv N).trans σ) fun _ ↦ μ
    refine (hmp.hasLaw.integral_comp (integrable_prod_pair h τ).aestronglyMeasurable).trans ?_
    exact integral_fintype_prod_eq_prod fun j (p : E × E) ↦
      φ (τ (finSumFinInterleaveEquiv N (.inl j))) p.1 * S p.1 p.2 *
        φ (τ (finSumFinInterleaveEquiv N (.inr j))) p.2
  have hc : (2 ^ N * N.factorial : 𝕜) ≠ 0 := by positivity
  refine mul_left_cancel₀ hc ?_
  rw [← integral_const_mul, mul_left_comm,
    ← sum_sign_mul_prod_eq_two_pow_mul_factorial_mul_pfaffian hAt]
  simp only [two_pow_mul_det_mul_pfaffian φ hS]
  have hint := integrable_sign_mul_prod h
  refine (integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint σ τ).trans ?_
  have hσ (σ : Equiv.Perm (Fin (2 * N))) := (integral_finsetSum univ fun τ _ ↦ hint σ τ).trans
    (sum_congr rfl fun τ _ ↦ (integral_const_mul _ _).trans (congrArg _ (hterm σ τ)))
  refine (sum_congr rfl fun σ _ ↦ hσ σ).trans ?_
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end MeasureTheory
