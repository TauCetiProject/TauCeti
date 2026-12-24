/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Minor
public import TauCeti.Probability.Determinantal.Kernel.Fredholm
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.Determinant.AddSmulOne
import TauCeti.MeasureTheory.Integral.Determinant.Andreief

/-!
# Fredholm determinants of finite-rank kernels

For a finite-rank kernel `K(x, y) = ∑ₖ φₖ(x) ψₖ(y)` whose products `φᵢ ψⱼ` are integrable, the
Fredholm determinant is the determinant of a finite matrix (`TauCeti.fredholmDet_sum_mul`):

`det(I - K) = det (1 - [∫ φᵢ ψⱼ dμ]ᵢⱼ)`.

By the Cauchy–Binet formula the `n`-th kernel determinant is the sum over the `n`-element sets `T`
of indices of the products `det [φ_t(x_i)] det [ψ_t(x_j)]`, `t ∈ T`, and Andréief's identity
integrates each product to `n!` times the principal minor of the matrix `[∫ φᵢ ψⱼ dμ]` on `T`
(`TauCeti.integral_det_submatrix_sum_mul`). The Fredholm series is then the expansion of
`det (1 - [∫ φᵢ ψⱼ dμ])` into principal minors.

## Main results

* `TauCeti.integral_det_submatrix_sum_mul`: the integrated kernel determinants of a finite-rank
  kernel are sums of principal minors.
* `TauCeti.fredholmDet_sum_mul`: the Fredholm determinant of a finite-rank kernel is the
  determinant of a finite matrix.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §3.4.
* B. Simon, *Trace Ideals and Their Applications*, 2nd ed., Mathematical Surveys and Monographs 120,
  AMS, 2005, Chapter 5.
-/

public section

open MeasureTheory Matrix Finset

namespace TauCeti

variable {S 𝕜 ι : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
  [Fintype ι] [DecidableEq ι] {φ ψ : ι → S → 𝕜}

/-- **Integrated kernel determinants of a finite-rank kernel.** If the products `φᵢ ψⱼ` are
integrable, then for `K(x, y) = ∑ₖ φₖ(x) ψₖ(y)` the integral of `det [K(xₐ, x_b)]` over `n`-tuples
is `n!` times the sum of the principal minors of size `n` of the matrix `[∫ φᵢ ψⱼ dμ]`. -/
theorem integral_det_submatrix_sum_mul (h : ∀ i j, Integrable (fun x ↦ φ i x * ψ j x) μ) (n : ℕ) :
    ∫ x : Fin n → S, ((Matrix.of fun x y ↦ ∑ k, φ k x * ψ k y).submatrix x x).det
      ∂(Measure.pi fun _ ↦ μ) =
      n.factorial * ∑ s ∈ powersetCard n univ,
        (Matrix.of fun i j ↦ ∫ x, φ i x * ψ j x ∂μ).principalMinor s := by
  let e := Fintype.equivFin ι
  let _ : LinearOrder ι := LinearOrder.lift' e e.injective
  have hG (T : Set.powersetCard ι n) (i j : Fin n) :=
    h (Set.powersetCard.ofFinEmbEquiv.symm T i) (Set.powersetCard.ofFinEmbEquiv.symm T j)
  have hdet (x : Fin n → S) : ((Matrix.of fun x y ↦ ∑ k, φ k x * ψ k y).submatrix x x).det =
      ∑ T : Set.powersetCard ι n,
        (Matrix.of fun i j ↦ φ (Set.powersetCard.ofFinEmbEquiv.symm T i) (x j)).det *
          (Matrix.of fun i j ↦ ψ (Set.powersetCard.ofFinEmbEquiv.symm T i) (x j)).det := by
    have hmul : Matrix.of (fun x y ↦ ∑ k, φ k x * ψ k y) =
        Matrix.of (fun x k ↦ φ k x) * Matrix.of ψ := by
      ext x y
      simp [Matrix.mul_apply]
    rw [hmul, det_submatrix_mul_eq_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← det_transpose]
    rfl
  simp_rw [hdet]
  rw [integral_finsetSum _ fun T _ ↦ integrable_det_mul_det (hG T), Finset.mul_sum]
  have hminor (T : Set.powersetCard ι n) :
      ∫ x : Fin n → S, (Matrix.of fun i j ↦ φ (Set.powersetCard.ofFinEmbEquiv.symm T i) (x j)).det *
          (Matrix.of fun i j ↦ ψ (Set.powersetCard.ofFinEmbEquiv.symm T i) (x j)).det
        ∂(Measure.pi fun _ ↦ μ) =
      n.factorial * (Matrix.of fun i j ↦ ∫ x, φ i x * ψ j x ∂μ).principalMinor T.val := by
    rw [integral_det_mul_det (hG T), Fintype.card_fin, principalMinor_def]
    congr 1
    refine det_submatrix_eq_of_range_eq (Set.powersetCard.ofFinEmbEquiv.symm T).injective
      (s := (T.val : Set ι)) ?_ (Matrix.of fun i j ↦ ∫ x, φ i x * ψ j x ∂μ)
    ext i
    exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T i
  simp_rw [hminor]
  exact (Finset.sum_subtype (powersetCard n univ) (p := (· ∈ Set.powersetCard ι n))
    (fun s ↦ by simp [Set.powersetCard.mem_iff])
    fun s ↦ (n.factorial : 𝕜) * principalMinor _ s).symm

/-- **The Fredholm determinant of a finite-rank kernel.** If the products `φᵢ ψⱼ` are integrable,
then for `K(x, y) = ∑ₖ φₖ(x) ψₖ(y)`, `det(I - K) = det (1 - [∫ φᵢ ψⱼ dμ])`. -/
theorem fredholmDet_sum_mul (h : ∀ i j, Integrable (fun x ↦ φ i x * ψ j x) μ) :
    fredholmDet (fun x y ↦ ∑ k, φ k x * ψ k y) μ =
      (1 - Matrix.of fun i j ↦ ∫ x, φ i x * ψ j x ∂μ).det := by
  rw [sub_eq_neg_add, ← neg_one_smul 𝕜, ← one_smul 𝕜 (1 : Matrix ι ι 𝕜),
    det_add_smul_one_eq_sum_principalMinor]
  simp only [one_pow, one_mul, principalMinor_smul]
  rw [fredholmDet_def, tsum_eq_sum (s := range (Fintype.card ι + 1)) fun n hn ↦ ?_]
  · rw [← powerset_univ, Finset.sum_powerset]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [integral_det_submatrix_sum_mul h, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [(mem_powersetCard.1 hs).2]
    field_simp
  · rw [integral_det_submatrix_sum_mul h, powersetCard_eq_empty.2, sum_empty, mul_zero, mul_zero]
    simpa using hn

end TauCeti
