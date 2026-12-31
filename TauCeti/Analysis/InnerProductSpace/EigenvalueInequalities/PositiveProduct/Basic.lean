/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.WeylMajorant
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Eigenvalues of a product of positive operators

For positive operators `A` and `B` on a finite-dimensional complex inner product space of
dimension `n`, every eigenvalue of `A B` is a nonnegative real number, and the decreasing list of
eigenvalue moduli of `A B` is log-majorized by the products `λᵢ(A) λᵢ(B)` of the decreasing
eigenvalues: `∏_{i < k} |λ|ᵢ(A B) ≤ ∏_{i < k} λᵢ(A) λᵢ(B)` for every `k`, with equality for
`k = n` (Bhatia, Corollary III.4.6, right half of (III.21)).

The eigenvalues are real and nonnegative because an eigenvector `v` of `A B` with eigenvalue `z`
either lies in the kernel of `B`, and then `z = 0`, or gives `z ⟪B v, v⟫ = ⟪B v, A (B v)⟫` with
`⟪B v, v⟫ > 0`. The product bound is Weyl's majorant theorem followed by Horn's product
inequality, since the singular values of a positive operator are its eigenvalues; the full
products agree because both are `|det (A B)| = det A det B`.

## Main results

* `LinearMap.IsPositive.im_eq_zero_and_re_nonneg_of_mem_roots_charpoly_comp`: the eigenvalues of
  `A B` are nonnegative reals.
* `LinearMap.IsPositive.prod_eigenvalueModuli_comp_le`: the weak log-majorization.
* `LinearMap.IsPositive.prod_eigenvalueModuli_comp_eq`: equality of the full products.
* `LinearMap.eigenvalueModuli_comp_le_of_isPositive`: the three statements together.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Corollary
  III.4.6, (III.21), p. 73.
* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, 9.H.1.d, p. 340.
-/

public section

open Module Finset
open scoped InnerProductSpace ComplexOrder

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A B : E →ₗ[ℂ] E}

/-- Every eigenvalue of the product `A B` of two positive operators is a nonnegative real
number. -/
theorem IsPositive.im_eq_zero_and_re_nonneg_of_mem_roots_charpoly_comp (hA : A.IsPositive)
    (hB : B.IsPositive) {z : ℂ} (hz : z ∈ (A ∘ₗ B).charpoly.roots) : z.im = 0 ∧ 0 ≤ z.re := by
  have hroot : (A ∘ₗ B).charpoly.IsRoot z := (Polynomial.mem_roots (charpoly_monic _).ne_zero).1 hz
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ z).2 hroot).exists_hasEigenvector
  have hABv : A (B v) = z • v := hv.apply_eq_smul
  by_cases hBv : B v = 0
  · rw [hBv, map_zero, eq_comm, smul_eq_zero] at hABv
    rcases hABv with rfl | h
    · simp
    · exact absurd h hv.2
  -- `z ⟪B v, v⟫ = ⟪B v, A (B v)⟫` with `⟪B v, v⟫ > 0` and `⟪B v, A (B v)⟫ ≥ 0`.
  have hc : 0 < ⟪B v, v⟫_ℂ :=
    (hB.inner_nonneg_left v).lt_of_ne' fun h ↦ hBv (hB.apply_eq_zero_of_inner_map_self_eq_zero h)
  have hd : 0 ≤ ⟪B v, A (B v)⟫_ℂ := hA.inner_nonneg_right (B v)
  rw [hABv, inner_smul_right] at hd
  obtain ⟨hcre, hcim⟩ := Complex.lt_def.1 hc
  obtain ⟨hdre, hdim⟩ := Complex.le_def.1 hd
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im, ← hcim,
    mul_zero, sub_zero, zero_add] at hcre hdre hdim
  have him : z.im = 0 := by
    rcases mul_eq_zero.1 hdim.symm with h | h
    · exact h
    · exact absurd h hcre.ne'
  exact ⟨him, nonneg_of_mul_nonneg_left hdre hcre⟩

/-- **Log-majorization of the eigenvalues of a product of positive operators.** The product of
the `k` largest eigenvalue moduli of `A B` is at most `∏_{i < k} λᵢ(A) λᵢ(B)`. -/
theorem IsPositive.prod_eigenvalueModuli_comp_le (hA : A.IsPositive) (hB : B.IsPositive) {n : ℕ}
    (hn : finrank ℂ E = n) (k : ℕ) :
    ∏ i ∈ Finset.range k, (A ∘ₗ B).eigenvalueModuli i ≤
      ∏ i : Fin n with i.val < k,
        hA.isSymmetric.eigenvalues hn i * hB.isSymmetric.eigenvalues hn i := by
  set g : ℕ → ℝ := fun i ↦ A.singularValues i * B.singularValues i
  have hle : ∏ i ∈ Finset.range k, (A ∘ₗ B).eigenvalueModuli i ≤ ∏ i ∈ Finset.range k, g i :=
    ((A ∘ₗ B).prod_eigenvalueModuli_le_prod_singularValues.1 k).trans
      (prod_singularValues_comp_le A B k)
  have hrhs : ∏ i : Fin n with i.val < k,
      hA.isSymmetric.eigenvalues hn i * hB.isSymmetric.eigenvalues hn i =
        ∏ i ∈ Finset.range (min n k), g i := by
    simp only [hA.eigenvalues_eq_singularValues hn, hB.eigenvalues_eq_singularValues hn]
    rw [prod_filter, Fin.prod_univ_eq_prod_range (fun i ↦ if i < k then g i else 1) n,
      ← prod_filter]
    congr 1
    ext i
    simp only [mem_filter, Finset.mem_range]
    omega
  rw [hrhs]
  rcases le_or_gt k n with hk | hk
  · rwa [min_eq_right hk]
  · -- Past the dimension the singular values of `A` vanish.
    have h0 : ∏ i ∈ Finset.range k, g i = 0 :=
      prod_eq_zero (Finset.mem_range.2 hk)
        (by simp [g, A.singularValues_of_finrank_le_right hn.le])
    exact hle.trans (h0.trans_le (prod_nonneg fun i _ ↦
      mul_nonneg (A.singularValues_nonneg i) (B.singularValues_nonneg i)))

/-- The product of all eigenvalue moduli of `A B` is `∏ᵢ λᵢ(A) λᵢ(B)`, both being
`|det (A B)| = det A det B`. -/
theorem IsPositive.prod_eigenvalueModuli_comp_eq (hA : A.IsPositive) (hB : B.IsPositive) {n : ℕ}
    (hn : finrank ℂ E = n) :
    ∏ i ∈ Finset.range n, (A ∘ₗ B).eigenvalueModuli i =
      ∏ i, hA.isSymmetric.eigenvalues hn i * hB.isSymmetric.eigenvalues hn i := by
  have hdet {P : E →ₗ[ℂ] E} (hP : P.IsPositive) :
      ‖P.det‖ = ∏ i, hP.isSymmetric.eigenvalues hn i := by
    rw [hP.isSymmetric.det_eq_prod_eigenvalues hn, norm_prod]
    exact prod_congr rfl fun i _ ↦ by
      rw [RCLike.norm_ofReal, abs_of_nonneg (hP.nonneg_eigenvalues hn i)]
  have h := (A ∘ₗ B).prod_eigenvalueModuli_eq_norm_det
  rw [hn] at h
  rw [h, det_comp, norm_mul, hdet hA, hdet hB, prod_mul_distrib]

/-- **Lidskii's theorem for products of positive operators** (Bhatia, Corollary III.4.6). The
eigenvalues of `A B` are nonnegative reals, and their decreasing list of moduli is log-majorized
by `λ(A) λ(B)`: weakly for every `k`, with equality of the full products. -/
theorem eigenvalueModuli_comp_le_of_isPositive (hA : A.IsPositive) (hB : B.IsPositive) {n : ℕ}
    (hn : finrank ℂ E = n) :
    (∀ z ∈ (A ∘ₗ B).charpoly.roots, z.im = 0 ∧ 0 ≤ z.re) ∧
      (∀ k, ∏ i ∈ Finset.range k, eigenvalueModuli (A ∘ₗ B) i ≤
        ∏ i : Fin n with i.val < k,
          hA.isSymmetric.eigenvalues hn i * hB.isSymmetric.eigenvalues hn i) ∧
      ∏ i ∈ Finset.range n, eigenvalueModuli (A ∘ₗ B) i =
        ∏ i, hA.isSymmetric.eigenvalues hn i * hB.isSymmetric.eigenvalues hn i :=
  ⟨fun _ hz ↦ hA.im_eq_zero_and_re_nonneg_of_mem_roots_charpoly_comp hB hz,
    hA.prod_eigenvalueModuli_comp_le hB hn, hA.prod_eigenvalueModuli_comp_eq hB hn⟩

end LinearMap
