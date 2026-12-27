/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.MvPolynomial.ContDiff
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
public import TauCeti.RingTheory.Polynomial.Resultant.Subdiscriminant

/-!
# Regularity of the Sylvester matrix, of the discriminant and of the subdiscriminants

The entries of the Sylvester matrix of two polynomials are coefficients of those polynomials or
zero, and the discriminant of a monic polynomial is, up to sign, the determinant of the Sylvester
matrix of the polynomial and its derivative. So for polynomials whose coefficients depend `C^n` on
a parameter, the Sylvester matrix and the discriminant depend `C^n` on it as well. The
subdiscriminants of the roots (`Multiset.subdiscr`) are polynomials with integer coefficients in
the elementary symmetric functions of the roots, hence `C^n` in the coefficients too.

## Main results

* `TauCeti.contDiffOn_sylvester_apply`: an entry of the Sylvester matrix of two families of
  polynomials with `C^n` coefficients is `C^n`.
* `TauCeti.contDiffOn_discr_of_monic`: the discriminant of a family of monic polynomials of fixed
  degree with `C^n` coefficients is `C^n`.
* `TauCeti.contDiffOn_subdiscr`: if `b_j(y) = e_j(R(y))` are `C^n`, then every subdiscriminant of
  `R(y)` is `C^n`; for `d = m` it is the discriminant of `∏_{w ∈ R(y)} (X - w)`
  (`Multiset.subdiscr_card`).
* `Polynomial.prod_abs_roots_sub_eq_sqrt_discr_div` expresses the product of pairwise distances
  between the roots of a real polynomial that splits over `ℝ` in terms of its discriminant.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] {n : WithTop ℕ∞} {s : Set E}

/-- An entry of the Sylvester matrix of two families of polynomials whose coefficients are `C^n`
on a set is `C^n` there. -/
theorem contDiffOn_sylvester_apply {f g : E → 𝔸[X]}
    (hf : ∀ k, ContDiffOn 𝕜 n (fun y ↦ (f y).coeff k) s)
    (hg : ∀ k, ContDiffOn 𝕜 n (fun y ↦ (g y).coeff k) s) (p q : ℕ) (i j : Fin (p + q)) :
    ContDiffOn 𝕜 n (fun y ↦ sylvester (f y) (g y) p q i j) s := by
  induction j using Fin.addCases with
  | left j =>
    by_cases h : (i : ℕ) ∈ Set.Icc (j : ℕ) (j + q)
    · simpa only [sylvester, Matrix.of_apply, Fin.addCases_left, h, ↓reduceIte] using hg _
    · simpa only [sylvester, Matrix.of_apply, Fin.addCases_left, h, ↓reduceIte] using
        contDiffOn_const
  | right j =>
    by_cases h : (i : ℕ) ∈ Set.Icc (j : ℕ) (j + p)
    · simpa only [sylvester, Matrix.of_apply, Fin.addCases_right, h, ↓reduceIte] using hf _
    · simpa only [sylvester, Matrix.of_apply, Fin.addCases_right, h, ↓reduceIte] using
        contDiffOn_const

/-- **Regularity of the discriminant.** If `P y` is monic of degree `m` for `y ∈ s` and its
coefficients are `C^n` on `s`, then its discriminant is `C^n` on `s`: up to sign, it is the
determinant of the Sylvester matrix of `P y` and its derivative. -/
theorem contDiffOn_discr_of_monic {m : ℕ} {P : E → 𝔸[X]} (hmon : ∀ y ∈ s, (P y).Monic)
    (hdeg : ∀ y ∈ s, (P y).natDegree = m) (hc : ∀ k, ContDiffOn 𝕜 n (fun y ↦ (P y).coeff k) s) :
    ContDiffOn 𝕜 n (fun y ↦ (P y).discr) s := by
  have hc' : ∀ k, ContDiffOn 𝕜 n (fun y ↦ (P y).derivative.coeff k) s := fun k ↦ by
    simpa only [coeff_derivative] using (hc (k + 1)).mul contDiffOn_const
  refine ((contDiffOn_const (c := (-1 : 𝔸) ^ (m * (m - 1) / 2))).mul
    (ContDiffOn.matrix_det fun i j ↦ contDiffOn_sylvester_apply hc hc' m (m - 1) i j)).congr
    fun y hy ↦ ?_
  rw [(hmon y hy).discr_eq_neg_one_pow_mul_resultant_deriv, hdeg y hy, resultant]

/-- **Regularity of the subdiscriminants in the roots.** If `b₁, …, b_m` are `C^n` on `s` and
`b_j(y) = e_j(R(y))` for a multiset `R(y)` of `m` points, then every subdiscriminant of `R(y)` is
`C^n` on `s`: it is a polynomial with integer coefficients in the `e_j(R(y))`
(`Multiset.exists_subdiscr_eq_aeval_esymm`). -/
theorem contDiffOn_subdiscr {m : ℕ} {b : ℕ → E → 𝔸} {R : E → Multiset 𝔸}
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn 𝕜 n (b j) s)
    (hR : ∀ y ∈ s, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j) (d : ℕ) :
    ContDiffOn 𝕜 n (fun y ↦ (R y).subdiscr d) s := by
  obtain ⟨q, hq⟩ := Multiset.exists_subdiscr_eq_aeval_esymm 𝔸 m d
  refine (ContDiffOn.aeval_mvPolynomial (f := fun y (i : Fin m) ↦ b (i + 1) y)
    (fun i ↦ hb _ (mem_Icc.2 ⟨by omega, by omega⟩)) q).congr fun y hy ↦ ?_
  rw [hq _ (hR y hy).1]
  congr 2 with i
  exact ((hR y hy).2 _ (mem_Icc.2 ⟨by omega, by omega⟩)).symm

end TauCeti

namespace Polynomial

/-- If `r` lists the real roots of `f` with multiplicity and has at least `f.natDegree` entries
(so `f` splits over `ℝ`), the product of pairwise distances between the roots is
`√f.discr / |f.leadingCoeff| ^ (f.natDegree - 1)`. -/
theorem prod_abs_roots_sub_eq_sqrt_discr_div {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] {f : ℝ[X]} {r : ι → ℝ} (hr : IsRootEnumeration f r)
    (hdeg : f.natDegree ≤ Fintype.card ι) :
    ∏ i, ∏ j ∈ Ioi i, |r i - r j| = √f.discr / |f.leadingCoeff| ^ (f.natDegree - 1) := by
  have hc : |f.leadingCoeff| ^ (f.natDegree - 1) ≠ 0 := by
    by_cases hf : f = 0
    · simp [hf]
    · exact pow_ne_zero _ (abs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf))
  have hd : f.discr = (f.leadingCoeff ^ (f.natDegree - 1) *
      ∏ i, ∏ j ∈ Ioi i, (r i - r j)) ^ 2 := by
    rw [mul_pow, ← pow_mul, show (f.natDegree - 1) * 2 = 2 * f.natDegree - 2 by omega]
    simpa only [Algebra.algebraMap_self_apply, Finset.prod_pow] using
      discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr hdeg
  rw [hd, Real.sqrt_sq_eq_abs, abs_mul, abs_pow, mul_div_cancel_left₀ _ hc]
  simp only [abs_prod]

end Polynomial
