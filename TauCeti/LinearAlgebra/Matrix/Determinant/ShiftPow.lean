/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.RingTheory.Polynomial.HilbertPoly
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.Data.Fintype.Fin
import TauCeti.Data.Multiset.Count.LE
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Lowest-order coefficients of `det ((X + 1) ^ (α i * β j))`

This file computes the lowest-order coefficients of `det (X ^ (α i * β j))` shifted to `X = 1`,
used in proving Chebotarëv's theorem on minors of root-of-unity matrices. For exponent tuples
`α, β : Fin n → ℕ` and any commutative ring `R`, expanding `(X + 1) ^ (α i * β j)` by the binomial
theorem and using row multilinearity expresses the degree-`m` coefficient of
`det ((X + 1) ^ (α i * β j))` as a sum of determinants `det (choose (α i * β j) (r i))` over tuples
`r : Fin n → ℕ` summing to `m`. Over `ℚ`, each row `j ↦ choose (α i * β j) (r i)` evaluates a
polynomial of degree at most `r i` at `β j`, so the determinant vanishes whenever
`∑ i, r i ≤ n * (n - 1) / 2` unless `r` is a permutation of `Fin n`. Evaluating the permutation
terms via Vandermonde factorization, pulling back from `ℚ` to `ℤ`, and mapping along
`Int.castRingHom R` yields the vanishing of all coefficients below degree `n * (n - 1) / 2` (for
any finite index type `ι` of cardinality `n`) and the cleared-denominator lowest-order coefficient
identity at degree `n * (n - 1) / 2`.

## Main results

* `TauCeti.det_pow_mul_comp_X_add_one`: shifting `X ↦ X + 1` in `det (X ^ (α i * β j))` yields
  `det ((X + 1) ^ (α i * β j))`.
* `TauCeti.coeff_det_X_add_one_pow_mul_eq_zero`: over any commutative ring `R` and finite index
  type `ι`, every coefficient of `det ((X + 1) ^ (α i * β j))` of degree strictly less than
  `Fintype.card ι * (Fintype.card ι - 1) / 2` is zero.
* `TauCeti.coeff_det_X_add_one_pow_mul_mul_prod_factorial`: the degree-`n * (n - 1) / 2`
  coefficient of `det ((X + 1) ^ (α i * β j))` multiplied by `∏ k : Fin n, k!` equals
  `det (Matrix.vandermonde α) * det (Matrix.vandermonde β)` over any commutative ring `R`.

## References

* N. G. Chebotarëv (1926), as presented in P. Stevenhagen and H. W. Lenstra, Jr., *Chebotarëv and
  his density theorem*, Math. Intelligencer 18 (1996), no. 2, pp. 26–37 (noting adaptations by
  Danilevskii 1937, Reshetnyak 1955, and Newman 1976).
-/

public section

open Finset Polynomial
open scoped Matrix

namespace TauCeti

private abbrev binomMat {n : ℕ} (α β r : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦ ((α i * β j).choose (r i) : ℚ)

private noncomputable abbrev shiftPowMat (R : Type*) [Semiring R] {n : ℕ} (α β : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) R[X] :=
  Matrix.of fun i j ↦ (X + 1 : R[X]) ^ (α i * β j)

private noncomputable abbrev binomPoly (d c : ℕ) : ℚ[X] :=
  (Polynomial.preHilbertPoly ℚ d d).comp (C (c : ℚ) * X)

private abbrev powBound {n : ℕ} (α β : Fin n → ℕ) : ℕ :=
  max n (Finset.univ.sup fun p : Fin n × Fin n ↦ α p.1 * β p.2)

private lemma natDegree_binomPoly_le (d c : ℕ) : (binomPoly d c).natDegree ≤ d :=
  (Polynomial.natDegree_comp_C_mul_X_le _ _).trans_eq (Polynomial.natDegree_preHilbertPoly ℚ d d)

private lemma binomMat_eq_eval {n : ℕ} (α β r : Fin n → ℕ) :
    binomMat α β r = Matrix.of fun i j ↦ (binomPoly (r i) (α i)).eval (β j : ℚ) := by
  ext i j
  simp only [binomMat, binomPoly, Matrix.of_apply, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [← Nat.cast_mul,
    Polynomial.preHilbertPoly_eq_choose_add_sub ℚ (r i) (Nat.le_add_left (r i) _),
    Nat.add_sub_cancel]

private lemma det_choose_eq_zero_of_sum_le_of_not_exists_perm {n : ℕ} (α β r : Fin n → ℕ)
    (hsum : ∑ i, r i ≤ n * (n - 1) / 2)
    (hnot : ¬ ∃ σ : Equiv.Perm (Fin n), (fun i ↦ (σ i : ℕ)) = r) :
    (binomMat α β r).det = 0 := by
  let s : Multiset ℕ := Finset.univ.val.map r
  have hcard : s.card = n := by simp [s]
  have hssum : s.sum ≤ s.card * (s.card - 1) / 2 := by
    rw [hcard, ← Finset.sum_eq_multiset_sum]
    exact hsum
  have hne : s ≠ Multiset.range s.card := by
    intro heq
    have hrange : Multiset.range n = Finset.univ.val.map (Fin.val : Fin n → ℕ) := by
      simpa [Multiset.map_id] using (Fin.univ_val_map_eq_map_range id n).symm
    exact hnot (Function.exists_perm_of_map_univ_eq (heq.trans (by rw [hcard, hrange])))
  obtain ⟨k, hk⟩ := Multiset.exists_lt_countP_lt_of_sum_le_of_ne_range hssum hne
  rw [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def] at hk
  rw [binomMat_eq_eval, ← Matrix.det_transpose, Matrix.transpose_of]
  refine det_eval_eq_zero_of_card_lt_of_forall_support_subset (fun j ↦ (β j : ℚ))
    (fun i ↦ binomPoly (r i) (α i)) (t := Finset.range k) (by simpa using hk) fun i hi d hd ↦ ?_
  exact Finset.mem_range.2 ((Polynomial.le_natDegree_of_mem_supp d hd).trans_lt
    ((natDegree_binomPoly_le _ _).trans_lt (Finset.mem_filter.1 hi).2))

private lemma det_choose_perm {n : ℕ} (α β : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (binomMat α β fun i ↦ (σ i : ℕ)).det =
      (Equiv.Perm.sign σ : ℚ) * (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (∏ i : Fin n, (α i : ℚ) ^ (σ i : ℕ)) *
          (Matrix.vandermonde fun j ↦ (β j : ℚ)).det := by
  let p : Fin n → ℚ[X] := fun d ↦ binomPoly (d : ℕ) (α (σ.symm d))
  have hfactor := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde_mul_prod_coeff
    (fun j ↦ (β j : ℚ)) p fun d ↦ natDegree_binomPoly_le _ _
  have hmat : binomMat α β (fun i ↦ (σ i : ℕ)) =
      ((Matrix.of fun j d : Fin n ↦ (p d).eval (β j : ℚ))ᵀ).submatrix σ id := by
    rw [binomMat_eq_eval]
    ext i j
    simp [p, Function.swap]
  have hrhs : (∏ d : Fin n, (p d).coeff d) =
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) * ∏ i : Fin n, (α i : ℚ) ^ (σ i : ℕ) := by
    have hcoeff : ∀ d : Fin n, (p d).coeff d =
        ((d : ℕ).factorial : ℚ)⁻¹ * (α (σ.symm d) : ℚ) ^ (d : ℕ) := fun d ↦ by
      rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_preHilbertPoly_self, mul_comm]
    rw [Finset.prod_congr rfl fun d _ ↦ hcoeff d, Finset.prod_mul_distrib]
    congr 1
    rw [← Equiv.prod_comp σ.symm fun i ↦ (α i : ℚ) ^ (σ i : ℕ)]
    simp
  rw [hmat, Matrix.det_permute, Matrix.det_transpose, hfactor, hrhs]
  ring

private lemma coeff_det_shiftPowMat_eq {n : ℕ} (α β : Fin n → ℕ) (m : ℕ) :
    (shiftPowMat ℚ α β).det.coeff m =
      ∑ r ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (powBound α β + 1))).filter
        (fun r ↦ ∑ i, r i = m), (binomMat α β r).det := by
  have hM : ∀ i j, α i * β j ≤ powBound α β := fun i j ↦
    (Finset.le_sup (f := fun p : Fin n × Fin n ↦ α p.1 * β p.2)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  have hmat : shiftPowMat ℚ α β = Matrix.of fun i j ↦
      ∑ r ∈ Finset.range (powBound α β + 1), C (((α i * β j).choose r : ℕ) : ℚ) * X ^ r := by
    refine Matrix.ext fun i j ↦ ?_
    have hdeg : ((X + 1 : ℚ[X]) ^ (α i * β j)).natDegree < powBound α β + 1 :=
      (natDegree_pow_le.trans (by simp)).trans_lt (Nat.lt_succ_of_le (hM i j))
    dsimp only [shiftPowMat]
    rw [Matrix.of_apply, Matrix.of_apply,
      ((X + 1 : ℚ[X]) ^ (α i * β j)).as_sum_range_C_mul_X_pow' hdeg]
    simp_rw [Polynomial.coeff_X_add_one_pow]
  have hf_expand : (shiftPowMat ℚ α β).det =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (powBound α β + 1)),
        C ((binomMat α β r).det) * X ^ (∑ i, r i) := by
    rw [hmat, Matrix.det_of_sum_rows]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcol : (Matrix.of fun i j ↦ C (((α i * β j).choose (r i) : ℕ) : ℚ) * X ^ r i) =
        Matrix.of fun i j ↦ (X ^ r i : ℚ[X]) *
          ((C : ℚ →+* ℚ[X]).mapMatrix (binomMat α β r)) i j := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, binomMat]
      rw [mul_comm]
    rw [hcol, Matrix.det_mul_column, Finset.prod_pow_eq_pow_sum]
    rw [mul_comm, ← RingHom.map_det]
  rw [hf_expand, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [eq_comm]

private lemma sum_det_choose_eq_perm_sum {n : ℕ} (α β : Fin n → ℕ) :
    ∑ r ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (powBound α β + 1))).filter
      (fun r ↦ ∑ i, r i = n * (n - 1) / 2), (binomMat α β r).det =
    ∑ σ : Equiv.Perm (Fin n), (binomMat α β fun i ↦ (σ i : ℕ)).det := by
  refine (Finset.sum_of_injOn (fun σ : Equiv.Perm (Fin n) ↦ fun i ↦ (σ i : ℕ))
    (fun σ₁ _ σ₂ _ h ↦ Equiv.ext fun i ↦ Fin.ext (congrFun h i)) ?_
    (fun r hr hnot ↦ det_choose_eq_zero_of_sum_le_of_not_exists_perm α β r
      (Finset.mem_filter.1 hr).2.le (by simpa using hnot))
    fun _ _ ↦ rfl).symm
  intro σ _
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, ?_⟩)
  · exact Finset.mem_range.2 ((σ i).isLt.trans_le ((le_max_left _ _).trans (Nat.le_succ _)))
  · rw [Equiv.sum_comp σ fun k : Fin n ↦ (k : ℕ), Fin.sum_val_eq_choose_two, Nat.choose_two_right]

private lemma sum_det_choose_perm_eq_vandermonde {n : ℕ} (α β : Fin n → ℕ) :
    ∑ σ : Equiv.Perm (Fin n), (binomMat α β fun i ↦ (σ i : ℕ)).det =
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (Matrix.vandermonde fun i ↦ (α i : ℚ)).det *
          (Matrix.vandermonde fun j ↦ (β j : ℚ)).det := by
  simp_rw [det_choose_perm]
  rw [← Finset.sum_mul]
  simp_rw [mul_assoc]
  have hvanα : (Matrix.vandermonde fun i ↦ (α i : ℚ)).det =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℚ) *
        ∏ i : Fin n, (α i : ℚ) ^ (σ i : ℕ) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hsum_comm : (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℚ) *
      ((∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) * ∏ i : Fin n, (α i : ℚ) ^ (σ i : ℕ))) =
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (Matrix.vandermonde fun i ↦ (α i : ℚ)).det := by
    rw [hvanα, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hsum_comm]
  ring

private lemma intCast_coeff_det_shiftPowMat {R : Type*} [CommRing R] {n : ℕ} (α β : Fin n → ℕ)
    (m : ℕ) :
    ((shiftPowMat ℤ α β).det.coeff m : R) = (shiftPowMat R α β).det.coeff m := by
  have hmap : (shiftPowMat ℤ α β).det.map (Int.castRingHom R) = (shiftPowMat R α β).det := by
    rw [← Polynomial.coe_mapRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [shiftPowMat, RingHom.mapMatrix_apply]
  rw [← hmap, Polynomial.coeff_map, eq_intCast]

/-- Shifting `X ↦ X + 1` in `det (X ^ (α i * β j))` yields `det ((X + 1) ^ (α i * β j))`. -/
theorem det_pow_mul_comp_X_add_one {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (α β : ι → ℕ) :
    (Matrix.of fun i j : ι ↦ (Polynomial.X : Polynomial R) ^ (α i * β j)).det.comp (X + 1) =
      (Matrix.of fun i j : ι ↦ (Polynomial.X + 1 : Polynomial R) ^ (α i * β j)).det := by
  rw [← Polynomial.coe_compRingHom_apply, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    Polynomial.coe_compRingHom, pow_comp, X_comp]

/-- For any commutative ring `R`, finite index type `ι`, and exponent families `α, β : ι → ℕ`,
every coefficient of `det ((X + 1) ^ (α i * β j))` of degree strictly less than
`Fintype.card ι * (Fintype.card ι - 1) / 2` vanishes. -/
theorem coeff_det_X_add_one_pow_mul_eq_zero {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (α β : ι → ℕ) {m : ℕ} (hm : m < Fintype.card ι * (Fintype.card ι - 1) / 2) :
    (Matrix.of fun i j : ι ↦ (Polynomial.X + 1 : Polynomial R) ^ (α i * β j)).det.coeff m =
      0 := by
  let e := Fintype.equivFin ι
  let α' : Fin (Fintype.card ι) → ℕ := α ∘ e.symm
  let β' : Fin (Fintype.card ι) → ℕ := β ∘ e.symm
  have hreidx : Matrix.reindex e e (Matrix.of fun i j : ι ↦ (X + 1 : R[X]) ^ (α i * β j)) =
      shiftPowMat R α' β' := by
    ext i j
    simp [shiftPowMat, α', β']
  rw [← Matrix.det_reindex_self e, hreidx]
  have hrat : (shiftPowMat ℚ α' β').det.coeff m = 0 := by
    rw [coeff_det_shiftPowMat_eq α' β' m]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    refine det_choose_eq_zero_of_sum_le_of_not_exists_perm α' β' r
      ((Finset.mem_filter.1 hr).2.le.trans hm.le) ?_
    rintro ⟨σ, rfl⟩
    rw [← (Finset.mem_filter.1 hr).2, Equiv.sum_comp σ fun k : Fin _ ↦ (k : ℕ),
      Fin.sum_val_eq_choose_two, Nat.choose_two_right] at hm
    exact hm.false
  have hint : (shiftPowMat ℤ α' β').det.coeff m = 0 :=
    Int.cast_injective (α := ℚ) (by rw [intCast_coeff_det_shiftPowMat, hrat, Int.cast_zero])
  rw [← intCast_coeff_det_shiftPowMat, hint, Int.cast_zero]

private lemma intCast_coeff_det_shiftPowMat_mul_prod_factorial {R : Type*} [CommRing R] {n : ℕ}
    (α β : Fin n → ℕ) :
    (((shiftPowMat ℤ α β).det.coeff (n * (n - 1) / 2) *
        ∏ k : Fin n, ((k : ℕ).factorial : ℤ) : ℤ) : R) =
      (shiftPowMat R α β).det.coeff (n * (n - 1) / 2) *
        ∏ k : Fin n, ((k : ℕ).factorial : R) ∧
    (((Matrix.vandermonde fun i ↦ (α i : ℤ)).det *
        (Matrix.vandermonde fun j ↦ (β j : ℤ)).det : ℤ) : R) =
      (Matrix.vandermonde fun i ↦ (α i : R)).det *
        (Matrix.vandermonde fun j ↦ (β j : R)).det :=
  ⟨by simp only [Int.cast_mul, Int.cast_prod, Int.cast_natCast, intCast_coeff_det_shiftPowMat],
   by simp only [Int.cast_mul, Matrix.det_vandermonde, Int.cast_prod, Int.cast_sub,
     Int.cast_natCast]⟩

/-- For any commutative ring `R` and exponent tuples `α, β : Fin n → ℕ`, the coefficient of
`det ((X + 1) ^ (α i * β j))` at degree `n * (n - 1) / 2` multiplied by `∏ k : Fin n, k!` equals
the product of the Vandermonde determinants of `α` and `β`. -/
theorem coeff_det_X_add_one_pow_mul_mul_prod_factorial {R : Type*} [CommRing R] {n : ℕ}
    (α β : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n ↦ (Polynomial.X + 1 : Polynomial R) ^ (α i * β j)).det.coeff
        (n * (n - 1) / 2) * (∏ k : Fin n, ((k : ℕ).factorial : R)) =
      (Matrix.vandermonde fun i ↦ (α i : R)).det *
        (Matrix.vandermonde fun j ↦ (β j : R)).det := by
  have hne : (∏ d : Fin n, ((d : ℕ).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun d _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hrat : (shiftPowMat ℚ α β).det.coeff (n * (n - 1) / 2) *
      (∏ k : Fin n, ((k : ℕ).factorial : ℚ)) =
      (Matrix.vandermonde fun i ↦ (α i : ℚ)).det *
        (Matrix.vandermonde fun j ↦ (β j : ℚ)).det := by
    rw [coeff_det_shiftPowMat_eq α β (n * (n - 1) / 2), sum_det_choose_eq_perm_sum α β,
      sum_det_choose_perm_eq_vandermonde, Finset.prod_inv_distrib]
    field_simp [hne]
  have hQ := intCast_coeff_det_shiftPowMat_mul_prod_factorial (R := ℚ) α β
  have hR := intCast_coeff_det_shiftPowMat_mul_prod_factorial (R := R) α β
  have hint : (shiftPowMat ℤ α β).det.coeff (n * (n - 1) / 2) *
      (∏ k : Fin n, ((k : ℕ).factorial : ℤ)) =
      (Matrix.vandermonde fun i ↦ (α i : ℤ)).det *
        (Matrix.vandermonde fun j ↦ (β j : ℤ)).det :=
    Int.cast_injective (α := ℚ) (by rw [hQ.1, hQ.2, hrat])
  rw [← hR.1, ← hR.2, hint]

end TauCeti
