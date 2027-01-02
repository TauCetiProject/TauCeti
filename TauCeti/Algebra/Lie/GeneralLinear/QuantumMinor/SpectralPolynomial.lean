/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Polynomial
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.RingTheory.PolynomialAlgebra
import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Centrality
import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.HighestWeight

/-!
# Quantum minors as polynomials in the spectral parameter

The quantum minor `E.quantumMinor u a b` of a matrix `E` over a ring `A` is the value at `u` of a
polynomial over `A`, the column determinant of the matrix with entries
`δ_{a i, b j} (X - j) + E (a i) (b j)`. This file defines that polynomial,
`Matrix.quantumMinorPoly`, so that statements about quantum minors can be read off coefficient by
coefficient, over any ring, and not only at the values of the parameter. For the full tuple
`a = b = id` it is the Capelli polynomial of `E`.

## Main definitions

* `Matrix.quantumMinorPoly`: the quantum minor as a polynomial in the spectral parameter.

## Main results

* `Matrix.eval_quantumMinorPoly`: its value at `u` is the quantum minor at `u`.
* `Matrix.monic_quantumMinorPoly_self`, `Matrix.natDegree_quantumMinorPoly_le`: a minor of
  size `n` has degree at most `n`, and a principal minor on a tuple of distinct indices is monic,
  of degree exactly `n` when the coefficient ring is nontrivial.
* `Matrix.commute_coeff_quantumMinorPoly_self`: under the matrix-unit relations, the coefficients of
  a principal minor commute with the entries of its block.
* `RingHom.map_quantumMinorPoly`: ring homomorphisms preserve polynomial quantum minors.
* `Matrix.quantumMinorPoly_add_diagonal`: adding to the diagonal an element which commutes with the
  entries of the minor translates the variable.
* `Matrix.coeff_quantumMinorPoly_self_smul_of_highestWeight`: on a vector which is killed by the
  strictly upper entries of a block, and on which the `j`-th diagonal entry of the block acts by a
  scalar `νⱼ`, the coefficients of the principal minor of the block act by those of
  `∏ⱼ (X - j + νⱼ)`, provided that the indices of the block are distinct.

## References

* A. Molev, *Gelfand-Tsetlin bases for classical Lie algebras*, in Handbook of Algebra, Vol. 4
  (2006), 109–170, (2.21)–(2.22).
* A. Molev, M. Nazarov and G. Olshanski, *Yangians and classical Lie algebras*, §2.
-/

public section

namespace Matrix

open Polynomial

variable {ι κ A : Type*} [DecidableEq ι] [DecidableEq κ] [Ring A] {n : ℕ}

/-- The **quantum minor as a polynomial in the spectral parameter**: the quantum minor at parameter
`0` of the matrix `E + X` over `A[X]`. Its value at `u` is `E.quantumMinor u a b`
(`Matrix.eval_quantumMinorPoly`). -/
noncomputable def quantumMinorPoly (E : Matrix ι ι A) (a b : Fin n → ι) : A[X] :=
  (E.map C + diagonal fun _ ↦ X).quantumMinor (0 : ℤ) a b

/-- The polynomial quantum minor is the quantum minor at parameter `0` of the matrix `E + X`. -/
theorem quantumMinorPoly_def (E : Matrix ι ι A) (a b : Fin n → ι) :
    E.quantumMinorPoly a b = (E.map C + diagonal fun _ ↦ X).quantumMinor (0 : ℤ) a b :=
  (rfl)

/-- The polynomial quantum minor is the column determinant of the matrix with entries
`δ_{a i, b j} (X - j) + E (a i) (b j)`. -/
theorem quantumMinorPoly_eq_columnDet (E : Matrix ι ι A) (a b : Fin n → ι) :
    E.quantumMinorPoly a b =
      (of fun i j ↦
        (if a i = b j then X - C (j.val : A) else 0) + C (E (a i) (b j))).columnDet := by
  rw [quantumMinorPoly_def, quantumMinor_eq_columnDet]
  congr 1
  ext1 i j
  by_cases h : a i = b j
  · simp [h]
    abel
  · simp [h]

/-- **The value of the polynomial quantum minor at `u` is the quantum minor at `u`.** -/
@[simp] theorem eval_quantumMinorPoly {K : Type*} [CommRing K] [Algebra K A] (E : Matrix ι ι A)
    (a b : Fin n → ι) (u : K) :
    (E.quantumMinorPoly a b).eval (algebraMap K A u) = E.quantumMinor u a b := by
  have h : E.quantumMinorPoly a b = (E.map C + diagonal fun _ ↦ X).quantumMinor (0 : K) a b := by
    simp [quantumMinorPoly_def, quantumMinor_eq_columnDet]
  rw [h, eval_quantumMinor_map_C_add_diagonal_X, zero_add]

/-- The polynomial quantum minor of size zero is one. -/
@[simp] theorem quantumMinorPoly_fin_zero (E : Matrix ι ι A) (a b : Fin 0 → ι) :
    E.quantumMinorPoly a b = 1 := by
  rw [quantumMinorPoly_def, quantumMinor_fin_zero]

/-- A polynomial quantum minor of size one is the corresponding entry, plus the variable if the
entry is diagonal. -/
@[simp] theorem quantumMinorPoly_fin_one (E : Matrix ι ι A) (a b : Fin 1 → ι) :
    E.quantumMinorPoly a b = (if a 0 = b 0 then X else 0) + C (E (a 0) (b 0)) := by
  simp [quantumMinorPoly_eq_columnDet]

/-- Ring homomorphisms preserve polynomial quantum minors. -/
@[simp] theorem _root_.RingHom.map_quantumMinorPoly {B : Type*} [Ring B] (f : A →+* B)
    (E : Matrix ι ι A) (a b : Fin n → ι) :
    (E.quantumMinorPoly a b).map f = (E.map f).quantumMinorPoly a b := by
  simp only [quantumMinorPoly_eq_columnDet, ← coe_mapRingHom, RingHom.map_columnDet]
  congr 1
  ext1 i j
  by_cases h : a i = b j <;> simp [h]

/-- A polynomial quantum minor of the submatrix on the range of an injection `f` is the minor of the
whole matrix on the tuples composed with `f`. -/
theorem quantumMinorPoly_submatrix (E : Matrix ι ι A) {f : κ → ι} (hf : Function.Injective f)
    (a b : Fin n → κ) :
    (E.submatrix f f).quantumMinorPoly a b = E.quantumMinorPoly (f ∘ a) (f ∘ b) := by
  simp only [quantumMinorPoly_eq_columnDet, submatrix_apply, Function.comp_apply, hf.eq_iff]

/-! ### Degree -/

private theorem natDegree_entry_le (E : Matrix ι ι A) (a b : Fin n → ι) (i j : Fin n) :
    ((of fun i j ↦ (if a i = b j then X - C (j.val : A) else 0) + C (E (a i) (b j)) :
      Matrix (Fin n) (Fin n) A[X]) i j).natDegree ≤ 1 := by
  rw [of_apply]
  refine natDegree_add_le_of_degree_le ?_ (by simp)
  split_ifs
  · exact natDegree_X_sub_C_le _
  · simp

/-- A polynomial quantum minor of size `n` has degree at most `n`. -/
theorem natDegree_quantumMinorPoly_le (E : Matrix ι ι A) (a b : Fin n → ι) :
    (E.quantumMinorPoly a b).natDegree ≤ n := by
  rw [quantumMinorPoly_eq_columnDet]
  simpa using natDegree_columnDet_le (d := fun _ ↦ 1) (natDegree_entry_le E a b)

/-- The coefficient of degree `n` of a principal quantum minor of size `n` on a tuple of distinct
indices is one. -/
theorem coeff_quantumMinorPoly_self (E : Matrix ι ι A) {a : Fin n → ι}
    (ha : Function.Injective a) : (E.quantumMinorPoly a a).coeff n = 1 := by
  have h := coeff_columnDet_of_natDegree_le _ (natDegree_entry_le E a a)
  rw [mul_one] at h
  rw [quantumMinorPoly_eq_columnDet, h]
  have h1 : ((of fun i j ↦ (if a i = a j then X - C (j.val : A) else 0) + C (E (a i) (a j)) :
      Matrix (Fin n) (Fin n) A[X]).map fun p ↦ p.coeff 1) =
        (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom A) := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, ha.ne hij]
  rw [h1, ← RingHom.map_columnDet, columnDet_eq_det, det_one, map_one]

/-- A principal quantum minor on a tuple of distinct indices is monic in the spectral parameter. -/
theorem monic_quantumMinorPoly_self (E : Matrix ι ι A) {a : Fin n → ι}
    (ha : Function.Injective a) : (E.quantumMinorPoly a a).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one n (E.natDegree_quantumMinorPoly_le a a)
    (E.coeff_quantumMinorPoly_self ha)

/-! ### Centrality and translation -/

/-- Under the matrix-unit relations, every coefficient of a principal quantum minor commutes with
the entries in its block and in the complementary block. -/
theorem commute_coeff_quantumMinorPoly_self (E : Matrix ι ι A) (hE : E.HasMatrixUnitLieRelations)
    (a : Fin n → ι) {p q : ι} (h : p ∈ Set.range a ↔ q ∈ Set.range a) (k : ℕ) :
    Commute (E p q) ((E.quantumMinorPoly a a).coeff k) := by
  have hc := commute_quantumMinor_self _ hE.map_C_add_diagonal_X (0 : ℤ) a h
  rw [← quantumMinorPoly_def, Matrix.add_apply, map_apply] at hc
  have hX : Commute ((diagonal fun _ ↦ X : Matrix ι ι A[X]) p q) (E.quantumMinorPoly a a) := by
    by_cases hpq : p = q
    · simpa [hpq] using commute_X (E.quantumMinorPoly a a)
    · simp [hpq]
  have hC : Commute (C (E p q)) (E.quantumMinorPoly a a) := by
    simpa using hc.sub_left hX
  rw [commute_iff_eq]
  simpa only [coeff_C_mul, coeff_mul_C] using congrArg (fun r : A[X] ↦ r.coeff k) hC.eq

/-- **Translation of the spectral parameter.** Adding to the diagonal an element `t` which commutes
with the entries of a quantum minor translates its spectral parameter by `t`. -/
theorem quantumMinorPoly_add_diagonal (E : Matrix ι ι A) (a b : Fin n → ι) {t : A}
    (ht : ∀ i j, Commute (E (a i) (b j)) t) :
    (E + diagonal fun _ ↦ t).quantumMinorPoly a b = (E.quantumMinorPoly a b).comp (X + C t) := by
  -- The coefficients of the entries of the minor commute with `X + C t`.
  have hcomm (i j : Fin n) (k : ℕ) :
      Commute (C (((if a i = b j then X - C (j.val : A) else 0) + C (E (a i) (b j))).coeff k))
        (X + C t) := by
    refine (commute_X _).symm.add_right (Commute.map ?_ C)
    rw [coeff_add]
    refine .add_left ?_ ?_
    · split_ifs
      · rw [coeff_sub, coeff_X, coeff_C]
        split_ifs <;> simp [Nat.cast_commute]
      · simp
    · rw [coeff_C]
      split_ifs
      · exact ht i j
      · exact Commute.zero_left t
  simp only [quantumMinorPoly_eq_columnDet, columnDet_apply, Units.smul_def]
  rw [Polynomial.comp, ← eval₂AddMonoidHom_apply, map_sum]
  simp only [map_zsmul]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
  rw [eval₂AddMonoidHom_apply, eval₂_list_prod_noncomm _ _ _ (by
    simpa only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, of_apply] using
      fun j ↦ hcomm (σ j) j), List.map_ofFn]
  congr 2
  funext j
  by_cases h : a (σ j) = b j
  · simp [h]
    abel
  · simp [h]

/-! ### Highest weight vectors -/

/-- **The coefficients of a principal quantum minor act on a highest weight vector by scalars.** Let
`a` be a tuple of distinct indices. If the strictly upper entries of the block `a` kill `v` and the
diagonal entry `E (a i) (a i)` acts on `v` by `ν i`, then the coefficient of degree `k` of the
principal quantum minor acts on `v` by the coefficient of degree `k` of `∏ⱼ (X + (ν j - j))`. -/
theorem coeff_quantumMinorPoly_self_smul_of_highestWeight {K M : Type*} [CommRing K] [Algebra K A]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] (E : Matrix ι ι A)
    {a : Fin n → ι} (ha : Function.Injective a) (v : M) (ν : Fin n → K)
    (hupper : ∀ i j, i < j → E (a i) (a j) • v = 0)
    (hdiag : ∀ i, E (a i) (a i) • v = ν i • v) (k : ℕ) :
    (E.quantumMinorPoly a a).coeff k • v =
      (∏ j : Fin n, (X + C (ν j - (j.val : K)))).coeff k • v := by
  let _ : Algebra K[X] A[X] := Polynomial.algebra K A
  -- Work in the quotient of `A[X]` by the left ideal of polynomials whose coefficients kill `v`.
  let J : Submodule A[X] A[X] :=
    { carrier := {p | ∀ k, p.coeff k • v = 0}
      add_mem' := fun hp hq k ↦ by rw [coeff_add, add_smul, hp k, hq k, add_zero]
      zero_mem' := fun k ↦ by rw [coeff_zero, zero_smul]
      smul_mem' := fun q p hp k ↦ by
        rw [smul_eq_mul, coeff_mul, Finset.sum_smul]
        exact Finset.sum_eq_zero fun x _ ↦ by rw [mul_smul, hp, smul_zero] }
  -- Two polynomials agree on the class of `1` when their coefficients agree on `v`.
  have hJ (p : A[X]) (q : K[X]) :
      p • J.mkQ 1 = q • J.mkQ 1 ↔ ∀ k, p.coeff k • v = q.coeff k • v := by
    have hmem : p - algebraMap K[X] A[X] q ∈ J ↔
        ∀ k, (p - algebraMap K[X] A[X] q).coeff k • v = 0 := Iff.rfl
    rw [← algebraMap_smul A[X] q]
    simp only [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.eq, hmem]
    simp only [Polynomial.algebraMap_def, coe_mapRingHom, coeff_sub, coeff_map, sub_smul,
      algebraMap_smul, sub_eq_zero]
  have hJC (x : A) (c : K) (h : x • v = c • v) : C x • J.mkQ 1 = (C c : K[X]) • J.mkQ 1 :=
    (hJ _ _).mpr fun k ↦ by
      rw [coeff_C, coeff_C]
      split_ifs <;> simp [h]
  -- The polynomial minor is the quantum minor of `E` over `A[X]` at the scalar `X` of `K[X]`.
  have hE : E.quantumMinorPoly a a = (E.map C).quantumMinor (X : K[X]) a a := by
    simp [quantumMinorPoly_eq_columnDet, quantumMinor_eq_columnDet, Polynomial.algebraMap_def]
  have key := quantumMinor_smul_of_highestWeight (E.map C) (X : K[X]) ha (J.mkQ 1) (C ∘ ν)
    (fun i j hij ↦ by simpa using hJC _ 0 (by simpa using hupper i j hij))
    fun i ↦ hJC _ _ (hdiag i)
  have hprod : ∏ j : Fin n, ((X : K[X]) - (j.val : K[X]) + (C ∘ ν) j) =
      ∏ j : Fin n, (X + C (ν j - (j.val : K))) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [Function.comp_apply, C_sub, C_eq_natCast]
      ring
  rw [← hE, hprod, hJ] at key
  exact key k

end Matrix
