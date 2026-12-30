/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Polynomial
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.RingTheory.PolynomialAlgebra
import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Centrality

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
* `Matrix.monic_quantumMinorPoly_self`, `Matrix.natDegree_quantumMinorPoly_le`: a principal minor
  of size `n` is monic, of degree at most `n`.
* `Matrix.commute_coeff_quantumMinorPoly_self`: under the matrix-unit relations, the coefficients of
  a principal minor commute with the entries of its block.
* `Matrix.quantumMinorPoly_add_diagonal`: adding a central element to the diagonal translates the
  variable.
* `Matrix.coeff_quantumMinorPoly_self_smul_of_highestWeight`: on a vector killed by the strictly
  upper entries, the coefficients of a principal minor act by those of `∏ⱼ (X - j + νⱼ)`.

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

/-- Ring homomorphisms preserve polynomial quantum minors. -/
@[simp] theorem map_quantumMinorPoly {B : Type*} [Ring B] (f : A →+* B) (E : Matrix ι ι A)
    (a b : Fin n → ι) : (E.quantumMinorPoly a b).map f = (E.map f).quantumMinorPoly a b := by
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
  simpa using natDegree_columnDet_le _ (natDegree_entry_le E a b)

/-- The coefficient of degree `n` of a principal quantum minor of size `n` is one. -/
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

/-- A principal quantum minor is monic in the spectral parameter. -/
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

/-- **Adding a central element to the diagonal translates the spectral parameter.** -/
theorem quantumMinorPoly_add_diagonal (E : Matrix ι ι A) (a b : Fin n → ι) {t : A}
    (ht : ∀ x, Commute x t) :
    (E + diagonal fun _ ↦ t).quantumMinorPoly a b = (E.quantumMinorPoly a b).comp (X + C t) := by
  have hcomm (x : A) : Commute (C x) (X + C t) :=
    (commute_X (C x)).symm.add_right ((ht x).map C)
  have hcomp (p : A[X]) : p.comp (X + C t) = eval₂RingHom' C (X + C t) hcomm p :=
    comp_eq_sum_left.trans (eval₂_eq_sum (f := C)).symm
  rw [hcomp, quantumMinorPoly_eq_columnDet, quantumMinorPoly_eq_columnDet, RingHom.map_columnDet]
  congr 1
  ext1 i j
  rw [map_apply, ← hcomp]
  by_cases h : a i = b j
  · simp [h]
    abel
  · simp [h]

/-! ### Highest weight vectors -/

/-- **The coefficients of a principal quantum minor act on a highest weight vector by scalars.** If
the strictly upper entries of the block `a` kill `v` and the diagonal entry `E (a i) (a i)` acts on
`v` by `ν i`, then the coefficient of degree `k` of the principal quantum minor acts on `v` by the
coefficient of degree `k` of `∏ⱼ (X + (ν j - j))`. -/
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
  have hJ (p : A[X]) : p • J.mkQ 1 = J.mkQ p := by rw [← map_smul, smul_eq_mul, mul_one]
  have hJ' (p : K[X]) : p • J.mkQ 1 = J.mkQ (algebraMap K[X] A[X] p) := by
    rw [← hJ (algebraMap _ _ p), algebraMap_smul]
  have hcoeff (p : K[X]) (k : ℕ) : (algebraMap K[X] A[X] p).coeff k = algebraMap K A (p.coeff k) :=
    coeff_map _ _
  have key := columnDet_smul_of_upper_smul_eq_zero
    (of fun i j ↦ (if a i = a j then X - C (j.val : A) else 0) + C (E (a i) (a j)))
    (J.mkQ 1) (fun j : Fin n ↦ (X + C (ν j - (j.val : K)) : K[X])) (fun i j hij ↦ ?_) fun i ↦ ?_
  · rw [← quantumMinorPoly_eq_columnDet, hJ, hJ', ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at key
    have hk := key k
    rwa [coeff_sub, hcoeff, sub_smul, algebraMap_smul, sub_eq_zero] at hk
  · rw [of_apply, ite_eq_right (ha.ne hij.ne), zero_add, hJ, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    intro k
    rw [coeff_C]
    split_ifs
    · exact hupper i j hij
    · exact zero_smul _ _
  · rw [of_apply, ite_eq_left rfl, hJ, hJ', ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have hX : algebraMap K[X] A[X] X = X := map_X _
    have hC (x : K) : algebraMap K[X] A[X] (C x) = C (algebraMap K A x) := map_C _
    have hdiff : X - C (i.val : A) + C (E (a i) (a i)) -
        algebraMap K[X] A[X] (X + C (ν i - (i.val : K))) =
          C (E (a i) (a i) - algebraMap K A (ν i)) := by
      simp only [map_add, map_sub, hX, hC, map_natCast]
      abel
    intro k
    rw [hdiff, coeff_C]
    split_ifs
    · rw [sub_smul, hdiag, algebraMap_smul, sub_self]
    · exact zero_smul _ _

end Matrix
