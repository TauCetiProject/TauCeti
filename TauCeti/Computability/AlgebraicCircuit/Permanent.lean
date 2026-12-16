/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import TauCeti.Computability.AlgebraicCircuit.Valiant
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.LinearAlgebra.Matrix.Permanent.Ryser

/-!
# The permanent family is in VNP

The `n`-th member of the permanent family `TauCeti.permFamily R` is the permanent of the generic
`n × n` matrix, whose entry in row `i` and column `j` is the variable `finProdFinEquiv (i, j)`,
of value `n * i + j`, among `n * n` variables. Over every commutative ring this family is in
Valiant's class `VNP R` (`TauCeti.permFamily_mem_VNP`).

The witness in `VP R` comes from Ryser's formula `Matrix.permanent_eq_sum_powerset`. Add `n`
variables `e_j` to the variables `x_ij` of the generic matrix and take
`g = ∏_j (2 e_j - 1) · ∏_i ∑_j e_j x_ij`. Setting the `e_j` with `j ∈ S` to `1` and the others to
`0` turns `g` into `(-1) ^ (n - |S|) ∏_i ∑_{j ∈ S} x_ij`, so the subset sum of `g` over the `e_j`
is the right side of Ryser's formula, the permanent. The polynomial `g` has `n² + n` variables,
total degree at most `3 n`, and a circuit with at most `4 (n + 1) ^ 2` gates (counted with
`TauCeti.computes_finset_sum` and `TauCeti.computes_finset_prod`), so the bound `4 (X + 1) ^ 2`
witnesses it in `VP R`.

## Main declarations

* `TauCeti.permFamily`: the permanents of the generic square matrices, as a family of polynomials.
* `TauCeti.permFamily_mem_VNP`: over a commutative ring, the permanent family is in `VNP R`.

## References

* P. Bürgisser, *Completeness classes in algebraic complexity theory*, arXiv:2406.06217v1
  (2024), p. 12, deduces the membership from Valiant's criterion over a field.
* R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity*, version 9.0.3,
  Cor. 3.4, p. 28.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti

universe v

/-- The family of the permanents of the generic square matrices: the `n`-th member is the
permanent of the generic `n × n` matrix, with its entry in row `i` and column `j` renamed to the
variable `finProdFinEquiv (i, j)`, of value `n * i + j`, among `n * n` variables. -/
@[expose]
def permFamily (R : Type v) [CommSemiring R] : PolyFamily R where
  nvars n := n * n
  poly n := rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) R).permanent

section CommSemiring

variable (R : Type v) [CommSemiring R]

@[simp]
theorem permFamily_nvars (n : ℕ) : (permFamily R).nvars n = n * n :=
  rfl

@[simp]
theorem permFamily_poly (n : ℕ) :
    (permFamily R).poly n =
      rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) R).permanent :=
  rfl

end CommSemiring

section CommRing

variable {R : Type v} [CommRing R]

/-- Ryser's witness `∏_j (2 e_j - 1) · ∏_i ∑_j e_j x_ij` in the variables `x_ij`, the first
`n * n`, and `e_j`, the last `n`. -/
private def ryserWitness (n : ℕ) : MvPolynomial (Fin (n * n + n)) R :=
  (∏ j : Fin n, (C 2 * X (Fin.natAdd (n * n) j) + C (-1))) *
    ∏ i : Fin n, ∑ j : Fin n,
      X (Fin.natAdd (n * n) j) * X (Fin.castAdd n (finProdFinEquiv (i, j)))

/-- The subset sum of Ryser's witness over the variables `e_j` is the permanent of the generic
matrix. -/
private theorem subsetSum_ryserWitness (n : ℕ) :
    subsetSum (ryserWitness (R := R) n) =
      rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) R).permanent := by
  rw [Matrix.permanent_eq_sum_powerset, map_sum, subsetSum_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsign : ∀ j : Fin n, (C 2 * (if j ∈ S then 1 else 0) + -1 :
      MvPolynomial (Fin (n * n)) R) = if j ∈ S then 1 else -1 := by
    intro j
    split_ifs
    · rw [mul_one, ← map_one C, ← map_neg, ← map_add]
      norm_num
    · simp
  simp only [ryserWitness, map_mul, map_prod, map_sum, map_add, aeval_X, aeval_C,
    Fin.append_left, Fin.append_right, algebraMap_eq, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter, map_pow, map_neg, map_one, Matrix.mvPolynomialX_apply,
    rename_X]
  rw [Finset.prod_congr rfl fun j _ ↦ hsign j]
  congr 1
  simp [Finset.prod_ite, Finset.filter_not, Finset.card_univ_sdiff]

/-- Ryser's witness is computed with `4 * (n + 1) ^ 2` gates. -/
private theorem computes_ryserWitness (n : ℕ) :
    Computes (ryserWitness (R := R) n) (4 * (n + 1) ^ 2) := by
  have hsign := computes_finset_prod (Finset.univ : Finset (Fin n)) (t := fun _ ↦ 5)
    fun j _ ↦ (((computes_C (2 : R)).mul (computes_X (Fin.natAdd (n * n) j))).add
      (computes_C (-1 : R)))
  have hrows := computes_finset_prod (Finset.univ : Finset (Fin n)) (t := fun _ ↦ 4 * n + 1)
    fun i _ ↦ (computes_finset_sum (Finset.univ : Finset (Fin n)) (t := fun _ ↦ 3)
        fun j _ ↦ (computes_X (Fin.natAdd (n * n) j)).mul
          (computes_X (R := R) (Fin.castAdd n (finProdFinEquiv (i, j))))).mono (by simp; omega)
  refine (hsign.mul hrows).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  nlinarith

/-- Ryser's witness has total degree at most `3 * n`. -/
private theorem totalDegree_ryserWitness_le (n : ℕ) :
    (ryserWitness (R := R) n).totalDegree ≤ 3 * n := by
  have hsign : (∏ j : Fin n, (C 2 * X (Fin.natAdd (n * n) j) + C (-1) :
      MvPolynomial (Fin (n * n + n)) R)).totalDegree ≤ n := by
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 1) fun j _ ↦ ?_).trans_eq (by simp))
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
      ((totalDegree_C _).trans_le zero_le_one))
    rw [totalDegree_C, zero_add]
    exact totalDegree_X_le _
  have hrows : (∏ i : Fin n, ∑ j : Fin n, X (Fin.natAdd (n * n) j) *
      X (Fin.castAdd n (finProdFinEquiv (i, j))) :
      MvPolynomial (Fin (n * n + n)) R).totalDegree ≤ 2 * n := by
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 2) fun i _ ↦ ?_).trans_eq (by simp [mul_comm]))
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_le _) (totalDegree_X_le _))
  exact (totalDegree_mul _ _).trans ((add_le_add hsign hrows).trans_eq (by ring))

/-- **The permanent is in VNP**: over every commutative ring, the family of the permanents of
the generic `n × n` matrices is in Valiant's class `VNP R`. -/
theorem permFamily_mem_VNP : permFamily R ∈ VNP R := by
  let w : PolyFamily R := ⟨fun n ↦ n * n + n, ryserWitness⟩
  refine mem_VNP_iff.mpr ⟨w, mem_VP_iff.mpr ⟨4 * (Polynomial.X + 1) ^ 2, fun n ↦ ?_⟩,
    fun n ↦ ⟨n, rfl, ?_⟩⟩
  · have hbound : n * n + n ≤ 4 * (n + 1) ^ 2 := by nlinarith
    simp only [w, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    exact ⟨hbound, (totalDegree_ryserWitness_le n).trans (by nlinarith),
      computes_ryserWitness n⟩
  · -- The two variable counts agree by definition, so the transport is the identity renaming.
    have hid : rename (finCongr (rfl : n * n + n = n * n + n)) (ryserWitness (R := R) n) =
        ryserWitness n := by
      rw [finCongr_refl, Equiv.coe_refl, rename_id_apply]
    exact (subsetSum_ryserWitness n).symm.trans (congrArg subsetSum hid.symm)

end CommRing

end TauCeti
