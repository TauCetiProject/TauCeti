/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Algebra.Basic
import TauCeti.Algebra.Algebra.Basic
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Quantum matrices

Let `R` be a commutative ring and `q` a unit of `R`. A square matrix `t`, indexed by a linearly
ordered type, with entries in an `R`-algebra is a *quantum matrix* (`Matrix.IsQuantum`) if its
entries satisfy Manin's relations, in Brundan's form (3-5):

* `t i j * t k l = t k l * t i j` if `i < k` and `l < j`,
* `t i j * t k l = t k l * t i j - (q - q⁻¹) • (t i l * t k j)` if `k < i` and `l < j`,
* `t i j * t i l = q⁻¹ • (t i l * t i j)` if `l < j`, and
* `t i j * t k j = q • (t k j * t i j)` if `i < k`.

These are the defining relations of Manin's quantized coordinate algebra of quantum matrices, and
this file supplies what is needed to put a bialgebra structure on it: quantum matrices are closed
under products of matrices whose entries commute with each other (`Matrix.IsQuantum.mul`), and
the identity matrix is a quantum matrix (`Matrix.IsQuantum.one`).

The product theorem is proved through the Faddeev–Reshetikhin–Takhtajan form of the relations.
Write `T₁T₂ = t ⊗ₖ t` for the Kronecker square, with entries `t i j * t k l`, and `T₂T₁` for its
conjugate by the flip of `ι × ι`, with entries `t k l * t i j`. With the R-matrix
`TauCeti.quantumRMatrix ι q`, whose nonzero entries are `q` at `((i, i), (i, i))`, `1` at
`((i, k), (i, k))` for `i ≠ k`, and `q - q⁻¹` at `((i, k), (k, i))` for `k < i`, the relations
of a quantum matrix are equivalent to the single matrix identity `R T₁T₂ = T₂T₁ R`
(`Matrix.isQuantum_iff_quantumRMatrix_mul`). When the entries of `t` and `u` commute, the
Kronecker square of `t * u` is the product of those of `t` and `u`, and the identity passes to
the product by associativity.

## Main definitions

* `Matrix.IsQuantum`: the relations of a quantum matrix with parameter `q`.
* `TauCeti.quantumRMatrix`: the R-matrix of the vector representation of quantum `GL`.

## Main results

* `Matrix.isQuantum_iff_quantumRMatrix_mul`: the RTT form of the relations.
* `Matrix.IsQuantum.mul`: Manin's theorem, the product of quantum matrices whose entries commute
  is a quantum matrix.
* `Matrix.IsQuantum.one`: the identity matrix is a quantum matrix.
* `Matrix.IsQuantum.map`: algebra maps send quantum matrices to quantum matrices.
* `Matrix.IsQuantum.pow_mul_pow_eq_smul_mul_of_lt`: powers of entries in the same column
  `q`-commute.
* `Matrix.IsQuantum.pow_mul_pow_eq_inv_smul_mul_of_lt`: powers of entries in the same row
  `q⁻¹`-commute.
* `Matrix.isQuantum_unitsMap_iff`: invariance of `IsQuantum` under scalar-tower unit mapping.

## References

* J. Brundan, *The q-Schur category and polynomial tilting modules for quantum `GL_n`*,
  Pacific J. Math. 336 (2025), 63–112, §3, relations (3-5), for the form of the relations used
  here.
* Yu. I. Manin, *Quantum groups and non-commutative geometry*, CRM, Montréal, 1988.
* L. D. Faddeev, N. Yu. Reshetikhin and L. A. Takhtajan, *Quantization of Lie groups and Lie
  algebras*, Leningrad Math. J. 1 (1990), 193–225, for the RTT form.
* A. Klimyk and K. Schmüdgen, *Quantum Groups and Their Representations*, Springer, 1997,
  §9.1, for the R-matrix of `GL_q(n)`.
-/

public section

open scoped Kronecker

namespace Matrix

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]
variable {ι : Type*} [LinearOrder ι]

/-- A square matrix `t` with entries in an `R`-algebra is a *quantum matrix* with parameter
`q` if its entries satisfy Manin's relations, in Brundan's form (3-5). -/
structure IsQuantum (t : Matrix ι ι B) (q : Rˣ) : Prop where
  /-- `t i j` and `t k l` commute if `i < k` and `l < j`. -/
  commute_of_lt_of_lt ⦃i j k l : ι⦄ : i < k → l < j → Commute (t i j) (t k l)
  /-- `t i j * t k l = t k l * t i j - (q - q⁻¹) • (t i l * t k j)` if `k < i` and `l < j`. -/
  mul_eq_mul_sub_of_lt_of_lt ⦃i j k l : ι⦄ : k < i → l < j →
    t i j * t k l = t k l * t i j - ((q : R) - ↑q⁻¹) • (t i l * t k j)
  /-- Two entries of a row: `t i j * t i l = q⁻¹ • (t i l * t i j)` if `l < j`. -/
  mul_eq_inv_smul_mul_of_lt ⦃i j l : ι⦄ : l < j → t i j * t i l = (↑q⁻¹ : R) • (t i l * t i j)
  /-- Two entries of a column: `t i j * t k j = q • (t k j * t i j)` if `i < k`. -/
  mul_eq_smul_mul_of_lt ⦃i k j : ι⦄ : i < k → t i j * t k j = (q : R) • (t k j * t i j)

end Matrix

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The R-matrix of the vector representation of quantum `GL` indexed by `ι`, as a matrix on
`ι × ι`. Its nonzero entries are `q` at `((i, i), (i, i))`, `1` at `((i, k), (i, k))` for
`i ≠ k`, and `q - q⁻¹` at `((i, k), (k, i))` for `k < i`. Composed with the flip of the two
tensor factors, it is the matrix of the Jimbo operator `TauCeti.KnotTheory.jimboGenerator` on two
strands for the reversed order of `ι`. -/
def quantumRMatrix (ι : Type*) [LinearOrder ι] (q : Rˣ) : Matrix (ι × ι) (ι × ι) R :=
  Matrix.of fun x y =>
    (if x = y then (if x.1 = x.2 then (q : R) else 1) else 0) +
      if x.swap = y ∧ x.2 < x.1 then (q : R) - ↑q⁻¹ else 0

/-- The entries of the R-matrix: `q` on the diagonal at `(i, i)`, `1` on the rest of the
diagonal, and `q - q⁻¹` at `((i, k), (k, i))` for `k < i`. -/
theorem quantumRMatrix_apply {ι : Type*} [LinearOrder ι] (q : Rˣ) (x y : ι × ι) :
    quantumRMatrix ι q x y =
      (if x = y then (if x.1 = x.2 then (q : R) else 1) else 0) +
        if x.swap = y ∧ x.2 < x.1 then (q : R) - ↑q⁻¹ else 0 :=
  (rfl)

variable {B : Type*} [Ring B] [Algebra R B] {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- Left multiplication by the R-matrix, entrywise. -/
theorem quantumRMatrix_map_mul_apply (q : Rˣ) (M : Matrix (ι × ι) (ι × ι) B)
    (x z : ι × ι) :
    ((quantumRMatrix ι q).map (algebraMap R B) * M) x z =
      (if x.1 = x.2 then (q : R) else 1) • M x z +
        if x.2 < x.1 then ((q : R) - ↑q⁻¹) • M x.swap z else 0 := by
  simp only [Matrix.mul_apply, Matrix.map_apply, quantumRMatrix, Matrix.of_apply, map_add,
    add_mul, Finset.sum_add_distrib, apply_ite (algebraMap R B), map_zero, zero_mul, ite_mul,
    ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Algebra.smul_def]
  split_ifs <;> simp

/-- Right multiplication by the R-matrix, entrywise. -/
theorem mul_quantumRMatrix_map_apply (q : Rˣ) (M : Matrix (ι × ι) (ι × ι) B)
    (x z : ι × ι) :
    (M * (quantumRMatrix ι q).map (algebraMap R B)) x z =
      (if z.1 = z.2 then (q : R) else 1) • M x z +
        if z.1 < z.2 then ((q : R) - ↑q⁻¹) • M x z.swap else 0 := by
  simp only [Matrix.mul_apply, Matrix.map_apply, quantumRMatrix, Matrix.of_apply, map_add,
    mul_add, Finset.sum_add_distrib, apply_ite (algebraMap R B), map_zero, mul_zero, mul_ite,
    Prod.swap_eq_iff_eq_swap, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Prod.fst_swap, Prod.snd_swap, ← Algebra.commutes, ← Algebra.smul_def]
  split_ifs <;> simp_all

end TauCeti

namespace Matrix

open TauCeti

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]
variable {ι : Type*} [LinearOrder ι]

/-- The entrywise form of the RTT relation `R T₁T₂ = T₂T₁ R` at the entry `((i, k), (j, l))`. -/
private def RTTEntry (t : Matrix ι ι B) (q : Rˣ) (i k j l : ι) : Prop :=
  (if i = k then (q : R) else 1) • (t i j * t k l) +
      (if k < i then ((q : R) - ↑q⁻¹) • (t k j * t i l) else 0) =
    (if j = l then (q : R) else 1) • (t k l * t i j) +
      if j < l then ((q : R) - ↑q⁻¹) • (t k j * t i l) else 0

private theorem rttEntry_of_isQuantum {t : Matrix ι ι B} {q : Rˣ} (ht : t.IsQuantum q)
    (i k j l : ι) : RTTEntry t q i k j l := by
  unfold RTTEntry
  have hq : (q : R) * ↑q⁻¹ = 1 := Units.mul_inv q
  rcases lt_trichotomy i k with hik | rfl | hki <;> rcases lt_trichotomy j l with hjl | rfl | hlj
  · rw [ht.mul_eq_mul_sub_of_lt_of_lt hik hjl]
    simp [hik.ne, hjl.ne, not_lt_of_gt hik, hjl]
  · simp [hik.ne, not_lt_of_gt hik, ht.mul_eq_smul_mul_of_lt hik]
  · simp [hik.ne, hlj.ne', not_lt_of_gt hik, not_lt_of_gt hlj, (ht.commute_of_lt_of_lt hik hlj).eq]
  · rw [ht.mul_eq_inv_smul_mul_of_lt (i := i) hjl]
    simp only [ite_true, hjl.ne, ite_false, lt_irrefl, hjl]
    module
  · simp
  · rw [ht.mul_eq_inv_smul_mul_of_lt (i := i) hlj]
    simp only [ite_true, hlj.ne', ite_false, lt_irrefl, not_lt_of_gt hlj, smul_smul, hq, one_smul,
      add_zero]
  · simp [hki.ne', hjl.ne, hki, hjl, (ht.commute_of_lt_of_lt hki hjl).eq]
  · simp only [hki.ne', ite_false, hki, ite_true, lt_irrefl, add_zero, one_smul,
      ht.mul_eq_smul_mul_of_lt hki, smul_smul]
    match_scalars
    linear_combination -hq
  · rw [ht.mul_eq_mul_sub_of_lt_of_lt hki hlj, (ht.commute_of_lt_of_lt hki hlj).eq]
    simp [hki.ne', hlj.ne', hki, not_lt_of_gt hlj]

private theorem isQuantum_of_rttEntry {t : Matrix ι ι B} {q : Rˣ}
    (h : ∀ i k j l, RTTEntry t q i k j l) : t.IsQuantum q := by
  have hcomm ⦃i j k l : ι⦄ (hik : i < k) (hlj : l < j) : Commute (t i j) (t k l) := by
    simpa [Commute, SemiconjBy, RTTEntry, hik.ne, hlj.ne', not_lt_of_gt hik, not_lt_of_gt hlj]
      using h i k j l
  refine ⟨hcomm, fun i j k l hki hlj => ?_, fun i j l hlj => ?_, fun i k j hik => ?_⟩
  · have hijkl := h i k j l
    simp only [RTTEntry, hki.ne', hlj.ne', hki, not_lt_of_gt hlj, ite_true, ite_false, one_smul,
      add_zero] at hijkl
    rw [← hijkl, (hcomm hki hlj).eq]
    abel
  · have hiijl := h i i j l
    simp only [RTTEntry, hlj.ne', not_lt_of_gt hlj, lt_irrefl, ite_true, ite_false, one_smul,
      add_zero] at hiijl
    rw [← hiijl, smul_smul, Units.inv_mul, one_smul]
  · simpa [RTTEntry, hik.ne, not_lt_of_gt hik] using h i k j j

/-- The identity matrix is a quantum matrix. -/
theorem IsQuantum.one (q : Rˣ) : (1 : Matrix ι ι B).IsQuantum q where
  commute_of_lt_of_lt i j k l _ _ := by
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  mul_eq_mul_sub_of_lt_of_lt i j k l hki hlj := by
    simp only [Matrix.one_apply]
    split_ifs <;> simp_all [hlj.ne', lt_asymm hlj]
  mul_eq_inv_smul_mul_of_lt i j l hlj := by
    simp only [Matrix.one_apply]
    split_ifs <;> simp_all [hlj.ne']
  mul_eq_smul_mul_of_lt i k j hik := by
    simp only [Matrix.one_apply]
    split_ifs <;> simp_all

variable [Fintype ι]

/-- The relations of a quantum matrix are the Faddeev–Reshetikhin–Takhtajan relation
`R T₁T₂ = T₂T₁ R`, where `T₁T₂ = t ⊗ₖ t` has entries `t i j * t k l`, its conjugate `T₂T₁` by the
flip of `ι × ι` has entries `t k l * t i j`, and `R` is `TauCeti.quantumRMatrix ι q`. -/
theorem isQuantum_iff_quantumRMatrix_mul {t : Matrix ι ι B} {q : Rˣ} :
    t.IsQuantum q ↔ (quantumRMatrix ι q).map (algebraMap R B) * (t ⊗ₖ t) =
      (t ⊗ₖ t).submatrix Prod.swap Prod.swap * (quantumRMatrix ι q).map (algebraMap R B) := by
  have hentry (i k j l : ι) :
      ((quantumRMatrix ι q).map (algebraMap R B) * (t ⊗ₖ t)) (i, k) (j, l) =
          ((t ⊗ₖ t).submatrix Prod.swap Prod.swap *
            (quantumRMatrix ι q).map (algebraMap R B)) (i, k) (j, l) ↔
        RTTEntry t q i k j l := by
    rw [quantumRMatrix_map_mul_apply, mul_quantumRMatrix_map_apply]
    simp only [kronecker_apply, submatrix_apply, Prod.swap_prod_mk, RTTEntry]
  refine ⟨fun ht => ?_, fun h => isQuantum_of_rttEntry fun i k j l => ?_⟩
  · ext ⟨i, k⟩ ⟨j, l⟩
    exact (hentry i k j l).2 (rttEntry_of_isQuantum ht i k j l)
  · exact (hentry i k j l).1 (congrFun₂ h (i, k) (j, l))

/-- **Manin's theorem.** The product of two quantum matrices is a quantum matrix, provided every
entry of the first commutes with every entry of the second. -/
theorem IsQuantum.mul {t u : Matrix ι ι B} {q : Rˣ} (ht : t.IsQuantum q) (hu : u.IsQuantum q)
    (h : ∀ a b c d, Commute (t a b) (u c d)) : (t * u).IsQuantum q := by
  rw [isQuantum_iff_quantumRMatrix_mul] at ht hu ⊢
  have hcomm : ∀ a b c d, Commute (u a b) (t c d) := fun a b c d => (h c d a b).symm
  rw [mul_kronecker_mul_of_commute t u t u hcomm, submatrix_mul _ _ _ _ _ Prod.swap_bijective,
    ← Matrix.mul_assoc, ht, Matrix.mul_assoc, hu, Matrix.mul_assoc]

end Matrix

namespace Matrix.IsQuantum

variable {R : Type*} [CommRing R] {B C : Type*} [Ring B] [Algebra R B] [Ring C] [Algebra R C]
variable {ι : Type*} [LinearOrder ι]

/-- An algebra map sends a quantum matrix to a quantum matrix. -/
theorem map {t : Matrix ι ι B} {q : Rˣ} (ht : t.IsQuantum q) (f : B →ₐ[R] C) :
    (t.map f).IsQuantum q where
  commute_of_lt_of_lt _ _ _ _ hik hlj := (ht.commute_of_lt_of_lt hik hlj).map f
  mul_eq_mul_sub_of_lt_of_lt _ _ _ _ hki hlj := by
    simpa only [map_apply, map_mul, map_sub, map_smul] using
      congrArg f (ht.mul_eq_mul_sub_of_lt_of_lt hki hlj)
  mul_eq_inv_smul_mul_of_lt _ _ _ hlj := by
    simpa only [map_apply, map_mul, map_smul] using congrArg f (ht.mul_eq_inv_smul_mul_of_lt hlj)
  mul_eq_smul_mul_of_lt _ _ _ hik := by
    simpa only [map_apply, map_mul, map_smul] using congrArg f (ht.mul_eq_smul_mul_of_lt hik)

private theorem pow_mul_pow_of_mul_eq_smul_mul {u v : B} {c : Rˣ}
    (h : u * v = (c : R) • (v * u)) (a b : ℕ) :
    u ^ a * v ^ b = ((c ^ (a * b) : Rˣ) : R) • (v ^ b * u ^ a) := by
  have h1 : SemiconjBy (v ^ b) ((c : R) ^ b • u) u := by
    rw [SemiconjBy, mul_smul_comm, TauCeti.mul_pow_of_mul_eq_smul_mul h b]
  simpa only [smul_pow, mul_smul_comm, ← pow_mul, mul_comm b a, Units.val_pow_eq_pow_val] using
    (h1.pow_right a).eq.symm

/-- In a quantum matrix, powers of two entries in the same column `q`-commute:
`t i j ^ a * t k j ^ b = (q ^ (a * b) : Rˣ) • (t k j ^ b * t i j ^ a)` when `i < k`. -/
theorem pow_mul_pow_eq_smul_mul_of_lt {t : Matrix ι ι B} {q : Rˣ} (ht : t.IsQuantum q)
    {i k j : ι} (hik : i < k) (a b : ℕ) :
    t i j ^ a * t k j ^ b = ((q ^ (a * b) : Rˣ) : R) • (t k j ^ b * t i j ^ a) :=
  pow_mul_pow_of_mul_eq_smul_mul (ht.mul_eq_smul_mul_of_lt hik) a b

/-- In a quantum matrix, powers of two entries in the same row `q⁻¹`-commute:
`t i j ^ a * t i l ^ b = ((q⁻¹) ^ (a * b) : Rˣ) • (t i l ^ b * t i j ^ a)` when `l < j`. -/
theorem pow_mul_pow_eq_inv_smul_mul_of_lt {t : Matrix ι ι B} {q : Rˣ} (ht : t.IsQuantum q)
    {i j l : ι} (hlj : l < j) (a b : ℕ) :
    t i j ^ a * t i l ^ b = (((q⁻¹ : Rˣ) ^ (a * b) : Rˣ) : R) • (t i l ^ b * t i j ^ a) :=
  pow_mul_pow_of_mul_eq_smul_mul (ht.mul_eq_inv_smul_mul_of_lt hlj) a b

end Matrix.IsQuantum

namespace Matrix

/-- Along a scalar tower `R → S → B`, a matrix in `B` is quantum for
`Units.map (algebraMap R S) q` over `S` if and only if it is quantum for `q` over `R`. -/
@[simp]
theorem isQuantum_unitsMap_iff {R S B : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    {ι : Type*} [LinearOrder ι] {t : Matrix ι ι B} {q : Rˣ} :
    t.IsQuantum (Units.map (algebraMap R S : R →* S) q) ↔ t.IsQuantum q := by
  constructor <;> intro ht <;> exact
    { commute_of_lt_of_lt := ht.commute_of_lt_of_lt
      mul_eq_mul_sub_of_lt_of_lt := fun _ _ _ _ hki hlj => by
        simpa only [Units.coe_map, Units.coe_map_inv, MonoidHom.coe_ofClass, ← map_sub,
          algebraMap_smul] using ht.mul_eq_mul_sub_of_lt_of_lt hki hlj
      mul_eq_inv_smul_mul_of_lt := fun _ _ _ hlj => by
        simpa only [Units.coe_map_inv, MonoidHom.coe_ofClass, algebraMap_smul] using
          ht.mul_eq_inv_smul_mul_of_lt hlj
      mul_eq_smul_mul_of_lt := fun _ _ _ hik => by
        simpa only [Units.coe_map, MonoidHom.coe_ofClass, algebraMap_smul] using
          ht.mul_eq_smul_mul_of_lt hik }

end Matrix

end
