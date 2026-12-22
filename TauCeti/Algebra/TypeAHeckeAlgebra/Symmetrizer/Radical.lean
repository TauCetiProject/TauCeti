/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Eigenline
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
public import Mathlib.RingTheory.Jacobson.Radical
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Idempotents.Jacobson
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Full Hecke symmetrizers in the Jacobson radical

For a root `a` of the Hecke quadratic relation, the full weighted symmetrizer `C(a)` spans
a central line in the finite Hecke algebra.
Its quasi-idempotence scalar is `P(a) = ∑ w, a ^ (2 * length w)`. When this scalar
vanishes, the line is square-zero and lies in the Jacobson radical, over any commutative
coefficient ring. Over a field the converse holds: if `P(a)` is nonzero, the normalized
symmetrizer is an idempotent and its line meets the radical only at zero.

Thus at a singular parameter this entire central line disappears in the quotient by the
Jacobson radical, despite its coefficient at `T_1` in the standard `T_w` basis being one.
For the row symmetrizer the vanishing condition is exactly the vanishing of the quantum
factorial at `q²`. These statements also apply to the other Hecke root `a = -q⁻¹`, and
require neither distinct roots nor characteristic zero. On two strands with `q² = -1`,
the row criterion makes `T₀ - q` vanish modulo the radical. The resulting quotient is
isomorphic as an algebra to the coefficient field, via the scalar map and index character.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W : Type*} [Group W] [Fintype W]
variable {cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W} {a : R}

/-- A full weighted symmetrizer at a root of the Hecke quadratic relation whose normalization
vanishes belongs to the Jacobson radical. The coefficient ring may have zero divisors. -/
theorem parabolicEigenSum_univ_mem_jacobson_of_sum_eq_zero
    (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1)
    (hP : (∑ w : W, a ^ (2 * cs.length w)) = 0) :
    parabolicEigenSum (q := q) cs Set.univ a ∈ Ring.jacobson (TypeAHeckeAlgebra R q n) := by
  have hnil : IsNilpotent (parabolicEigenSum (q := q) cs Set.univ a) := by
    refine ⟨2, ?_⟩
    rw [pow_two, parabolicEigenSum_univ_mul_self cs ha, hP, zero_smul]
  exact TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
    (commute_parabolicEigenSum_univ ha y).symm.isNilpotent_mul_left hnil

section Field

variable {K : Type*} [Field K] {q : Kˣ} {a : K}

/-- Over a field, the full weighted symmetrizer at a root of the Hecke quadratic relation
lies in the Jacobson radical exactly when its quasi-idempotence scalar vanishes.
This includes repeated-root Hecke parameters. -/
theorem parabolicEigenSum_univ_mem_jacobson_iff
    (ha : a * a = ((q : K) - ↑q⁻¹) * a + 1) :
    parabolicEigenSum (q := q) cs Set.univ a ∈ Ring.jacobson (TypeAHeckeAlgebra K q n) ↔
      (∑ w : W, a ^ (2 * cs.length w)) = 0 := by
  refine ⟨fun hx ↦ ?_, parabolicEigenSum_univ_mem_jacobson_of_sum_eq_zero ha⟩
  by_contra hP
  have hu : IsUnit (∑ w : W, a ^ (2 * cs.length w)) := isUnit_iff_ne_zero.mpr hP
  have he := isIdempotentElem_smul_parabolicEigenSum_univ (q := q) cs ha hu
  have he0 := he.eq_zero_of_mem_jacobson
    (((Ring.jacobson (TypeAHeckeAlgebra K q n)).restrictScalars K).smul_mem _ hx)
  exact smul_ne_zero (Units.ne_zero _) (parabolicEigenSum_ne_zero cs Set.univ a) he0

/-- On the full symmetrizer line at a root of the Hecke quadratic relation, radical membership
is exactly annihilation by the normalization scalar. In particular its intersection with
the radical is either zero or the whole line. -/
theorem smul_parabolicEigenSum_univ_mem_jacobson_iff
    (ha : a * a = ((q : K) - ↑q⁻¹) * a + 1) (r : K) :
    r • parabolicEigenSum (q := q) cs Set.univ a ∈ Ring.jacobson (TypeAHeckeAlgebra K q n) ↔
      r * (∑ w : W, a ^ (2 * cs.length w)) = 0 := by
  by_cases hr : r = 0
  · simp [hr]
  have hmem : r • parabolicEigenSum (q := q) cs Set.univ a ∈ Ring.jacobson _ ↔
      parabolicEigenSum (q := q) cs Set.univ a ∈ Ring.jacobson _ := by
    simpa only [Submodule.restrictScalars_mem] using
      ((Ring.jacobson (TypeAHeckeAlgebra K q n)).restrictScalars K).smul_mem_iff hr
        (x := parabolicEigenSum (q := q) cs Set.univ a)
  rw [hmem, parabolicEigenSum_univ_mem_jacobson_iff ha, mul_eq_zero, or_iff_right hr]

/-- Over a field, the full weighted symmetrizer at a root of the Hecke quadratic relation
belongs to the Jacobson radical exactly when the quantum factorial at `a²` vanishes. -/
theorem parabolicEigenSum_univ_perm_mem_jacobson_iff
    (ha : a * a = ((q : K) - ↑q⁻¹) * a + 1) :
    parabolicEigenSum (q := q) (permCoxeterSystem n) Set.univ a ∈
        Ring.jacobson (TypeAHeckeAlgebra K q n) ↔
      (∏ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range d, a ^ (2 * j)) = 0 := by
  rw [parabolicEigenSum_univ_mem_jacobson_iff ha]
  simpa only [pow_mul] using
    (congrArg (· = 0) (sum_pow_permCoxeterSystem_length (a ^ 2) n)).to_iff

/-- The full row symmetrizer belongs to the Jacobson radical exactly at the singular
quantum-factorial specializations. -/
@[simp]
theorem parabolicEigenSum_univ_q_mem_jacobson_iff (q : Kˣ) (n : ℕ) :
    parabolicEigenSum (q := q) (permCoxeterSystem n) Set.univ (q : K) ∈
        Ring.jacobson (TypeAHeckeAlgebra K q n) ↔
      (∏ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range d, (q : K) ^ (2 * j)) = 0 := by
  exact parabolicEigenSum_univ_perm_mem_jacobson_iff (by simp [sub_mul])

/-- The full sign symmetrizer belongs to the Jacobson radical exactly when the quantum
factorial at `q⁻²` vanishes. -/
@[simp]
theorem parabolicEigenSum_univ_neg_inv_mem_jacobson_iff (q : Kˣ) (n : ℕ) :
    parabolicEigenSum (q := q) (permCoxeterSystem n) Set.univ (-(q : K)⁻¹) ∈
        Ring.jacobson (TypeAHeckeAlgebra K q n) ↔
      (∏ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range d, ((q : K)⁻¹) ^ (2 * j)) = 0 := by
  simpa only [pow_mul, neg_sq] using
    (parabolicEigenSum_univ_perm_mem_jacobson_iff (n := n) (a := -(q : K)⁻¹)
      (by simp [sub_mul]))

/-- At the repeated-root parameter `q² = -1`, the two-strand Hecke algebra modulo its
Jacobson radical is isomorphic as a `K`-algebra to the coefficient field. -/
theorem nonempty_quotient_jacobson_two_algEquiv_of_sq_eq_neg_one (q : Kˣ)
    (hq : (q : K) ^ 2 = -1) :
    Nonempty ((TypeAHeckeAlgebra K q 2 ⧸
      Ring.jacobson (TypeAHeckeAlgebra K q 2)) ≃ₐ[K] K) := by
  classical
  let J := Ring.jacobson (TypeAHeckeAlgebra K q 2)
  let π := Ideal.Quotient.mkₐ K J
  have hrow : 1 + (q : K) • T q (0 : Fin (2 - 1)) ∈ J := by
    rw [← parabolicEigenSum_univ_two]
    exact (parabolicEigenSum_univ_q_mem_jacobson_iff q 2).mpr (by
      norm_num [Finset.prod_Icc_succ_top, Finset.sum_range_succ, hq])
  have hi : (↑q⁻¹ : K) = -(q : K) := by
    apply (mul_left_inj' (Units.ne_zero q)).mp
    rw [q.inv_mul, neg_mul, ← pow_two, hq, neg_neg]
  have hT : π (T q 0) = algebraMap K _ (q : K) := by
    apply Ideal.Quotient.eq.mpr
    have hm := (J.restrictScalars K).smul_mem (↑q⁻¹ : K) hrow
    rw [smul_add, smul_smul, Units.inv_mul, one_smul] at hm
    rw [Submodule.restrictScalars_mem, hi, neg_smul,
      ← Algebra.algebraMap_eq_smul_one] at hm
    convert hm using 1
    abel
  let χ := (InfiniteTypeAHeckeAlgebra.indexCharacter K q).comp (toInfinite K q 2)
  have hπ : (Algebra.ofId K _).comp χ = π := by
    apply hom_ext
    intro i
    rw [Fin.eq_zero i]
    simpa [χ, π] using hT.symm
  refine ⟨(AlgEquiv.ofBijective (Algebra.ofId K _) ⟨(algebraMap K _).injective, ?_⟩).symm⟩
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨χ y, DFunLike.congr_fun hπ y⟩

end Field

end TauCeti.TypeAHeckeAlgebra
