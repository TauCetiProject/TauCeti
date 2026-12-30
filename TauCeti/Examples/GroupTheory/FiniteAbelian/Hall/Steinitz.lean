/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Examples.GroupTheory.FiniteAbelian.Hall.SmallTypes
public import TauCeti.GroupTheory.FiniteAbelian.Hall.Steinitz
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Steinitz's theorem in degrees two and three

Let `p` be a prime. The column products `e_λ` of the partitions `λ` of `2` and `3` are

* `e_{(2)} = u_{(1)}² = u_{(2)} + (p + 1) u_{(1,1)}` and `e_{(1,1)} = u_{(1,1)}`,
* `e_{(3)} = u_{(1)}³ = u_{(3)} + (2p + 1) u_{(2,1)} + (p + 1) (p² + p + 1) u_{(1,1,1)}`,
  `e_{(2,1)} = u_{(1,1)} u_{(1)} = u_{(2,1)} + (p² + p + 1) u_{(1,1,1)}` and
  `e_{(1,1,1)} = u_{(1,1,1)}`.

So the matrices of the column products against the classes `u_λ` are unitriangular, and inverting
them writes each class as an integer polynomial in the classes `u_{(1^r)}` of the elementary abelian
groups. Under Steinitz's map `X_r ↦ u_{(1^{r+1})}`,

* `u_{(2)}` is the image of `X_0² - (p + 1) X_1`,
* `u_{(2,1)}` is the image of `X_0 X_1 - (p² + p + 1) X_2`,
* `u_{(3)}` is the image of `X_0³ - (2p + 1) X_0 X_1 + p (p² + p + 1) X_2`.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapter II, §2.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Theorem 2.6 ii).
-/

public section

namespace TauCeti.Examples.HallSteinitz

open FinAbPGroupClass HallSmallTypes MvPolynomial
open _root_.Finsupp (single)

variable {p : ℕ}

/-! ### Column products -/

/-- `e_{(2)} = u_{(1)}² = u_{(2)} + (p + 1) u_{(1,1)}`. -/
theorem elementaryProduct_two (hp : p.Prime) :
    elementaryProduct p ⟨2, .indiscrete 2⟩ =
      single ⟨2, .indiscrete 2⟩ 1 + single (columnClass 2) (p + 1 : ℤ) := by
  rw [elementaryProduct_indiscrete, List.replicate_succ, List.replicate_one,
    columnProduct_cons hp, columnProduct_singleton hp.one_lt, hallMul_one_one hp]

/-- `e_{(2,1)} = u_{(1,1)} u_{(1)} = u_{(2,1)} + (p² + p + 1) u_{(1,1,1)}`. -/
theorem elementaryProduct_twoOne (hp : p.Prime) :
    elementaryProduct p ⟨3, Nat.Partition.singletonSecondRow 1⟩ =
      single ⟨3, Nat.Partition.singletonSecondRow 1⟩ 1 +
        single (columnClass 3) (p ^ 2 + p + 1 : ℤ) := by
  rw [elementaryProduct_eq_columnProduct,
    TauCeti.Nat.Partition.conjugate_singletonSecondRow_one,
    TauCeti.Nat.Partition.sort_parts_singletonSecondRow, columnProduct_cons hp,
    columnProduct_singleton hp.one_lt, hallMul_one_oneOne hp]

/-- The expansion of `u_{(1)} (u_{(2)} + (p + 1) u_{(1,1)})`, the product of `u_{(1)}` and
`u_{(1)}²`. -/
private theorem hallMul_one_two_add_oneOne (hp : p.Prime) :
    hallMul p (single (columnClass 1) 1)
        (single ⟨2, .indiscrete 2⟩ 1 + single (columnClass 2) (p + 1 : ℤ)) =
      single ⟨3, .indiscrete 3⟩ 1 +
        single ⟨3, Nat.Partition.singletonSecondRow 1⟩ (2 * p + 1 : ℤ) +
          single (columnClass 3) ((p + 1) * (p ^ 2 + p + 1) : ℤ) := by
  rw [map_add, hallMul_one_two hp, ← Finsupp.smul_single_one (columnClass 2) (p + 1 : ℤ), map_smul,
    hallMul_one_oneOne hp]
  ext L
  simp only [add_apply, smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `e_{(3)} = u_{(1)}³ = u_{(3)} + (2p + 1) u_{(2,1)} + (p + 1) (p² + p + 1) u_{(1,1,1)}`. -/
theorem elementaryProduct_three (hp : p.Prime) :
    elementaryProduct p ⟨3, .indiscrete 3⟩ =
      single ⟨3, .indiscrete 3⟩ 1 +
        single ⟨3, Nat.Partition.singletonSecondRow 1⟩ (2 * p + 1 : ℤ) +
          single (columnClass 3) ((p + 1) * (p ^ 2 + p + 1) : ℤ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [elementaryProduct_indiscrete, List.replicate_succ, columnProduct_cons hp,
    ← elementaryProduct_indiscrete, elementaryProduct_two hp, hallMul_comm,
    hallMul_one_two_add_oneOne hp]

/-! ### The matrices of the column products -/

/-- The matrix of `e_{(2)}, e_{(1,1)}` against `u_{(2)}, u_{(1,1)}`. -/
theorem elementaryProduct_matrix_two (hp : p.Prime) :
    let u : Fin 2 → FinAbPGroupClass := ![⟨2, .indiscrete 2⟩, columnClass 2]
    Matrix.of (fun i j ↦ elementaryProduct p (u i) (u j)) = !![1, (p : ℤ) + 1; 0, 1] := by
  have h : (⟨2, .indiscrete 2⟩ : FinAbPGroupClass) ≠ columnClass 2 := by
    simp [columnClass_def, Nat.Partition.ext_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elementaryProduct_two hp, elementaryProduct_columnClass hp.one_lt, h, h.symm]

/-- The matrix of `e_{(2)}, e_{(1,1)}` against `u_{(2)}, u_{(1,1)}` has determinant `1`. -/
example (hp : p.Prime) :
    let u : Fin 2 → FinAbPGroupClass := ![⟨2, .indiscrete 2⟩, columnClass 2]
    (Matrix.of fun i j ↦ elementaryProduct p (u i) (u j)).det = 1 := by
  simp [elementaryProduct_matrix_two hp, Matrix.det_fin_two]

/-- The matrix of `e_{(3)}, e_{(2,1)}, e_{(1,1,1)}` against `u_{(3)}, u_{(2,1)}, u_{(1,1,1)}`. -/
theorem elementaryProduct_matrix_three (hp : p.Prime) :
    let u : Fin 3 → FinAbPGroupClass :=
      ![⟨3, .indiscrete 3⟩, ⟨3, Nat.Partition.singletonSecondRow 1⟩, columnClass 3]
    Matrix.of (fun i j ↦ elementaryProduct p (u i) (u j)) =
      !![1, 2 * (p : ℤ) + 1, (p + 1) * (p ^ 2 + p + 1);
         0, 1, p ^ 2 + p + 1;
         0, 0, 1] := by
  have h : (⟨3, .indiscrete 3⟩ : FinAbPGroupClass) ≠ columnClass 3 := by
    simp [columnClass_def, Nat.Partition.ext_iff]
  have h' : (⟨3, .indiscrete 3⟩ : FinAbPGroupClass) ≠
      ⟨3, Nat.Partition.singletonSecondRow 1⟩ := by
    simp [Nat.Partition.ext_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elementaryProduct_three hp, elementaryProduct_twoOne hp,
      elementaryProduct_columnClass hp.one_lt, h, h.symm, h', h'.symm, twoOne_ne_oneOneOne,
      twoOne_ne_oneOneOne.symm]

/-- The products `e_{(3)}, e_{(2,1)}, e_{(1,1,1)}` are a `ℤ`-basis of the part of degree `3` of the
Hall algebra: they are linearly independent and span the functions supported on the classes of
size `3`. -/
example (hp : p.Prime) :
    let e : Fin 3 → FinAbPGroupClass →₀ ℤ :=
      ![elementaryProduct p ⟨3, .indiscrete 3⟩,
        elementaryProduct p ⟨3, Nat.Partition.singletonSecondRow 1⟩,
        elementaryProduct p (columnClass 3)]
    LinearIndependent ℤ e ∧
      Submodule.span ℤ (Set.range e) = Finsupp.supported ℤ ℤ {A | A.1 = 3} := by
  intro e
  let u : Fin 3 → FinAbPGroupClass :=
    ![⟨3, .indiscrete 3⟩, ⟨3, Nat.Partition.singletonSecondRow 1⟩, columnClass 3]
  have he : e = fun i ↦ elementaryProduct p (u i) := by
    ext1 i
    fin_cases i <;> rfl
  refine ⟨.of_comp
    (LinearMap.pi fun j ↦ FunLike.evalLinearMap ℤ (FinAbPGroupClass →₀ ℤ) (u j)) ?_,
    le_antisymm ?_ ?_⟩
  · have h := Matrix.linearIndependent_rows_of_det_ne_zero
      (A := Matrix.of fun i j ↦ elementaryProduct p (u i) (u j))
      (by simp [u, elementaryProduct_matrix_three hp, Matrix.det_fin_three])
    convert h using 1
    ext i j
    simp [he]
  · rw [Submodule.span_le, he]
    rintro _ ⟨i, rfl⟩
    refine (Finsupp.mem_supported ℤ _).2 fun B hB ↦ ?_
    obtain ⟨h, -⟩ := (elementaryProduct_unitriangular hp (u i)).2 B (by simpa using hB)
    rw [Set.mem_ofPred_eq, h]
    fin_cases i <;> simp [u]
  · -- Each class is a combination of the column products, by back substitution.
    have hmem (i : Fin 3) : e i ∈ Submodule.span ℤ (Set.range e) :=
      Submodule.subset_span ⟨i, rfl⟩
    have h3 : single (columnClass 3) (1 : ℤ) ∈ Submodule.span ℤ (Set.range e) := by
      simpa [e, elementaryProduct_columnClass hp.one_lt] using hmem 2
    have h21 : single ⟨3, Nat.Partition.singletonSecondRow 1⟩ (1 : ℤ) ∈
        Submodule.span ℤ (Set.range e) := by
      have := Submodule.sub_mem _ (hmem 1) (Submodule.smul_mem _ (p ^ 2 + p + 1 : ℤ) h3)
      simpa [e, elementaryProduct_twoOne hp] using this
    have h1 : single ⟨3, .indiscrete 3⟩ (1 : ℤ) ∈ Submodule.span ℤ (Set.range e) := by
      have := Submodule.sub_mem _ (Submodule.sub_mem _ (hmem 0)
        (Submodule.smul_mem _ ((p + 1) * (p ^ 2 + p + 1) : ℤ) h3))
        (Submodule.smul_mem _ (2 * p + 1 : ℤ) h21)
      simpa [e, elementaryProduct_three hp] using this
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨A, hA, rfl⟩
    obtain rfl | rfl | rfl := eq_of_fst_eq_three hA
    exacts [h1, h21, h3]

/-! ### Steinitz's map -/

/-- `X_0² ↦ u_{(1)}² = u_{(2)} + (p + 1) u_{(1,1)}`. -/
theorem steinitzMap_X_zero_sq (hp : p.Prime) :
    steinitzMap p (X 0 ^ 2) =
      single ⟨2, .indiscrete 2⟩ 1 + single (columnClass 2) (p + 1 : ℤ) := by
  rw [sq, steinitzMap_mul hp, steinitzMap_X hp.one_lt, hallMul_one_one hp]

/-- `X_1 ↦ u_{(1,1)}`. -/
example (hp : p.Prime) : steinitzMap p (X 1) = single (columnClass 2) 1 :=
  steinitzMap_X hp.one_lt 1

/-- `X_0 X_1 ↦ u_{(1)} u_{(1,1)} = u_{(2,1)} + (p² + p + 1) u_{(1,1,1)}`. -/
theorem steinitzMap_X_zero_mul_X_one (hp : p.Prime) :
    steinitzMap p (X 0 * X 1) =
      single ⟨3, Nat.Partition.singletonSecondRow 1⟩ 1 +
        single (columnClass 3) (p ^ 2 + p + 1 : ℤ) := by
  rw [steinitzMap_mul hp, steinitzMap_X hp.one_lt, steinitzMap_X hp.one_lt, hallMul_one_oneOne hp]

/-- `X_0³ ↦ u_{(1)}³ = u_{(3)} + (2p + 1) u_{(2,1)} + (p + 1) (p² + p + 1) u_{(1,1,1)}`. -/
theorem steinitzMap_X_zero_cube (hp : p.Prime) :
    steinitzMap p (X 0 ^ 3) =
      single ⟨3, .indiscrete 3⟩ 1 +
        single ⟨3, Nat.Partition.singletonSecondRow 1⟩ (2 * p + 1 : ℤ) +
          single (columnClass 3) ((p + 1) * (p ^ 2 + p + 1) : ℤ) := by
  rw [pow_succ', steinitzMap_mul hp, steinitzMap_X hp.one_lt, steinitzMap_X_zero_sq hp,
    hallMul_one_two_add_oneOne hp]

/-- `u_{(2)}` is the image of `X_0² - (p + 1) X_1`. -/
theorem steinitzMap_eq_single_two (hp : p.Prime) :
    steinitzMap p (X 0 ^ 2 - C (p + 1 : ℤ) * X 1) = single ⟨2, .indiscrete 2⟩ 1 := by
  rw [← smul_eq_C_mul, map_sub, map_smul, steinitzMap_X_zero_sq hp, steinitzMap_X hp.one_lt]
  simp

/-- `u_{(2,1)}` is the image of `X_0 X_1 - (p² + p + 1) X_2`. -/
theorem steinitzMap_eq_single_twoOne (hp : p.Prime) :
    steinitzMap p (X 0 * X 1 - C (p ^ 2 + p + 1 : ℤ) * X 2) =
      single ⟨3, Nat.Partition.singletonSecondRow 1⟩ 1 := by
  rw [← smul_eq_C_mul, map_sub, map_smul, steinitzMap_X_zero_mul_X_one hp, steinitzMap_X hp.one_lt]
  simp

/-- `u_{(3)}` is the image of `X_0³ - (2p + 1) X_0 X_1 + p (p² + p + 1) X_2`. -/
theorem steinitzMap_eq_single_three (hp : p.Prime) :
    steinitzMap p (X 0 ^ 3 - C (2 * p + 1 : ℤ) * (X 0 * X 1) +
        C (p * (p ^ 2 + p + 1) : ℤ) * X 2) = single ⟨3, .indiscrete 3⟩ 1 := by
  rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_add, map_sub, map_smul, map_smul,
    steinitzMap_X_zero_cube hp, steinitzMap_X_zero_mul_X_one hp, steinitzMap_X hp.one_lt]
  ext L
  simp only [add_apply, sub_apply, smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> ring

end TauCeti.Examples.HallSteinitz
