/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.Data.Int.Interval
import TauCeti.Analysis.Convex.Polyhedron.IntegralVertex
import TauCeti.Data.SignType.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.GhouilaHouri
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

/-!
# Ghouila-Houri's characterisation of totally unimodular matrices

An integer matrix `A` is totally unimodular if and only if every finite set `R` of rows has signs
`ε i ∈ {1, -1}` (`i ∈ R`) such that the signed row sum `∑ i ∈ R, ε i * A i j` is `0`, `1` or `-1`
in every column `j`.

The sufficient direction is `Matrix.IsTotallyUnimodular.of_forall_finset_signs`. For the
necessary direction, restrict `A` to the rows `R` and keep one column of each kind; there are
finitely many kinds, since all entries are `0`, `1` or `-1`. For the resulting matrix `M` with
column sums `d`, the polytope of `y` with `0 ≤ y ≤ 1` and `⌊d / 2⌋ ≤ yᵀ M ≤ ⌈d / 2⌉` contains
`y = 1 / 2`. Its constraint matrix is `Mᵀ` and the identity stacked on their negatives, which is
totally unimodular, so the polytope has an integer point
(`Matrix.IsTotallyUnimodular.exists_integral_isMaxOn` for the zero objective), a `0`-`1` vector
`y`. Then `ε = 1 - 2 y` is a signing.

## Main statements

* `Matrix.isTotallyUnimodular_iff_forall_finset_signs`: Ghouila-Houri's characterisation.

## References

* A. Ghouila-Houri, *Caractérisation des matrices totalement unimodulaires*, C. R. Acad. Sci.
  Paris 254 (1962), 1192-1194. The characterisation is due to Ghouila-Houri.
* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, Chichester, 1986,
  Theorem 19.3 (iv), which states the characterisation.
-/

public section

open Finset

namespace Matrix

/-- A totally unimodular integer matrix with finitely many rows and columns has a `0`-`1` vector
`y` whose combination of rows lies between the floor and the ceiling of half the column sums. -/
private theorem IsTotallyUnimodular.exists_zero_one_halving {ι κ : Type*} [Fintype ι]
    [Finite κ] {M : Matrix ι κ ℤ} (hM : M.IsTotallyUnimodular) :
    ∃ y : ι → ℤ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      ∀ j, (∑ i, M i j) / 2 ≤ ∑ i, M i j * y i ∧ ∑ i, M i j * y i ≤ (∑ i, M i j + 1) / 2 := by
  classical
  set N : Matrix ((κ ⊕ ι) ⊕ (κ ⊕ ι)) ι ℤ := fromRows (fromRows Mᵀ 1) (-fromRows Mᵀ 1) with hN
  have hNtu : N.IsTotallyUnimodular :=
    ((fromRows_one_isTotallyUnimodular_iff _).2 hM.transpose).fromRows_neg
  set b : (κ ⊕ ι) ⊕ (κ ⊕ ι) → ℤ := Sum.elim (Sum.elim (fun j ↦ (∑ i, M i j + 1) / 2) 1)
    (Sum.elim (fun j ↦ -((∑ i, M i j) / 2)) 0) with hb
  set P := {x : ι → ℝ | N.map ((↑) : ℤ → ℝ) *ᵥ x ≤ fun r ↦ (b r : ℝ)} with hP
  have hmem : ∀ x, x ∈ P ↔ ((∀ j, ∑ i, (M i j : ℝ) * x i ≤ ((∑ i, M i j + 1) / 2 : ℤ)) ∧
      ∀ i, x i ≤ 1) ∧ ((∀ j, (((∑ i, M i j) / 2 : ℤ) : ℝ) ≤ ∑ i, (M i j : ℝ) * x i) ∧
      ∀ i, 0 ≤ x i) := by
    intro x
    simp [hP, hN, hb, Pi.le_def, Sum.forall, fromRows_map, Matrix.map_neg, neg_mulVec,
      mulVec_apply_eq_sum]
  have hhalf : (fun _ ↦ 1 / 2 : ι → ℝ) ∈ P := by
    -- at `1 / 2` the combination of rows is half the integer column sum
    have hd : ∀ j, ∑ i, (M i j : ℝ) * (1 / 2) = ((∑ i, M i j : ℤ) : ℝ) / 2 := fun j ↦ by
      rw [← sum_mul]
      push_cast
      ring
    refine (hmem _).2 ⟨⟨fun j ↦ ?_, fun _ ↦ by norm_num⟩, fun j ↦ ?_, fun _ ↦ by norm_num⟩
    · rw [hd j, div_le_iff₀ two_pos]
      exact_mod_cast (by omega : ∑ i, M i j ≤ (∑ i, M i j + 1) / 2 * 2)
    · rw [hd j, le_div_iff₀ two_pos]
      exact_mod_cast (by omega : (∑ i, M i j) / 2 * 2 ≤ ∑ i, M i j)
  -- every point of `P` maximises the zero function, so `P` has an integer point
  obtain ⟨z, hz, hint, -⟩ :=
    hNtu.exists_integral_isMaxOn (c := 0) hhalf (isMaxOn_iff.2 fun _ _ ↦ by simp)
  choose y hy using hint
  have hzP := (hmem z).1 hz
  simp only [hy] at hzP
  refine ⟨y, fun i ↦ ⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩
  · exact_mod_cast hzP.2.2 i
  · exact_mod_cast hzP.1.2 i
  · exact_mod_cast hzP.2.1 j
  · exact_mod_cast hzP.1.1 j

/-- A totally unimodular integer matrix with finitely many rows and columns has a signing of all
its rows whose signed row sum has all entries `0`, `1` or `-1`. -/
private theorem IsTotallyUnimodular.exists_signs_of_finite {ι κ : Type*} [Fintype ι]
    [Finite κ] {M : Matrix ι κ ℤ} (hM : M.IsTotallyUnimodular) :
    ∃ ε : ι → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ j, ∑ i, ε i * M i j ∈ Set.range SignType.cast := by
  obtain ⟨y, hy, hyM⟩ := hM.exists_zero_one_halving
  refine ⟨fun i ↦ 1 - 2 * y i, fun i ↦ by obtain ⟨h0, h1⟩ := hy i; beta_reduce; omega, fun j ↦ ?_⟩
  have hsum : ∑ i, (1 - 2 * y i) * M i j = ∑ i, M i j - 2 * ∑ i, M i j * y i := by
    simp only [sub_mul, one_mul, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring
  have := hyM j
  rw [hsum, Int.mem_range_signType_cast_iff]
  omega

/-- The necessary direction of Ghouila-Houri's characterisation: every finite set of rows of a
totally unimodular integer matrix has a signing whose signed row sum has all entries `0`, `1`
or `-1`. -/
private theorem IsTotallyUnimodular.exists_finset_signs {m n : Type*} {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (R : Finset m) :
    ∃ ε : m → ℤ, (∀ i ∈ R, ε i = 1 ∨ ε i = -1) ∧
      ∀ j, ∑ i ∈ R, ε i * A i j ∈ Set.range SignType.cast := by
  classical
  -- the columns of `A` on the rows `R`; their entries are `0`, `1` or `-1`
  set C := Set.range fun j (i : R) ↦ A i j
  have hfin : C.Finite := (Set.Finite.pi fun _ ↦ Set.finite_Icc (-1 : ℤ) 1).subset <| by
    rintro _ ⟨j, rfl⟩
    exact Set.mem_univ_pi.2 fun i ↦ Int.mem_range_signType_cast_iff.1 (hA.apply (i : m) j)
  have := hfin.to_subtype
  -- one column of `A` of each kind
  obtain ⟨ε₀, hε₀, hs⟩ :=
    (hA.submatrix ((↑) : R → m) fun c : C ↦ c.property.choose).exists_signs_of_finite
  refine ⟨fun i ↦ if h : i ∈ R then ε₀ ⟨i, h⟩ else 1, fun i hi ↦ by simpa [hi] using hε₀ ⟨i, hi⟩,
    fun j ↦ ?_⟩
  have hcol : ∀ i : R, A i (Set.mem_range_self (f := fun j (i : R) ↦ A i j) j).choose = A i j :=
    congrFun (Set.mem_range_self (f := fun j (i : R) ↦ A i j) j).choose_spec
  have := hs ⟨_, Set.mem_range_self j⟩
  simp only [submatrix_apply, hcol] at this
  rw [← sum_coe_sort R]
  simpa using this

/-- **Ghouila-Houri's characterisation.** An integer matrix `A` is totally unimodular if and
only if every finite set `R` of rows has signs `ε i ∈ {1, -1}` (`i ∈ R`) such that the signed row
sum `∑ i ∈ R, ε i * A i j` is `0`, `1` or `-1` in every column `j`. -/
theorem isTotallyUnimodular_iff_forall_finset_signs {m n : Type*} (A : Matrix m n ℤ) :
    A.IsTotallyUnimodular ↔
      ∀ R : Finset m, ∃ ε : m → ℤ, (∀ i ∈ R, ε i = 1 ∨ ε i = -1) ∧
        ∀ j, ∑ i ∈ R, ε i * A i j ∈ Set.range SignType.cast :=
  ⟨fun hA ↦ hA.exists_finset_signs, IsTotallyUnimodular.of_forall_finset_signs⟩

end Matrix
