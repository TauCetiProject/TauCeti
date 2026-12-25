/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
import TauCeti.Analysis.InnerProductSpace.SingularValues.TraceDet
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# The largest trace over rotations

For a real square matrix `A` of order `n` with singular values `σ₀ ≥ ⋯ ≥ σₙ₋₁`, the largest value of
`tr (A R)` over the rotations `R ∈ SO(n)` is

* `σ₀ + ⋯ + σₙ₋₁` if `det A ≥ 0`,
* `σ₀ + ⋯ + σₙ₋₂ - σₙ₋₁` if `det A < 0`.

The smallest singular value `σₙ₋₁` is written `LinearMap.minimalStretch`. Over all orthogonal
matrices the largest value is always `σ₀ + ⋯ + σₙ₋₁`, by
`LinearMap.exists_linearIsometryEquiv_trace_comp_eq_kyFanSum`.

The maximum is attained since `A` can be carried to every diagonal matrix with the same singular
values and the same determinant by rotations on both sides,
`Matrix.exists_specialUnitary_mul_mul_specialUnitary_iff_singularValues_eq_and_det_eq`: for
`U A V = D` the rotation `V U` gives `tr (A V U) = tr D`. Only its existence is stated here, not the
formula of the Kabsch–Umeyama algorithm.

## Main results

* `Matrix.trace_mul_le_of_mem_specialOrthogonalGroup`: the bound for every rotation.
* `Matrix.exists_mem_specialOrthogonalGroup_trace_mul_eq`: a rotation that attains it.
* `Matrix.isGreatest_trace_mul_specialOrthogonalGroup`: the two together.

## References

* W. Kabsch, *A discussion of the solution for the best rotation to relate two sets of vectors*,
  Acta Cryst. A34 (1978), 827–828.
* J. Lawrence, J. Bernal and C. Witzgall, *A purely algebraic justification of the Kabsch–Umeyama
  algorithm*, 2019, arXiv:1902.03138v6, Theorem 1.
-/

public section

open scoped Matrix

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- For a rotation `R ∈ SO(n)`, the trace of `A R` is at most the sum of the singular values of `A`.
If `det A < 0`, it is at most this sum minus twice the smallest singular value. -/
theorem trace_mul_le_of_mem_specialOrthogonalGroup (A : Matrix m m ℝ) {R : Matrix m m ℝ}
    (hR : R ∈ specialOrthogonalGroup m ℝ) :
    (A * R).trace ≤ A.toEuclideanLin.kyFanSum (Fintype.card m) -
      if A.det < 0 then 2 * A.toEuclideanLin.minimalStretch else 0 := by
  have hσ : (A * R).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues :=
    singularValues_toEuclideanLin_mul_unitary A ⟨R, hR.1⟩
  have hK : (A * R).toEuclideanLin.kyFanSum = A.toEuclideanLin.kyFanSum := by
    ext n
    rw [LinearMap.kyFanSum_def, LinearMap.kyFanSum_def, hσ]
  have htr : LinearMap.trace ℝ _ (A * R).toEuclideanLin = (A * R).trace := by
    rw [← trace_toEuclideanCLM, coe_toEuclideanCLM_eq_toEuclideanLin]
  have hdet : (A * R).toEuclideanLin.det = A.det := by
    rw [toEuclideanLin, LinearMap.det_toLpLin, det_mul, (mem_specialOrthogonalGroup_iff.1 hR).2,
      mul_one]
  have hmin : (A * R).toEuclideanLin.minimalStretch = A.toEuclideanLin.minimalStretch := by
    rw [LinearMap.minimalStretch_def, LinearMap.minimalStretch_def, hσ]
  rw [← htr, ← hmin, ← hK, ← finrank_euclideanSpace (𝕜 := ℝ) (ι := m)]
  split_ifs with hA
  · exact LinearMap.trace_le_kyFanSum_sub_of_det_nonpos _ (hdet.trans_lt hA).le
  · rw [sub_zero]
    refine (Real.le_norm_self _).trans ?_
    simpa using! (A * R).toEuclideanLin.norm_trace_comp_linearIsometryEquiv_le_kyFanSum (.refl ℝ _)

/-- If the entries of a diagonal matrix have the singular values of `A` as absolute values, in
nonincreasing order, and the determinant of `A` as product, then the trace of `A R` is the sum of
these entries for some rotation `R`. -/
private theorem exists_trace_mul_eq_sum (A : Matrix m m ℝ) (d : m → ℝ)
    (hd : ∀ i, ‖d i‖ = A.toEuclideanLin.singularValues (Fintype.equivFin m i))
    (hdet : A.det = ∏ i, d i) :
    ∃ R ∈ specialOrthogonalGroup m ℝ, (A * R).trace = ∑ i, d i := by
  have hσ : A.toEuclideanLin.singularValues = (diagonal d).toEuclideanLin.singularValues := by
    ext i
    by_cases hi : i < Fintype.card m
    · have h := singularValues_toLin_diagonal (EuclideanSpace.basisFun m ℝ) d
        (Fintype.equivFin m).symm (fun i j hij ↦ by
          simpa [hd] using A.toEuclideanLin.singularValues_antitone hij) ⟨i, hi⟩
      rw [hd, Equiv.apply_symm_apply] at h
      rw [← h, toEuclideanLin_eq_toLin_orthonormal]
    · rw [LinearMap.singularValues_of_finrank_le _ (by simpa using hi),
        LinearMap.singularValues_of_finrank_le _ (by simpa using hi)]
  obtain ⟨U, V, h⟩ :=
    (exists_specialUnitary_mul_mul_specialUnitary_iff_singularValues_eq_and_det_eq A
      (diagonal d)).2 ⟨hσ, by rw [hdet, det_diagonal]⟩
  refine ⟨_, (V * U).property, ?_⟩
  rw [← trace_diagonal, h, Submonoid.coe_mul, ← Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc]

/-- **Optimal rotations exist.** Some rotation `R ∈ SO(n)` attains the bound of
`Matrix.trace_mul_le_of_mem_specialOrthogonalGroup` on the trace of `A R`. -/
theorem exists_mem_specialOrthogonalGroup_trace_mul_eq (A : Matrix m m ℝ) :
    ∃ R ∈ specialOrthogonalGroup m ℝ,
      (A * R).trace = A.toEuclideanLin.kyFanSum (Fintype.card m) -
        if A.det < 0 then 2 * A.toEuclideanLin.minimalStretch else 0 := by
  let e := Fintype.equivFin m
  set σ : ℕ → ℝ := ⇑A.toEuclideanLin.singularValues
  have hσ (i : ℕ) : 0 ≤ σ i := A.toEuclideanLin.singularValues_nonneg i
  have hprod : |A.det| = ∏ i, σ (e i) := by
    rw [← Real.norm_eq_abs, norm_det_eq_prod_singularValues]
    exact (e.prod_comp fun i ↦ σ i).symm
  have hsum : A.toEuclideanLin.kyFanSum (Fintype.card m) = ∑ i, σ (e i) := by
    rw [LinearMap.kyFanSum_def, e.sum_comp fun i : Fin _ ↦ σ i, Fin.sum_univ_eq_sum_range]
  split_ifs with hA
  · -- The last singular value gets the sign of the determinant.
    have : Nonempty m := by
      by_contra h
      rw [not_nonempty_iff] at h
      norm_num [det_isEmpty] at hA
    let l : m := e.symm ⟨Fintype.card m - 1, Nat.sub_one_lt Fintype.card_ne_zero⟩
    have hl : A.toEuclideanLin.minimalStretch = σ (e l) := by
      simp [l, σ, LinearMap.minimalStretch_def]
    obtain ⟨R, hR, h⟩ := A.exists_trace_mul_eq_sum
      (fun i ↦ (if i = l then -1 else 1) * σ (e i))
      (fun i ↦ by split_ifs <;> simp [abs_of_nonneg (hσ _), σ, e]) (by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ l fun _ ↦ (-1 : ℝ), ← hprod,
          abs_of_neg hA]
        simp)
    refine ⟨R, hR, ?_⟩
    have hs (i : m) : (if i = l then -1 else 1) * σ (e i) =
        σ (e i) - if i = l then 2 * σ (e i) else 0 := by
      split_ifs <;> ring
    rw [h, hsum, hl]
    simp [hs]
  · obtain ⟨R, hR, h⟩ := A.exists_trace_mul_eq_sum (fun i ↦ σ (e i))
      (fun i ↦ by simp [abs_of_nonneg (hσ _), σ, e]) (by rw [← hprod, abs_of_nonneg (not_lt.1 hA)])
    exact ⟨R, hR, by rw [h, hsum, sub_zero]⟩

/-- **The largest trace over rotations.** For a real square matrix `A` the largest trace of `A R`
over the rotations `R ∈ SO(n)` is the sum of the singular values of `A` if `det A ≥ 0`, and this sum
minus twice the smallest singular value if `det A < 0`. -/
theorem isGreatest_trace_mul_specialOrthogonalGroup (A : Matrix m m ℝ) :
    IsGreatest (Set.range fun R : specialOrthogonalGroup m ℝ ↦ (A * (R : Matrix m m ℝ)).trace)
      (A.toEuclideanLin.kyFanSum (Fintype.card m) -
        if A.det < 0 then 2 * A.toEuclideanLin.minimalStretch else 0) := by
  obtain ⟨R, hR, h⟩ := A.exists_mem_specialOrthogonalGroup_trace_mul_eq
  exact ⟨⟨⟨R, hR⟩, h⟩, Set.forall_mem_range.2 fun Q ↦
    A.trace_mul_le_of_mem_specialOrthogonalGroup Q.property⟩

end Matrix
