/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.FixedPoint

/-!
# Trace of an element fixing a point of hyperbolic three-space

An element of `SL(2, ℂ)` fixing a point of `ℍ³ = UpperHalfSpace ℂ` is conjugate into the
stabilizer of the base point, hence into `SU(2)`. Its trace is therefore real and lies in
`[-2, 2]`. This complements `UpperHalfSpace.exists_smul_eq_self_of_trace_eq_ofReal`, which gives
existence of a fixed point for a real trace in `(-2, 2)`.

## Main results

* `TauCeti.UpperHalfSpace.trace_unitary_eq_ofReal`: a matrix in `SL(2, ℂ)` whose underlying
  matrix is unitary has real trace in `[-2, 2]`.
* `TauCeti.UpperHalfSpace.trace_eq_ofReal_of_smul_eq_self`: if `A : SL(2, ℂ)` fixes a point of
  `UpperHalfSpace ℂ`, then the trace of `A` is real and lies in `[-2, 2]`.
* `TauCeti.UpperHalfSpace.exists_smul_eq_self_imp_trace_mem_Icc`: the same statement with the
  trace written as a real number in `Set.Icc (-2) 2`.
-/

public section

noncomputable section

open Matrix ComplexConjugate Set
open scoped MatrixGroups

namespace TauCeti.UpperHalfSpace

/-- A matrix in `SL(2, ℂ)` whose underlying matrix is unitary has real trace in `[-2, 2]`. -/
private lemma trace_unitary_eq_ofReal {X : SL(2, ℂ)}
    (hX : ((X : Matrix (Fin 2) (Fin 2) ℂ)) ∈ unitaryGroup (Fin 2) ℂ) :
    X.val.trace = (X.val.trace.re : ℂ) ∧ -2 ≤ X.val.trace.re ∧ X.val.trace.re ≤ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := X
  have hMdet : M.det = 1 := X.det_coe
  have hM : M * star M = 1 := (mem_unitaryGroup_iff.mp hX)
  have hStar : star M = M.adjugate := by
    have hAdjMul : M.adjugate * M = 1 := by
      have h := Matrix.adjugate_mul M
      rw [hMdet] at h
      simpa using h
    calc
      star M = (M.adjugate * M) * star M := by rw [hAdjMul, one_mul]
      _ = M.adjugate * (M * star M) := by rw [mul_assoc]
      _ = M.adjugate := by rw [hM, mul_one]
  have hdiag : M 1 1 = conj (M 0 0) := by
    have h := congrFun (congrFun hStar 0) 0
    simpa [Matrix.adjugate_fin_two, Matrix.star_apply] using h.symm
  have hrow : Complex.normSq (M 0 0) + Complex.normSq (M 0 1) = 1 := by
    have h := congrFun (congrFun hM 0) 0
    have h' : ((Complex.normSq (M 0 0) + Complex.normSq (M 0 1) : ℝ) : ℂ) = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.star_apply,
        Complex.mul_conj, Complex.star_def] using h
    have hre := congrArg Complex.re h'
    simpa using hre
  have hle : Complex.normSq (M 0 0) ≤ 1 := by
    nlinarith [Complex.normSq_nonneg (M 0 1)]
  have hnorm : ‖M 0 0‖ ≤ 1 := by
    have hsq : ‖M 0 0‖ ^ 2 ≤ 1 := by
      rwa [← Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (M 0 0)]
  have htrace : M.trace = ((2 * (M 0 0).re : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_two, hdiag]
    have hconj : (M 0 0).re = (conj (M 0 0)).re := by simp
    rw [hconj]
    apply Complex.ext
    · simp; ring
    · simp
  have hre_abs : |(M 0 0).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hnorm
  refine ⟨?_, ?_, ?_⟩
  · rw [show X.val.trace = M.trace from rfl, htrace]
    simp
  · rw [show X.val.trace = M.trace from rfl, htrace]
    rw [Complex.ofReal_re]
    linarith [neg_abs_le (M 0 0).re]
  · rw [show X.val.trace = M.trace from rfl, htrace]
    rw [Complex.ofReal_re]
    linarith [le_abs_self (M 0 0).re]

/-- If `A : SL(2, ℂ)` fixes a point of hyperbolic three-space, then the trace of `A` is real and
lies in `[-2, 2]`. -/
theorem trace_eq_ofReal_of_smul_eq_self {A : SL(2, ℂ)} {p : UpperHalfSpace ℂ}
    (hp : A • p = p) :
    A.val.trace = (A.val.trace.re : ℂ) ∧ -2 ≤ A.val.trace.re ∧ A.val.trace.re ≤ 2 := by
  obtain ⟨B, hB⟩ := exists_smul_basePoint_eq p
  let C : SL(2, ℂ) := B⁻¹ * A * B
  have hC : C • (basePoint : UpperHalfSpace ℂ) = basePoint := by
    dsimp only [C]
    rw [mul_smul, mul_smul, hB, hp, ← hB, inv_smul_smul]
  have hCunitary : ((C : Matrix (Fin 2) (Fin 2) ℂ)) ∈ unitaryGroup (Fin 2) ℂ :=
    smul_basePoint_eq_basePoint_iff.mp hC
  have htraceC : C.val.trace = A.val.trace := by
    have hmat : C.val = B.val.adjugate * A.val * B.val := by
      simp [C, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    rw [hmat]
    calc
      (B.val.adjugate * A.val * B.val).trace =
          (B.val * (B.val.adjugate * A.val)).trace := by
        rw [Matrix.trace_mul_comm]
      _ = ((B.val * B.val.adjugate) * A.val).trace := by rw [mul_assoc]
      _ = A.val.trace := by
        have hBB : B.val * B.val.adjugate = 1 := by
          have h := Matrix.mul_adjugate B.val
          rw [B.det_coe] at h
          simpa using h
        rw [hBB, one_mul]
  obtain ⟨htr, hlo, hhi⟩ := trace_unitary_eq_ofReal hCunitary
  exact ⟨by simpa [htraceC] using htr, by simpa [htraceC] using hlo, by simpa [htraceC] using hhi⟩

/-- The trace of an element of `SL(2, ℂ)` fixing a point of `ℍ³` is a real number in `[-2, 2]`. -/
theorem exists_smul_eq_self_imp_trace_mem_Icc {A : SL(2, ℂ)} {p : UpperHalfSpace ℂ}
    (hp : A • p = p) : ∃ r : ℝ, A.val.trace = (r : ℂ) ∧ r ∈ Icc (-2) 2 := by
  obtain ⟨htr, hlo, hhi⟩ := trace_eq_ofReal_of_smul_eq_self hp
  exact ⟨A.val.trace.re, htr, hlo, hhi⟩

end TauCeti.UpperHalfSpace

end

end
