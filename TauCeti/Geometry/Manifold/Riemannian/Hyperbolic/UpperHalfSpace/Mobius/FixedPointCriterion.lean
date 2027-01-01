/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.FixedPoint
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Trace criterion for a fixed point in hyperbolic three-space

For `A : SL(2, ℂ)`, the following are equivalent:

* `A` fixes a point of `ℍ³ = UpperHalfSpace ℂ`;
* `A = 1`, `A = -1`, or the trace of `A` is a real number in `(-2, 2)`.

This is the complete fixed-point/trace classification for the Möbius action on `ℍ³`: central
elements `±1` fix everything, noncentral elements with real trace in `(-2, 2)` are elliptic and
fix a point, while noncentral elements with trace `±2` are parabolic and fix only a boundary point,
and all other elements are loxodromic/hyperbolic without a fixed point in `ℍ³`.

The existence direction for real trace in `(-2, 2)` is
`UpperHalfSpace.exists_smul_eq_self_of_trace_eq_ofReal`. The necessity direction and the sharp
case `trace = ±2 ⇒ A = ±1` are proved below; they are kept private so that this file can stand
alone before the separate trace-range result is merged.

## Main result

* `TauCeti.UpperHalfSpace.exists_smul_eq_self_iff_trace`: the complete fixed-point criterion.
-/

public section

noncomputable section

open Matrix ComplexConjugate Set
open scoped MatrixGroups

namespace TauCeti.UpperHalfSpace

/-- A unitary matrix in `SL(2, ℂ)` has real trace in `[-2, 2]`. -/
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

/-- Diagonal and row data of a unitary matrix in `SL(2, ℂ)`. -/
private lemma unitary_diag_rows {X : SL(2, ℂ)}
    (hX : ((X : Matrix (Fin 2) (Fin 2) ℂ)) ∈ unitaryGroup (Fin 2) ℂ) :
    X.val 1 1 = conj (X.val 0 0) ∧
      Complex.normSq (X.val 0 0) + Complex.normSq (X.val 0 1) = 1 ∧
      Complex.normSq (X.val 1 0) + Complex.normSq (X.val 1 1) = 1 ∧
      X.val.trace = ((2 * (X.val 0 0).re : ℝ) : ℂ) := by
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
  have hrow0 : Complex.normSq (M 0 0) + Complex.normSq (M 0 1) = 1 := by
    have h := congrFun (congrFun hM 0) 0
    have h' : ((Complex.normSq (M 0 0) + Complex.normSq (M 0 1) : ℝ) : ℂ) = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.star_apply,
        Complex.mul_conj, Complex.star_def] using h
    have hre := congrArg Complex.re h'
    simpa using hre
  have hrow1 : Complex.normSq (M 1 0) + Complex.normSq (M 1 1) = 1 := by
    have h := congrFun (congrFun hM 1) 1
    have h' : ((Complex.normSq (M 1 0) + Complex.normSq (M 1 1) : ℝ) : ℂ) = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.star_apply,
        Complex.mul_conj, Complex.star_def] using h
    have hre := congrArg Complex.re h'
    simpa using hre
  have htrace : M.trace = ((2 * (M 0 0).re : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_two, hdiag]
    have hconj : (M 0 0).re = (conj (M 0 0)).re := by simp
    rw [hconj]
    apply Complex.ext
    · simp; ring
    · simp
  simpa [M] using And.intro hdiag (And.intro hrow0 (And.intro hrow1 htrace))

/-- A unitary matrix in `SL(2, ℂ)` with trace `2` is the identity. -/
private lemma eq_one_of_trace_eq_two_of_unitary {X : SL(2, ℂ)}
    (hX : ((X : Matrix (Fin 2) (Fin 2) ℂ)) ∈ unitaryGroup (Fin 2) ℂ)
    (htr : X.val.trace = 2) : X = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := X
  obtain ⟨hdiag, hrow0, hrow1, htrace⟩ := unitary_diag_rows hX
  have hdiagM : M 1 1 = conj (M 0 0) := by simpa [M] using hdiag
  have hrow0M : Complex.normSq (M 0 0) + Complex.normSq (M 0 1) = 1 := by
    simpa [M] using hrow0
  have hrow1M : Complex.normSq (M 1 0) + Complex.normSq (M 1 1) = 1 := by
    simpa [M] using hrow1
  have htraceM : M.trace = ((2 * (M 0 0).re : ℝ) : ℂ) := by simpa [M] using htrace
  have hre1 : (M 0 0).re = 1 := by
    have h : ((2 * (M 0 0).re : ℝ) : ℂ) = 2 := by
      rw [← htraceM]
      simpa [M] using htr
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hle : Complex.normSq (M 0 0) ≤ 1 := by
    nlinarith [hrow0M, Complex.normSq_nonneg (M 0 1)]
  have hsq : Complex.normSq (M 0 0) =
      (M 0 0).re * (M 0 0).re + (M 0 0).im * (M 0 0).im :=
    Complex.normSq_apply (M 0 0)
  have him : (M 0 0).im = 0 := by
    have h1 : (M 0 0).im * (M 0 0).im ≤ 0 := by
      have h := hle; rw [hsq, hre1] at h; nlinarith
    exact mul_self_eq_zero.mp (le_antisymm h1 (mul_self_nonneg _))
  have hnormSq00 : Complex.normSq (M 0 0) = 1 := by
    rw [hsq, hre1, him]
    norm_num
  have hM00 : M 0 0 = 1 := Complex.ext (by simpa using hre1) (by simpa using him)
  have hM01 : M 0 1 = 0 := by
    have hns : Complex.normSq (M 0 1) = 0 := by
      nlinarith [hrow0M, hnormSq00, Complex.normSq_nonneg (M 0 1)]
    exact Complex.normSq_eq_zero.mp hns
  have hM11 : M 1 1 = 1 := by
    rw [hdiagM, hM00]
    simp
  have hM10 : M 1 0 = 0 := by
    have hns1 : Complex.normSq (M 1 1) = 1 := by
      rw [hM11]
      norm_num
    have hns : Complex.normSq (M 1 0) = 0 := by
      nlinarith [hrow1M, hns1, Complex.normSq_nonneg (M 1 0)]
    exact Complex.normSq_eq_zero.mp hns
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, hM00, hM01, hM10, hM11]

/-- A unitary matrix in `SL(2, ℂ)` with trace `-2` is `-1`. -/
private lemma eq_neg_one_of_trace_eq_neg_two_of_unitary {X : SL(2, ℂ)}
    (hX : ((X : Matrix (Fin 2) (Fin 2) ℂ)) ∈ unitaryGroup (Fin 2) ℂ)
    (htr : X.val.trace = -2) : X = -1 := by
  have hXneg : (((-X : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    have h := mem_unitaryGroup_iff.mp hX
    have hstar_neg : star (-(X : Matrix (Fin 2) (Fin 2) ℂ)) =
        - star (X : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      simp [Matrix.star_apply]
    rw [Matrix.SpecialLinearGroup.coe_neg, hstar_neg, neg_mul_neg]
    exact h
  have htrneg : (-X : SL(2, ℂ)).val.trace = 2 := by
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, htr]
    norm_num
  have h := eq_one_of_trace_eq_two_of_unitary hXneg htrneg
  simpa using congrArg Neg.neg h

/-- Data for an element fixing a point of `ℍ³`: real trace in `[-2, 2]`, with `trace = ±2` only
for the central elements `±1`. -/
private lemma trace_data_of_smul_eq_self {A : SL(2, ℂ)} {p : UpperHalfSpace ℂ}
    (hp : A • p = p) :
    A.val.trace = (A.val.trace.re : ℂ) ∧ -2 ≤ A.val.trace.re ∧ A.val.trace.re ≤ 2 ∧
      (A.val.trace = 2 → A = 1) ∧ (A.val.trace = -2 → A = -1) := by
  obtain ⟨B, hB⟩ := exists_smul_basePoint_eq p
  let C : SL(2, ℂ) := B⁻¹ * A * B
  have hC : C • (basePoint : UpperHalfSpace ℂ) = basePoint := by
    dsimp only [C]
    rw [mul_smul, mul_smul, hB, hp, ← hB, inv_smul_smul]
  have hCunitary : ((C : Matrix (Fin 2) (Fin 2) ℂ)) ∈ unitaryGroup (Fin 2) ℂ :=
    smul_basePoint_eq_basePoint_iff.mp hC
  have hAconj : A = B * C * B⁻¹ := by
    dsimp only [C]
    group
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [htraceC] using htr
  · simpa [htraceC] using hlo
  · simpa [htraceC] using hhi
  · intro h2
    have hC1 : C = 1 := eq_one_of_trace_eq_two_of_unitary hCunitary (by rw [htraceC]; exact h2)
    rw [hAconj, hC1]
    simp
  · intro hm2
    have hCneg : C = -1 :=
      eq_neg_one_of_trace_eq_neg_two_of_unitary hCunitary (by rw [htraceC]; exact hm2)
    rw [hAconj, hCneg]
    simp

/-- **Fixed-point criterion for `SL(2, ℂ)` on `ℍ³`**: an element fixes a point of hyperbolic
three-space exactly when it is `1`, is `-1`, or has real trace in `(-2, 2)`. -/
theorem exists_smul_eq_self_iff_trace {A : SL(2, ℂ)} :
    (∃ p : UpperHalfSpace ℂ, A • p = p) ↔
      A = 1 ∨ A = -1 ∨ ∃ r : ℝ, A.val.trace = (r : ℂ) ∧ r ∈ Ioo (-2) 2 := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨htr, hlo, hhi, h2, hm2⟩ := trace_data_of_smul_eq_self hp
    by_cases hlt : A.val.trace.re < 2
    · by_cases hgt : -2 < A.val.trace.re
      · exact Or.inr (Or.inr ⟨A.val.trace.re, htr, hgt, hlt⟩)
      · have hneg : A.val.trace.re = -2 := by linarith
        exact Or.inr (Or.inl (hm2 (by rw [htr, hneg]; norm_num)))
    · have hpos : A.val.trace.re = 2 := by linarith
      exact Or.inl (h2 (by rw [htr, hpos]; norm_num))
  · rintro (rfl | rfl | ⟨r, htr, hr⟩)
    · exact ⟨basePoint, one_smul _ _⟩
    · exact ⟨basePoint, smul_eq_of_mem_center
        (Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl)) _⟩
    · exact exists_smul_eq_self_of_trace_eq_ofReal htr hr

end TauCeti.UpperHalfSpace

end

end
