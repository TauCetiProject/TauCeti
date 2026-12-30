/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
import Mathlib.Analysis.CStarAlgebra.Unitization
import TauCeti.Algebra.Order.Star.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Trace
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL
import TauCeti.LinearAlgebra.Matrix.Rank.Kernel.ConjTranspose
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Local expectations, operator-norm contraction, and partial-trace annihilation

This file extends `TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra` with reusable
expectation, norm, scalar-compression, and kernel-inclusion results that do not depend on
topological quantum order predicates or quantum error-correcting code theory:

* `l2_opNorm_inclusion_le`: the local-algebra inclusion is a contraction for the `ℓ²` operator
  norm.
* The normalized local expectation `localExpectation hA P O = (O * partialTrace hA P).trace /
  P.trace`, with linearity, negation, nonzero state-scaling and zero-state simplification rules,
  adjoint compatibility, support and ambient inclusion invariance (`localExpectation_inclusion`,
  `localExpectation_inclusion_left`), positivity over star-ordered fields
  (`localExpectation_nonneg`), and the `ℓ²` operator-norm bound `‖localExpectation hA P O‖ ≤ ‖O‖`
  for any positive semidefinite `P` (`norm_localExpectation_le`).
* Scalar-compression trace laws for idempotents:
  `trace_mul_partialTrace_eq_mul_trace_of_mul_inclusion_mul_eq_smul`,
  `trace_inclusion_mul_eq_mul_trace_of_mul_inclusion_mul_eq_smul`, and
  `eq_localExpectation_of_mul_inclusion_mul_eq_smul`.
* Partial-trace annihilation and kernel-inclusion criteria over any star-ordered field:
  `inclusion_mul_eq_zero_iff_mul_partialTrace`, `mul_inclusion_eq_zero_iff_partialTrace_mul`,
  `mul_inclusion_mul_eq_zero_iff_of_posSemidef`, `annihilates_local_of_ker_partialTrace_le`,
  `ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero`, and
  `Matrix.PosSemidef.ker_partialTrace_le_of_subset`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti.QuantumSpin

section Norm

variable {L S 𝕜 : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] [RCLike 𝕜] {A Λ : Finset L}

/-- The local-algebra inclusion is a contraction for the `ℓ²` operator norm. -/
theorem l2_opNorm_inclusion_le (hA : A ⊆ Λ) (O : Matrix (A → S) (A → S) 𝕜) :
    ‖inclusion hA O‖ ≤ ‖O‖ :=
  NonUnitalStarAlgHom.norm_apply_le_of_continuous (𝕜 := 𝕜) (inclusion hA)
    (continuous_inclusion hA) O

end Norm

section LocalExpectation

variable {L S R : Type*} [DecidableEq L] [Fintype S] {A A' Λ Λ' : Finset L}

/-- The normalized expectation value of a local observable `O` on `A` against a matrix `P` on `Λ`,
defined via the reduced operator `partialTrace hA P`. When `P` is a nonzero idempotent satisfying
TQO-1 on `A` over a characteristic-zero star field, this is the unique scalar `c` with
`P * inclusion hA O * P = c • P`. -/
noncomputable def localExpectation [Semifield R] (hA : A ⊆ Λ)
    (P : Matrix (Λ → S) (Λ → S) R) (O : Matrix (A → S) (A → S) R) : R :=
  (O * partialTrace hA P).trace / P.trace

theorem localExpectation_def [Semifield R] (hA : A ⊆ Λ)
    (P : Matrix (Λ → S) (Λ → S) R) (O : Matrix (A → S) (A → S) R) :
    localExpectation hA P O = (O * partialTrace hA P).trace / P.trace :=
  (rfl)

theorem localExpectation_eq_trace_inclusion_mul_div [Semifield R] [DecidableEq S] [StarRing R]
    (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) (O : Matrix (A → S) (A → S) R) :
    localExpectation hA P O = (inclusion hA O * P).trace / P.trace := by
  rw [localExpectation_def, ← partialTrace_inclusion_mul, trace_partialTrace]

@[simp]
theorem localExpectation_zero [Semifield R] (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) :
    localExpectation hA P 0 = 0 := by
  simp [localExpectation_def]

@[simp]
theorem localExpectation_zero_left [Semifield R] (hA : A ⊆ Λ) (O : Matrix (A → S) (A → S) R) :
    localExpectation hA (0 : Matrix (Λ → S) (Λ → S) R) O = 0 := by
  simp [localExpectation_def]

/-- Scaling the state `P` by a nonzero scalar leaves `localExpectation hA P O` unchanged. -/
@[simp]
theorem localExpectation_smul_left [Semifield R] (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R)
    (O : Matrix (A → S) (A → S) R) {c : R} (hc : c ≠ 0) :
    localExpectation hA (c • P) O = localExpectation hA P O := by
  simp only [localExpectation_def, partialTrace_smul, mul_smul_comm, trace_smul, smul_eq_mul]
  exact mul_div_mul_left _ _ hc

@[simp]
theorem localExpectation_add [Semifield R] (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R)
    (O₁ O₂ : Matrix (A → S) (A → S) R) :
    localExpectation hA P (O₁ + O₂) = localExpectation hA P O₁ + localExpectation hA P O₂ := by
  simp [localExpectation_def, add_mul, trace_add, add_div]

@[simp]
theorem localExpectation_smul [Semifield R] (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R)
    (a : R) (O : Matrix (A → S) (A → S) R) :
    localExpectation hA P (a • O) = a * localExpectation hA P O := by
  simp [localExpectation_def, trace_smul, smul_eq_mul, mul_div_assoc]

@[simp]
theorem localExpectation_neg [Field R] (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R)
    (O : Matrix (A → S) (A → S) R) :
    localExpectation hA P (-O) = -localExpectation hA P O := by
  simp [localExpectation_def, neg_div]

@[simp]
theorem localExpectation_sub [Field R] (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R)
    (O₁ O₂ : Matrix (A → S) (A → S) R) :
    localExpectation hA P (O₁ - O₂) = localExpectation hA P O₁ - localExpectation hA P O₂ := by
  simp [localExpectation_def, sub_mul, trace_sub, sub_div]

/-- Whenever `P.trace ≠ 0`, `localExpectation hA P 1 = 1`. -/
@[simp]
theorem localExpectation_one [Semifield R] [DecidableEq S] (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : P.trace ≠ 0) :
    localExpectation hA P 1 = 1 := by
  rw [localExpectation_def, Matrix.one_mul, trace_partialTrace, div_self hP]

/-- For a Hermitian `P`, `localExpectation` commutes with conjugate transposition. -/
@[simp]
theorem localExpectation_conjTranspose [Semifield R] [StarRing R] (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : P.IsHermitian) (O : Matrix (A → S) (A → S) R) :
    localExpectation hA P Oᴴ = star (localExpectation hA P O) := by
  rw [localExpectation_def, localExpectation_def, star_div₀]
  congr 1
  · rw [← trace_conjTranspose, conjTranspose_mul, ← partialTrace_conjTranspose, hP.eq,
      trace_mul_comm]
  · rw [← trace_conjTranspose, hP.eq]

/-- For Hermitian `P` and `O`, `localExpectation hA P O` is self-adjoint. -/
theorem isSelfAdjoint_localExpectation [Semifield R] [StarRing R] (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : P.IsHermitian) {O : Matrix (A → S) (A → S) R}
    (hO : O.IsHermitian) :
    IsSelfAdjoint (localExpectation hA P O) := by
  rw [IsSelfAdjoint, ← localExpectation_conjTranspose hA hP O, hO.eq]

/-- Support independence: `localExpectation` of an observable supported on `A' ⊆ A` is the same
whether computed on `A` or on `A'`. -/
@[simp]
theorem localExpectation_inclusion [Semifield R] [DecidableEq S] [StarRing R]
    (hA' : A' ⊆ A) (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) (O : Matrix (A' → S) (A' → S) R) :
    localExpectation hA P (inclusion hA' O) = localExpectation (hA'.trans hA) P O := by
  rw [localExpectation_eq_trace_inclusion_mul_div,
    localExpectation_eq_trace_inclusion_mul_div, inclusion_inclusion]

/-- Ambient volume independence: enlarging the volume containing `P` does not change
`localExpectation`. -/
@[simp]
theorem localExpectation_inclusion_left [Semifield R] [CharZero R] [DecidableEq S] [StarRing R]
    [Nonempty S] (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ') (P : Matrix (Λ → S) (Λ → S) R)
    (O : Matrix (A → S) (A → S) R) :
    localExpectation (hA.trans hΛ) (inclusion hΛ P) O = localExpectation hA P O := by
  set c : R := (Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : R)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnum : (O * partialTrace (hA.trans hΛ) (inclusion hΛ P)).trace =
      c * (O * partialTrace hA P).trace := by
    simp only [← partialTrace_partialTrace hA hΛ, partialTrace_inclusion, partialTrace_smul,
      mul_smul_comm, trace_smul, smul_eq_mul, c]
  have htr : (inclusion hΛ P).trace = c * P.trace := by
    simp only [← trace_partialTrace hΛ (inclusion hΛ P), partialTrace_inclusion, trace_smul,
      smul_eq_mul, c]
  rw [localExpectation_def, localExpectation_def, hnum, htr, mul_div_mul_left _ _ hc]

/-- For positive semidefinite `P` and `O` over a star-ordered field, `localExpectation hA P O` is
nonnegative. -/
theorem localExpectation_nonneg [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef)
    {O : Matrix (A → S) (A → S) R} (hO : O.PosSemidef) :
    0 ≤ localExpectation hA P O := by
  classical
  let _ := StarOrderedRing.posMulReflectLT R
  have hnum : 0 ≤ (O * partialTrace hA P).trace := by
    simpa using hO.trace_conjTranspose_mul_mul_mul_nonneg (hP.quantumSpinPartialTrace hA)
      (1 : Matrix (A → S) (A → S) R)
  rw [localExpectation_def]
  exact div_nonneg hnum hP.trace_nonneg

open scoped ComplexOrder in
/-- For any positive semidefinite `P` over an `RCLike` field, `‖localExpectation hA P O‖ ≤ ‖O‖` in
the `ℓ²` operator norm. -/
theorem norm_localExpectation_le {𝕜 : Type*} [RCLike 𝕜] [DecidableEq S] (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) 𝕜) :
    ‖localExpectation hA P O‖ ≤ ‖O‖ := by
  by_cases htr : P.trace = 0
  · simp [localExpectation_def, htr]
  · have hle : ‖(O * partialTrace hA P).trace‖ ≤ ‖O‖ * ‖P.trace‖ := by
      simpa only [trace_partialTrace] using (hP.quantumSpinPartialTrace hA).norm_trace_mul_le O
    rw [localExpectation_def, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr htr)).mpr hle

/-- Taking traces of `P * inclusion hA O * P = c • P` for an idempotent `P` relates `c` to the
reduced operator `partialTrace hA P`. -/
theorem trace_mul_partialTrace_eq_mul_trace_of_mul_inclusion_mul_eq_smul
    [CommSemiring R] [DecidableEq S] [StarRing R]
    (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) R} (hP : IsIdempotentElem P)
    {O : Matrix (A → S) (A → S) R} {c : R} (hc : P * inclusion hA O * P = c • P) :
    (O * partialTrace hA P).trace = c * P.trace := by
  calc (O * partialTrace hA P).trace
      = (partialTrace hA (inclusion hA O * P)).trace := by rw [partialTrace_inclusion_mul]
    _ = (inclusion hA O * P).trace := trace_partialTrace hA _
    _ = (inclusion hA O * (P * P)).trace := by rw [hP.eq]
    _ = (P * inclusion hA O * P).trace := by
        rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    _ = (c • P).trace := by rw [hc]
    _ = c * P.trace := by rw [trace_smul, smul_eq_mul]

/-- Trace form of `P * inclusion hA O * P = c • P` in the ambient volume `Λ`. -/
theorem trace_inclusion_mul_eq_mul_trace_of_mul_inclusion_mul_eq_smul
    [CommSemiring R] [DecidableEq S] [StarRing R]
    (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) R} (hP : IsIdempotentElem P)
    {O : Matrix (A → S) (A → S) R} {c : R} (hc : P * inclusion hA O * P = c • P) :
    (inclusion hA O * P).trace = c * P.trace := by
  rw [← trace_partialTrace hA, partialTrace_inclusion_mul]
  exact trace_mul_partialTrace_eq_mul_trace_of_mul_inclusion_mul_eq_smul hA hP hc

/-- Uniqueness of the scalar `c` in `P * inclusion hA O * P = c • P` for a nonzero idempotent `P`
over a characteristic-zero star field. -/
theorem eq_localExpectation_of_mul_inclusion_mul_eq_smul
    [Field R] [CharZero R] [DecidableEq S] [StarRing R] (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : IsIdempotentElem P) (hP0 : P ≠ 0)
    {O : Matrix (A → S) (A → S) R} {c : R} (hc : P * inclusion hA O * P = c • P) :
    c = localExpectation hA P O := by
  have htr : P.trace ≠ 0 := mt hP.trace_eq_zero_iff.mp hP0
  rw [localExpectation_def,
    trace_mul_partialTrace_eq_mul_trace_of_mul_inclusion_mul_eq_smul hA hP hc,
    mul_div_cancel_right₀ _ htr]

end LocalExpectation

section PartialTraceAnnihilation

variable {L S R : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
  [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  {A A' Λ : Finset L}

omit [PartialOrder R] [StarOrderedRing R] in
private theorem mul_inclusion_eq_zero_iff_inclusion_conjTranspose_mul (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : P.IsHermitian) (O : Matrix (A → S) (A → S) R) :
    P * inclusion hA O = 0 ↔ inclusion hA Oᴴ * P = 0 := by
  have h : (inclusion hA Oᴴ * P)ᴴ = P * inclusion hA O := by
    rw [conjTranspose_mul, hP.eq, conjTranspose_inclusion, conjTranspose_conjTranspose]
  rw [← conjTranspose_eq_zero (M := P * inclusion hA O), ← h, conjTranspose_conjTranspose]

/-- For a positive semidefinite `P` over a star-ordered field, a local observable `O` on `A`
annihilates `P` on the left if and only if `O` annihilates the reduced operator `partialTrace hA P`
on the left. -/
theorem inclusion_mul_eq_zero_iff_mul_partialTrace (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) R) :
    inclusion hA O * P = 0 ↔ O * partialTrace hA P = 0 := by
  constructor
  · intro h0
    rw [← partialTrace_inclusion_mul hA O P, h0, partialTrace_zero]
  · intro h0
    set X := inclusion hA O
    have htr : (X * P * Xᴴ).trace = 0 := by
      calc (X * P * Xᴴ).trace = (Xᴴ * X * P).trace := by rw [trace_mul_cycle, Matrix.mul_assoc]
        _ = (inclusion hA (Oᴴ * O) * P).trace := by
            simp only [X, map_mul, ← conjTranspose_inclusion]
        _ = (Oᴴ * (O * partialTrace hA P)).trace := by
            rw [← trace_partialTrace hA, partialTrace_inclusion_mul, Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, trace_zero]
    have hdiag (σ : Λ → S) : (X * P * Xᴴ) σ σ = star (Xᴴ.col σ) ⬝ᵥ (P *ᵥ Xᴴ.col σ) := by
      simp only [Matrix.mul_apply, dotProduct, mulVec, Pi.star_apply, col_apply,
        conjTranspose_apply, star_star, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    have hsum : ∑ σ, star (Xᴴ.col σ) ⬝ᵥ (P *ᵥ Xᴴ.col σ) = 0 := by
      simpa only [trace, diag_apply, hdiag] using htr
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦
      hP.dotProduct_mulVec_nonneg (Xᴴ.col τ)).mp hsum
    have hPX : P * Xᴴ = 0 := by
      ext ρ σ
      have hcol : P *ᵥ Xᴴ.col σ = 0 := hP.dotProduct_mulVec_zero_iff.mp (hall σ (Finset.mem_univ σ))
      simpa only [← col_mul_eq_mulVec_col, col_apply, Matrix.zero_apply, Pi.zero_apply] using
        congrFun hcol ρ
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero,
      hP.isHermitian.eq] using congrArg conjTranspose hPX

/-- Right-multiplication version of `inclusion_mul_eq_zero_iff_mul_partialTrace`. -/
theorem mul_inclusion_eq_zero_iff_partialTrace_mul (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) R) :
    P * inclusion hA O = 0 ↔ partialTrace hA P * O = 0 := by
  rw [mul_inclusion_eq_zero_iff_inclusion_conjTranspose_mul hA hP.isHermitian O,
    inclusion_mul_eq_zero_iff_mul_partialTrace hA hP Oᴴ]
  have hr : (Oᴴ * partialTrace hA P)ᴴ = partialTrace hA P * O := by
    rw [conjTranspose_mul, (hP.isHermitian.quantumSpinPartialTrace hA).eq,
      conjTranspose_conjTranspose]
  rw [← conjTranspose_eq_zero (M := partialTrace hA P * O), ← hr, conjTranspose_conjTranspose]

/-- For positive semidefinite `P` and `O` over a star-ordered field, the compression
`P * inclusion hA O * P` vanishes if and only if `O * partialTrace hA P = 0`. -/
theorem mul_inclusion_mul_eq_zero_iff_of_posSemidef (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef)
    {O : Matrix (A → S) (A → S) R} (hO : O.PosSemidef) :
    P * inclusion hA O * P = 0 ↔ O * partialTrace hA P = 0 := by
  rw [← inclusion_mul_eq_zero_iff_mul_partialTrace hA hP]
  refine ⟨fun h ↦ ext_iff_mulVec.mpr fun v ↦ ?_,
    fun h ↦ by rw [Matrix.mul_assoc, h, Matrix.mul_zero]⟩
  rw [← mulVec_mulVec, zero_mulVec]
  refine (hO.quantumSpinInclusion hA).dotProduct_mulVec_zero_iff.mp ?_
  have hform : star (P *ᵥ v) ⬝ᵥ (inclusion hA O *ᵥ (P *ᵥ v)) =
      star v ⬝ᵥ ((P * inclusion hA O * P) *ᵥ v) := by
    simpa only [hP.isHermitian.eq] using
      (Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec P (inclusion hA O) P v v).symm
  rw [hform, h, zero_mulVec, dotProduct_zero]

/-- If `ker (partialTrace hA P) ≤ ker (partialTrace hA Q)` for Hermitian `P` and positive
semidefinite `Q` over a star-ordered field, then every local observable on `A` annihilating `P`
on the left also annihilates `Q`. -/
theorem annihilates_local_of_ker_partialTrace_le (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) R} (hP : P.IsHermitian) (hQ : Q.PosSemidef)
    (hker : LinearMap.ker (partialTrace hA P).mulVecLin ≤
      LinearMap.ker (partialTrace hA Q).mulVecLin)
    (O : Matrix (A → S) (A → S) R) (hzero : inclusion hA O * P = 0) :
    inclusion hA O * Q = 0 := by
  have hOP : O * partialTrace hA P = 0 := by
    rw [← partialTrace_inclusion_mul hA O P, hzero, partialTrace_zero]
  rw [inclusion_mul_eq_zero_iff_mul_partialTrace hA hQ]
  exact (hP.quantumSpinPartialTrace hA).mul_eq_zero_of_ker_mulVecLin_le
    (hQ.quantumSpinPartialTrace hA).isHermitian hker hOP

/-- Converse characterization of reduced-kernel inclusion via local left annihilators, for
positive semidefinite `P` and `Q` over a star-ordered field. -/
theorem ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    LinearMap.ker (partialTrace hA P).mulVecLin ≤ LinearMap.ker (partialTrace hA Q).mulVecLin ↔
      ∀ O : Matrix (A → S) (A → S) R, inclusion hA O * P = 0 → inclusion hA O * Q = 0 := by
  refine ⟨annihilates_local_of_ker_partialTrace_le hA hP.isHermitian hQ, fun h v hv ↦ ?_⟩
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  let O : Matrix (A → S) (A → S) R := Matrix.vecMulVec v (star v)
  have hmul_zero (M : Matrix (A → S) (A → S) R) (hM : M.IsHermitian) :
      O * M = 0 ↔ v = 0 ∨ M *ᵥ v = 0 := by
    dsimp only [O]
    rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_eq_zero, ← hM.eq, Matrix.vecMul_conjTranspose,
      star_star, hM.eq, star_eq_zero]
  have hOP : O * partialTrace hA P = 0 :=
    (hmul_zero _ (hP.isHermitian.quantumSpinPartialTrace hA)).mpr (Or.inr hv)
  have hOQ : O * partialTrace hA Q = 0 := by
    rw [← inclusion_mul_eq_zero_iff_mul_partialTrace hA hQ]
    exact h O ((inclusion_mul_eq_zero_iff_mul_partialTrace hA hP O).mpr hOP)
  rcases (hmul_zero _ (hQ.isHermitian.quantumSpinPartialTrace hA)).mp hOQ with rfl | hQv
  · simp
  · exact hQv

omit [DecidableEq S] in
/-- Reduced-kernel inclusion is inherited by smaller subregions `A' ⊆ A` for positive semidefinite
`P` and `Q` over a star-ordered field. -/
theorem _root_.Matrix.PosSemidef.ker_partialTrace_le_of_subset {hA : A ⊆ Λ}
    {P Q : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hker : LinearMap.ker (partialTrace hA P).mulVecLin ≤
      LinearMap.ker (partialTrace hA Q).mulVecLin) (hA' : A' ⊆ A) :
    LinearMap.ker (partialTrace (hA'.trans hA) P).mulVecLin ≤
      LinearMap.ker (partialTrace (hA'.trans hA) Q).mulVecLin := by
  classical
  rw [ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero (hA'.trans hA) hP hQ]
  intro O hO
  have hO' : inclusion hA (inclusion hA' O) * P = 0 := by rwa [inclusion_inclusion]
  simpa only [inclusion_inclusion] using
    annihilates_local_of_ker_partialTrace_le hA hP.isHermitian hQ hker (inclusion hA' O) hO'

end PartialTraceAnnihilation

end TauCeti.QuantumSpin
