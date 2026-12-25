/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Choi
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Checks: Choi matrices of the identity and of the completely depolarising map

On `M_n(ℂ) = CStarMatrix n n ℂ`, with matrix units `E_ij`:

* the identity has Choi matrix `∑ i j, E_ij ⊗ E_ij = n • P` (`choiMatrix_id_eq_smul`), where
  `P = TauCeti.rankOneHermitianProjector (vec 1)` is the projection onto the line spanned by
  `vec 1 = ∑ i, e_i ⊗ e_i` (`TauCeti.isStarProjection_rankOneHermitianProjector`), of rank `1`
  (`TauCeti.rank_rankOneHermitianProjector`, `rank_rankOneHermitianProjector_vec_one`). The Choi
  matrix has rank `1` (`rank_choiMatrix_id`), the number of Kraus operators of the decomposition
  `id = krausMap (fun _ => 1)` of `Matrix.krausMap_const_one`;
* the completely depolarising map `a ↦ (tr a / n) • 1` is the normalised trace
  `CStarMatrix.normalizedTrace` followed by `ℂ → M_n(ℂ)` (`depolarizing_apply`), and it is the
  Kraus map of the `n²` operators `E_ij / √n` (`krausMap_depolarizingKraus`). It is unital and
  trace preserving, and so is its trace dual (`depolarizing_one`, `trace_depolarizing`,
  `trace_krausTraceDual_depolarizingKraus`). Its Choi matrix is `n⁻¹ • 1`, of rank `n²`
  (`choiMatrix_depolarizing`, `rank_choiMatrix_depolarizing`), so every Kraus decomposition of it
  has at least `n²` operators (`sq_card_le_of_krausMap_eq_depolarizing`).

The Choi matrix of the transpose is computed in the module
`TauCeti.Examples.Analysis.CStarAlgebra.CompletelyPositiveMap`.

## References

* M.-D. Choi, *Completely positive linear maps on complex matrices*, Linear Algebra and its
  Applications 10 (1975), 285–290.
-/

public section

noncomputable section

open CStarMatrix Matrix
open scoped CStarAlgebra ComplexOrder

namespace TauCeti.Examples.ChoiChecks

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The identity -/

omit [DecidableEq n] in
/-- The identity of `M_n(ℂ)`, read on ordinary matrices, is the identity. -/
private theorem ofMatrix_symm_comp_id_comp_ofMatrix :
    ofMatrix.symm ∘ CompletelyPositiveMap.id (CStarMatrix n n ℂ) ∘ ofMatrix = id :=
  funext fun X => by simp

/-- The Choi matrix of the identity of `M_n(ℂ)` is `n • P`, where
`P = rankOneHermitianProjector (vec 1)` is the projection onto the line spanned by
`vec 1 = ∑ i, e_i ⊗ e_i`. -/
theorem choiMatrix_id_eq_smul :
    choiMatrix (ofMatrix.symm ∘ CompletelyPositiveMap.id (CStarMatrix n n ℂ) ∘ ofMatrix) =
      (Fintype.card n : ℂ) • rankOneHermitianProjector (1 : Matrix n n ℂ).vec := by
  rw [ofMatrix_symm_comp_id_comp_ofMatrix, choiMatrix_id, rankOneHermitianProjector_def,
    star_vec_one_dotProduct_vec_one, star_vec_one, smul_smul]
  rcases isEmpty_or_nonempty n with hn | hn
  · ext p
    exact isEmptyElim p.1
  · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

/-- The Choi matrix of the identity of `M_n(ℂ)` has rank `1`, the number of Kraus operators of
`id = krausMap (fun _ => 1)`. -/
theorem rank_choiMatrix_id [Nonempty n] :
    (choiMatrix (ofMatrix.symm ∘ CompletelyPositiveMap.id (CStarMatrix n n ℂ) ∘ ofMatrix)).rank =
      1 := by
  rw [← krausMap_const_one (ι := Unit), (rank_choiMatrix_krausMap_eq_card_iff _).mpr
    (linearIndependent_unique_iff.mpr one_ne_zero), Fintype.card_unit]

/-- The projection `rankOneHermitianProjector (vec 1)` onto the line spanned by
`vec 1 = ∑ i, e_i ⊗ e_i` has rank `1`. -/
theorem rank_rankOneHermitianProjector_vec_one [Nonempty n] :
    (rankOneHermitianProjector (1 : Matrix n n ℂ).vec).rank = 1 :=
  rank_rankOneHermitianProjector <| by
    rw [star_vec_one_dotProduct_vec_one]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-! ### The completely depolarising map -/

variable (n) in
/-- The Kraus operators `E_ij / √n` of the completely depolarising map. -/
def depolarizingKraus (p : n × n) : Matrix n n ℂ :=
  single p.1 p.2 (((√(Fintype.card n : ℝ))⁻¹ : ℝ) : ℂ)

theorem depolarizingKraus_apply (p : n × n) :
    depolarizingKraus n p = single p.1 p.2 (((√(Fintype.card n : ℝ))⁻¹ : ℝ) : ℂ) :=
  (rfl)

variable (n) in
/-- The completely depolarising map `a ↦ (tr a / n) • 1` of `M_n(ℂ)`: the normalised trace,
followed by `ℂ → M_n(ℂ)`. -/
def depolarizing : CStarMatrix n n ℂ →CP CStarMatrix n n ℂ :=
  normalizedTrace.toPositiveLinearMap.toCompletelyPositiveMapOfId (CStarMatrix n n ℂ)

theorem depolarizing_def :
    depolarizing n =
      normalizedTrace.toPositiveLinearMap.toCompletelyPositiveMapOfId (CStarMatrix n n ℂ) :=
  (rfl)

/-- The completely depolarising map sends `a` to `(tr a / n) • 1`. -/
theorem depolarizing_apply (a : CStarMatrix n n ℂ) :
    depolarizing n a = ((Fintype.card n : ℂ)⁻¹ * (ofMatrix.symm a).trace) • 1 := by
  rw [depolarizing_def, PositiveLinearMap.toCompletelyPositiveMapOfId_apply,
    PositiveContinuousLinearMap.coe_toPositiveLinearMap, normalizedTrace_apply]

/-- The completely depolarising map is the Kraus map of the `n²` operators `E_ij / √n`. -/
theorem krausMap_depolarizingKraus : krausMap (depolarizingKraus n) = depolarizing n := by
  have h : star (((√(Fintype.card n : ℝ))⁻¹ : ℝ) : ℂ) * (((√(Fintype.card n : ℝ))⁻¹ : ℝ) : ℂ) =
      (Fintype.card n : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
  have hV : depolarizingKraus n =
      fun p => single p.1 p.2 (((√(Fintype.card n : ℝ))⁻¹ : ℝ) : ℂ) :=
    funext depolarizingKraus_apply
  refine DFunLike.ext _ _ fun a => ?_
  rw [hV, krausMap_single_apply, h, depolarizing_apply]

/-- The completely depolarising map is unital. -/
@[simp]
theorem depolarizing_one : depolarizing n 1 = 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · ext i
    exact isEmptyElim i
  rw [depolarizing_def, PositiveLinearMap.toCompletelyPositiveMapOfId_apply,
    PositiveContinuousLinearMap.coe_toPositiveLinearMap, normalizedTrace_one, one_smul]

/-- The completely depolarising map preserves the trace. -/
@[simp]
theorem trace_depolarizing (a : CStarMatrix n n ℂ) :
    (ofMatrix.symm (depolarizing n a)).trace = (ofMatrix.symm a).trace := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [trace_eq_zero_of_isEmpty, trace_eq_zero_of_isEmpty]
  rw [depolarizing_apply, ofMatrix_symm_smul, ofMatrix_symm_one, trace_smul, trace_one,
    smul_eq_mul, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- The trace dual of the Kraus family `E_ij / √n` preserves the trace. -/
theorem trace_krausTraceDual_depolarizingKraus (ρ : Matrix n n ℂ) :
    (krausTraceDual (depolarizingKraus n) ρ).trace = ρ.trace :=
  (krausTraceDual_trace_preserving_iff_unital _).mpr
    (by rw [krausMap_depolarizingKraus, depolarizing_one]) ρ

/-- The completely depolarising map, read on ordinary matrices, is `X ↦ n⁻¹ • (tr X • 1)`. -/
private theorem ofMatrix_symm_comp_depolarizing_comp_ofMatrix :
    ofMatrix.symm ∘ depolarizing n ∘ ofMatrix =
      (Fintype.card n : ℂ)⁻¹ • fun X : Matrix n n ℂ => X.trace • (1 : Matrix n n ℂ) :=
  funext fun X => by simp [depolarizing_apply, ofMatrix_symm_smul, ofMatrix_symm_one, smul_smul]

/-- The Choi matrix of the completely depolarising map is `n⁻¹ • 1`. -/
theorem choiMatrix_depolarizing :
    choiMatrix (ofMatrix.symm ∘ depolarizing n ∘ ofMatrix) = (Fintype.card n : ℂ)⁻¹ • 1 := by
  rw [ofMatrix_symm_comp_depolarizing_comp_ofMatrix, choiMatrix_smul, choiMatrix_trace_smul,
    one_kronecker_one]

/-- The Choi matrix of the completely depolarising map has rank `n²`: its Kraus operators
`E_ij / √n` are linearly independent. -/
theorem rank_choiMatrix_depolarizing :
    (choiMatrix (ofMatrix.symm ∘ depolarizing n ∘ ofMatrix)).rank = Fintype.card n ^ 2 := by
  rw [← krausMap_depolarizingKraus, (rank_choiMatrix_krausMap_eq_card_iff _).mpr,
    Fintype.card_prod, sq]
  rcases isEmpty_or_nonempty n with hn | hn
  · exact linearIndependent_empty_type
  have hc : (((√(Fintype.card n : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos)))
  have h : depolarizingKraus n =
      fun p => (Units.mk0 _ hc : ℂˣ) • stdBasis ℂ n n p := funext fun ⟨i, j⟩ => by
    simp [depolarizingKraus_apply, stdBasis_eq_single, smul_single]
  rw [h]
  exact (stdBasis ℂ n n).linearIndependent.units_smul fun _ => Units.mk0 _ hc

/-- Every Kraus decomposition of the completely depolarising map has at least `n²` operators. -/
theorem sq_card_le_of_krausMap_eq_depolarizing {ι : Type*} [Fintype ι] (V : ι → Matrix n n ℂ)
    (hV : krausMap V = depolarizing n) : Fintype.card n ^ 2 ≤ Fintype.card ι := by
  have h := (exists_krausMap_eq_iff (φ := (depolarizing n).toLinearMap)).mp
    ⟨V, congrArg CompletelyPositiveMap.toLinearMap hV⟩
  rw [CompletelyPositiveMap.coe_toLinearMap, rank_choiMatrix_depolarizing] at h
  exact h.2

end TauCeti.Examples.ChoiChecks
