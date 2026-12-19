/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Basis

import Mathlib.Tactic

/-!
# Highest-weight-two action-table centralizers

This module defines the E, F and K coefficient tables for L₂⁺ over an arbitrary
field using quantumInteger. The common centralizer consists of unique scalar
matrices exactly when q² ≠ 1, even at q² = -1 where the second quantum integer
vanishes. At q = ±1 the totalized quantum integer gives a nonscalar witness.

highestWeightTwoField_linearMap_eq_scalar transports this classification to an
arbitrary linear endomorphism in any three-dimensional basis. These field-valued
matrix statements support highest-weight-two representation theory; the native
UqSl2 and LadderModule APIs currently use complex scalars.
-/

public noncomputable section

namespace TauCeti

open Module

variable {K : Type*} [Field K]

/-- The E table, using the existing field-valued quantum integer. -/
@[expose] def highestWeightTwoFieldE (q : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, quantumInteger q 2, 0; 0, 0, quantumInteger q 1; 0, 0, 0]

/-- The F table, in the same ordered basis. -/
@[expose] def highestWeightTwoFieldF (q : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, 0, 0; quantumInteger q 1, 0, 0; 0, quantumInteger q 2, 0]

/-- The K table; the last diagonal entry retains the inverse square. -/
@[expose] def highestWeightTwoFieldK {R : Type*} [Semiring R] [Inv R]
    (q : R) : Matrix (Fin 3) (Fin 3) R :=
  !![q ^ 2, 0, 0; 0, 1, 0; 0, 0, q⁻¹ ^ 2]

/-- The E and F tables force four zero entries and equal diagonal entries. -/
private theorem highestWeightTwoField_EF_entries {q : K}
    (h1 : quantumInteger q 1 = 1) (A : Matrix (Fin 3) (Fin 3) K)
    (hE : A * highestWeightTwoFieldE q = highestWeightTwoFieldE q * A)
    (hF : A * highestWeightTwoFieldF q = highestWeightTwoFieldF q * A) :
    A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 ∧
      A 1 1 = A 0 0 ∧ A 2 2 = A 0 0 := by
  have he (i j : Fin 3) :=
    congrArg (fun B : Matrix (Fin 3) (Fin 3) K => B i j) hE
  have hf (i j : Fin 3) :=
    congrArg (fun B : Matrix (Fin 3) (Fin 3) K => B i j) hF
  have h01 : A 0 1 = 0 := by
    simpa [highestWeightTwoFieldE, highestWeightTwoFieldF, h1,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_two] using hf 0 0
  have h02 : A 0 2 = 0 := by
    simpa [highestWeightTwoFieldE, highestWeightTwoFieldF, h1,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_two] using (hf 1 2).symm
  have h20 : A 2 0 = 0 := by
    simpa [highestWeightTwoFieldE, highestWeightTwoFieldF, h1,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_two] using (he 1 0).symm
  have h21 : A 2 1 = 0 := by
    simpa [highestWeightTwoFieldE, highestWeightTwoFieldF, h1,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_two] using he 2 2
  have h11 : A 1 1 = A 0 0 := by
    simpa [highestWeightTwoFieldE, highestWeightTwoFieldF, h1,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_two] using hf 1 0
  have h22a : A 1 1 = A 2 2 := by
    simpa [highestWeightTwoFieldE, highestWeightTwoFieldF, h1,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_two] using he 1 2
  exact ⟨h01, h02, h20, h21, h11, h22a.symm.trans h11⟩

/-- The K table forces the remaining off-diagonal entries away from q²=1. -/
private theorem highestWeightTwoField_K_entries {q : K} (hq : q ^ 2 ≠ 1)
    (A : Matrix (Fin 3) (Fin 3) K)
    (hK : A * highestWeightTwoFieldK q = highestWeightTwoFieldK q * A) :
    A 1 0 = 0 ∧ A 1 2 = 0 := by
  have hqi : q⁻¹ ^ 2 ≠ 1 := by
    intro h
    apply hq
    have hi := congrArg (fun z : K => z⁻¹) h
    simpa only [inv_pow, inv_inv, inv_one] using hi
  have hk (i j : Fin 3) :=
    congrArg (fun B : Matrix (Fin 3) (Fin 3) K => B i j) hK
  have hK10 : A 1 0 * q ^ 2 = A 1 0 := by
    simpa [highestWeightTwoFieldK, Matrix.mul_apply,
      Fin.sum_univ_succ, Fin.sum_univ_two] using hk 1 0
  have hK12 : A 1 2 * q⁻¹ ^ 2 = A 1 2 := by
    simpa [highestWeightTwoFieldK, Matrix.mul_apply,
      Fin.sum_univ_succ, Fin.sum_univ_two] using hk 1 2
  have h10 : A 1 0 = 0 := by
    have hz : A 1 0 * (q ^ 2 - 1) = 0 := by
      rw [mul_sub, mul_one, hK10, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hq)
  have h12 : A 1 2 = 0 := by
    have hz : A 1 2 * (q⁻¹ ^ 2 - 1) = 0 := by
      rw [mul_sub, mul_one, hK12, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hqi)
  exact ⟨h10, h12⟩

/-- The complete L₂⁺ action-table centralizer is scalar away from q²=1.
This holds even when the second quantum integer vanishes. -/
theorem highestWeightTwoField_matrix_scalar {q : K} (hq0 : q ≠ 0)
    (hq : q ^ 2 ≠ 1) (A : Matrix (Fin 3) (Fin 3) K)
    (hE : A * highestWeightTwoFieldE q = highestWeightTwoFieldE q * A)
    (hF : A * highestWeightTwoFieldF q = highestWeightTwoFieldF q * A)
    (hK : A * highestWeightTwoFieldK q = highestWeightTwoFieldK q * A) :
    A = A 0 0 • 1 := by
  have hd : q - q⁻¹ ≠ 0 := by
    intro h
    have hm := congrArg (fun z : K => z * q) (sub_eq_zero.mp h)
    rw [inv_mul_cancel₀ hq0] at hm
    exact hq (by simpa only [pow_two] using hm)
  have h1 : quantumInteger q 1 = 1 := quantumInteger_one hd
  obtain ⟨h01, h02, h20, h21, h11, h22⟩ :=
    highestWeightTwoField_EF_entries h1 A hE hF
  obtain ⟨h10, h12⟩ := highestWeightTwoField_K_entries hq A hK
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, h01, h02, h10, h11, h12, h20, h21, h22]

/-- At either totalized endpoint, the middle matrix unit commutes with all
three action tables and is not scalar. This is an actual matrix witness. -/
theorem highestWeightTwoField_endpoint_witness {q : K} (hq : q ^ 2 = 1) :
    let A : Matrix (Fin 3) (Fin 3) K := Matrix.single 1 1 1
    A * highestWeightTwoFieldE q = highestWeightTwoFieldE q * A ∧
    A * highestWeightTwoFieldF q = highestWeightTwoFieldF q * A ∧
    A * highestWeightTwoFieldK q = highestWeightTwoFieldK q * A ∧
    ¬ ∃ c : K, A = c • 1 := by
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.single 1 1 1
  have hE : highestWeightTwoFieldE q = 0 := by
    rcases sq_eq_one_iff.mp hq with h | h
    all_goals
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [highestWeightTwoFieldE, quantumInteger_def, h]
  have hF : highestWeightTwoFieldF q = 0 := by
    rcases sq_eq_one_iff.mp hq with h | h
    all_goals
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [highestWeightTwoFieldF, quantumInteger_def, h]
  have hK : highestWeightTwoFieldK q = 1 := by
    rcases sq_eq_one_iff.mp hq with h | h
    all_goals
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [highestWeightTwoFieldK, h, Matrix.one_apply]
  refine ⟨by rw [hE]; simp, by rw [hF]; simp, by rw [hK]; simp, ?_⟩
  rintro ⟨c, hc⟩
  have h0 := congrArg (fun B : Matrix (Fin 3) (Fin 3) K => B 0 0) hc
  have h1 := congrArg (fun B : Matrix (Fin 3) (Fin 3) K => B 1 1) hc
  have hc0 : c = 0 := by simpa [A, Matrix.single_apply] using h0.symm
  have hc1 : c = 1 := by simpa [A, Matrix.single_apply] using h1.symm
  exact one_ne_zero (hc1.symm.trans hc0)

/-- Exact scalar centralizer criterion for the field-valued action tables.
It is independent of an algebraically closed scalar field or native Uq API. -/
theorem highestWeightTwoField_matrix_eq_scalar_iff {q : K} (hq0 : q ≠ 0) :
    (∀ A : Matrix (Fin 3) (Fin 3) K,
      A * highestWeightTwoFieldE q = highestWeightTwoFieldE q * A →
      A * highestWeightTwoFieldF q = highestWeightTwoFieldF q * A →
      A * highestWeightTwoFieldK q = highestWeightTwoFieldK q * A →
      ∃! c : K, A = c • 1) ↔ q ^ 2 ≠ 1 := by
  constructor
  · intro hs hq
    obtain ⟨hE, hF, hK, hn⟩ := highestWeightTwoField_endpoint_witness hq
    obtain ⟨c, hc, _⟩ := hs (Matrix.single 1 1 1) hE hF hK
    exact hn ⟨c, hc⟩
  · intro hq A hE hF hK
    have hA := highestWeightTwoField_matrix_scalar hq0 hq A hE hF hK
    refine ⟨A 0 0, hA, ?_⟩
    intro c hc
    have h := congrArg (fun B : Matrix (Fin 3) (Fin 3) K => B 0 0) hc
    simpa [Matrix.smul_apply, Matrix.one_apply] using h.symm

/-- An arbitrary linear endomorphism whose basis matrices commute with the three
action tables is a unique scalar, including the nonsimple fourth-root case. -/
theorem highestWeightTwoField_linearMap_eq_scalar {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    (b : Basis (Fin 3) K V) {q : K} (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1)
    (φ : Module.End K V)
    (hE : LinearMap.toMatrix b b φ * highestWeightTwoFieldE q =
      highestWeightTwoFieldE q * LinearMap.toMatrix b b φ)
    (hF : LinearMap.toMatrix b b φ * highestWeightTwoFieldF q =
      highestWeightTwoFieldF q * LinearMap.toMatrix b b φ)
    (hK : LinearMap.toMatrix b b φ * highestWeightTwoFieldK q =
      highestWeightTwoFieldK q * LinearMap.toMatrix b b φ) :
    ∃! c : K, φ = c • 1 := by
  let A := LinearMap.toMatrix b b φ
  have hA := highestWeightTwoField_matrix_scalar hq0 hq A hE hF hK
  have hφ : φ = A 0 0 • 1 := by
    apply (LinearMap.toMatrix b b).injective
    simpa only [map_smul, LinearMap.toMatrix_one] using hA
  refine ⟨A 0 0, hφ, ?_⟩
  intro c hc
  have h := congrArg (fun ψ : Module.End K V => b.repr (ψ (b 0)) 0) (hc.symm.trans hφ)
  simpa only [LinearMap.smul_apply, one_apply_eq_self, map_smul,
    _root_.smul_apply, smul_eq_mul, Basis.repr_self_apply, ite_true, mul_one] using h

end TauCeti
