/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.IsogenyQExpansion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Distinct conjugates of the modular invariant

The pole order of the transform indexed by the upper triangular matrix
`!![a, b; 0, d]` determines `a`. Its leading coefficient then determines `b / d` modulo one.

## Provenance

The Laurent-series argument adapts Xiangmiao Yin's
[`Cox.transformedJSeries_injective`](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/CoxMatrices/LaurentExpansion.lean#L224-L245)
to all upper triangular determinant-`n` representatives.
-/

public noncomputable section

open UpperHalfPlane FixedDetMatrices Function

namespace TauCeti.ModularForm

/-- The transforms of `j` indexed by distinct upper triangular representatives are distinct
as functions on the upper half-plane. -/
theorem injOn_j_toGLReal_smul_reps (n : ℕ) [NeZero n] :
    Set.InjOn (fun A : FixedDetMatrix (Fin 2) ℤ n ↦ fun τ : ℍ ↦
      j (toGLReal (NeZero.ne (n : ℤ)) A • τ)) (reps (n : ℤ)) := by
  intro A hA B hB heq
  have H := congrArg (UpperHalfPlane.laurentQExpansion n) heq
  rw [laurentQExpansion_j_toGLReal_smul hA, laurentQExpansion_j_toGLReal_smul hB] at H
  have ho := congrArg HahnSeries.order H
  have hapos := Int.natAbs_pos.mpr hA.2.1.ne'
  have hbpos := Int.natAbs_pos.mpr hB.2.1.ne'
  have hs : A.val 0 0 ^ 2 = B.val 0 0 ^ 2 := by
    simpa [LaurentSeries.order_expand, LaurentSeries.order_rescale, order_laurentQExpansion_j,
      PNat.toPNat'_coe (pow_pos hapos 2), PNat.toPNat'_coe (pow_pos hbpos 2)] using ho
  have haa : A.val 0 0 = B.val 0 0 := by
    exact (sq_eq_sq₀ hA.2.1.le hB.2.1.le).mp hs
  have hdd : A.val 1 1 = B.val 1 1 := by
    apply mul_left_cancel₀ hA.2.1.ne'
    simpa only [← haa] using
      (apply_zero_zero_mul_apply_one_one hA.1).trans (apply_zero_zero_mul_apply_one_one hB.1).symm
  have Hc := congrArg HahnSeries.leadingCoeff H
  have hN := Int.natCast_pos.2 (NeZero.pos n)
  have step {M : FixedDetMatrix (Fin 2) ℤ n} (hM : M ∈ reps (n : ℤ)) :
      (M.val 0 1 / M.val 1 1 : ℝ) ∈ Set.Ico 0 1 := by
    have hd := pos_val_one_one_of_mem_reps hN hM
    exact ⟨div_nonneg (by exact_mod_cast hM.2.2.1) (by exact_mod_cast hd.le),
      (div_lt_one (by exact_mod_cast hd)).2 (by
        have hbnd : M.val 0 1 < M.val 1 1 := by
          simpa only [abs_of_nonneg hM.2.2.1, abs_of_pos hd] using hM.2.2.2
        exact_mod_cast hbnd)⟩
  have hf : (A.val 0 1 / A.val 1 1 : ℝ) = B.val 0 1 / B.val 1 1 := by
    apply AddCircle.injOn_coe_Ico 1 0 (by simpa using step hA) (by simpa using step hB)
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    simpa [LaurentSeries.leadingCoeff_expand, LaurentSeries.leadingCoeff_rescale,
      order_laurentQExpansion_j, leadingCoeff_laurentQExpansion_j, AddCircle.toCircle_apply_mk,
      Circle.coe_exp, Periodic.qParam, mul_comm, mul_left_comm, mul_assoc] using Hc
  rw [hdd] at hf
  have hb : A.val 0 1 = B.val 0 1 := by
    exact_mod_cast (div_left_inj₀ (by exact_mod_cast (apply_one_one_ne_zero_of_mem_reps hB))).mp hf
  apply Subtype.ext
  ext i k
  fin_cases i <;> fin_cases k <;>
    first | exact haa | exact hb | exact hdd | exact hA.1.trans hB.1.symm

end TauCeti.ModularForm
