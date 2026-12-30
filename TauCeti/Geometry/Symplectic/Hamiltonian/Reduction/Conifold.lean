/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Normed.Group.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Circle orbits over the conifold

Split the coordinates into two pairs of opposite weights. The matrix of mixed products
has rows `(x,w)` and `(z,y)`. Off the vertex it determines a complex scaling orbit.
Equality of moment levels then forces the scaling to have modulus one.
-/

public noncomputable section

namespace Matrix

/-- Equal nonzero outer products determine both factors up to reciprocal scaling. -/
theorem exists_smul_of_vecMulVec_eq {K m n : Type*} [Semifield K]
    {u u' : m → K} {v v' : n → K} (hne : vecMulVec u v ≠ 0)
    (e : vecMulVec u v = vecMulVec u' v') :
    ∃ c : K, c ≠ 0 ∧ u' = c • u ∧ v = c • v' := by
  obtain ⟨hu₀, hv₀⟩ := not_or.mp (mt vecMulVec_eq_zero.mpr hne)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv₀
  simp only [Pi.zero_apply] at hj
  have col := congrArg (fun M => Matrix.col M j) e
  simp only [col_vecMulVec, op_smul_eq_smul] at col
  have hj' : v' j ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at col
    exact smul_ne_zero hj hu₀ col
  let c := v j / v' j
  have hc : c ≠ 0 := div_ne_zero hj hj'
  have hu : u' = c • u := by
    apply (smul_right_inj hj').mp
    rw [smul_smul, show v' j * c = v j from mul_div_cancel₀ _ hj', col]
  have hv : v = c • v' := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu₀
    simp only [Pi.zero_apply] at hi
    have row := congrArg (fun M => Matrix.row M i) e
    simp only [row_vecMulVec, hu, Pi.smul_apply] at row
    rw [smul_assoc, smul_comm c] at row
    exact smul_right_injective _ hi row
  exact ⟨c, hc, hu, hv⟩

end Matrix

namespace TauCeti.Conifold

open Matrix

/-- The moment map in the normalization given by the difference of squared lengths. -/
def moment (u v : Fin 2 → ℂ) : ℝ :=
  (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) - (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)

/-- The moment is the difference of the squared lengths of the two pairs. -/
theorem moment_def (u v : Fin 2 → ℂ) :
    moment u v = (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) - (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
  rw [moment]

/-- The opposite-weight circle action preserves every moment level. -/
@[simp] theorem moment_circle_smul (c : Circle) (u v : Fin 2 → ℂ) :
    moment ((c : ℂ) • u) ((c : ℂ)⁻¹ • v) = moment u v := by
  simp [moment_def]

variable {u v u' v' : Fin 2 → ℂ}

/-- A positive moment level has nonzero positive-weight component. -/
theorem ne_zero_of_moment_pos (h : 0 < moment u v) : u ≠ 0 := by
  rintro rfl
  simp [moment_def] at h
  nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]

private theorem unit_scale {c : ℂ} (hu : u ≠ 0)
    (h : moment u (c • v) = moment (c • u) v) : ‖c‖ = 1 := by
  have hp : 0 < ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
    simpa only [Fin.sum_univ_two] using TauCeti.sum_norm_sq_pos hu
  simp only [moment_def, Pi.smul_apply, smul_eq_mul, norm_mul] at h
  have e : (‖c‖ ^ 2 - 1) * ((‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) + (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) = 0 := by
    linear_combination -h
  have hs := (mul_eq_zero.mp e).resolve_right (by positivity)
  nlinarith [norm_nonneg c]

/-- Away from the vertex, two lifts on the same level have identical mixed products
exactly when a unique circle element relates them with opposite weights. -/
theorem vecMulVec_eq_iff (hne : vecMulVec u v ≠ 0) (h : moment u v = moment u' v') :
    vecMulVec u v = vecMulVec u' v' ↔
      ∃! c : Circle, u' = (c : ℂ) • u ∧ v' = (c : ℂ)⁻¹ • v := by
  constructor
  · intro e
    obtain ⟨c, hc, hu, hv⟩ := exists_smul_of_vecMulVec_eq hne e
    have hu₀ := (not_or.mp (mt vecMulVec_eq_zero.mpr hne)).1
    have hn := unit_scale (u := u) (v := v') (c := c) hu₀ (by rw [← hu, ← hv]; exact h)
    refine ⟨⟨c, mem_sphere_zero_iff_norm.mpr hn⟩, ⟨hu, ?_⟩, ?_⟩
    · exact (eq_inv_smul_iff₀ hc).mpr hv.symm
    · intro d hd
      exact Subtype.ext (smul_left_injective ℂ hu₀ (hd.1.symm.trans hu))
  · rintro ⟨c, ⟨rfl, rfl⟩, -⟩
    rw [smul_vecMulVec, vecMulVec_smul, smul_inv_smul₀ c.coe_ne_zero]

end TauCeti.Conifold
