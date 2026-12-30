/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Data.Matrix.Mul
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

/-- A negative moment level has nonzero negative-weight component. -/
theorem ne_zero_of_moment_neg (h : moment u v < 0) : v ≠ 0 := by
  apply ne_zero_of_moment_pos (v := u)
  simpa only [moment_def, neg_sub] using neg_pos.mpr h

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
