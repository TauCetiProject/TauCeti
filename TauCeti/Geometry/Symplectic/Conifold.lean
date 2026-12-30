/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Circle orbits over the conifold

Split the coordinates into two pairs of opposite weights. The matrix of mixed products
has rows `(x,w)` and `(z,y)`. Off the vertex it determines a complex scaling orbit.
Equality of moment levels then forces the scaling to have modulus one.
-/

@[expose] public noncomputable section

namespace TauCeti.Conifold

/-- The four invariant coordinates for weights `(1,1,-1,-1)`. -/
def coordinates (u v : Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ := fun i j => u i * v j

/-- The moment map in the normalization given by the difference of squared lengths. -/
def moment (u v : Fin 2 → ℂ) : ℝ :=
  (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) - (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)

variable {u v u' v' : Fin 2 → ℂ}

/-- The image lies on the threefold node. -/
theorem coordinates_relation (u v : Fin 2 → ℂ) :
    coordinates u v 0 0 * coordinates u v 1 1 =
      coordinates u v 1 0 * coordinates u v 0 1 := by
  unfold coordinates
  ac_rfl

/-- A positive moment level has nonzero positive-weight component. -/
theorem ne_zero_of_moment_pos (h : 0 < moment u v) : u ≠ 0 := by
  rintro rfl
  simp [moment] at h
  nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]

/-- Where the first pair is nonzero, the vertex fibre is cut out by the second pair. -/
theorem coordinates_eq_zero_iff (hu : u ≠ 0) :
    coordinates u v = 0 ↔ v = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  constructor
  · intro e
    funext j
    exact (mul_eq_zero.mp (congrFun (congrFun e i) j)).resolve_left hi
  · rintro rfl
    exact funext fun i => funext fun _ => mul_zero (u i)

private theorem unit_scale {c : ℂ} (hu : u ≠ 0)
    (h : moment u (c • v) = moment (c • u) v) : ‖c‖ = 1 := by
  have hp : 0 < ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    change u i ≠ 0 at hi
    fin_cases i <;> simp at hi <;> positivity
  simp only [moment, Pi.smul_apply, smul_eq_mul, norm_mul] at h
  have e : (‖c‖ ^ 2 - 1) * ((‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) + (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) = 0 := by
    linear_combination -h
  have hs := (mul_eq_zero.mp e).resolve_right (by positivity)
  nlinarith [norm_nonneg c]

/-- Away from the vertex, two lifts on the same level have identical coordinates
exactly when a unique circle element relates them with opposite weights. -/
theorem coordinates_eq_iff (hne : coordinates u v ≠ 0) (h : moment u v = moment u' v') :
    coordinates u v = coordinates u' v' ↔
      ∃! c : Circle, u' = (c : ℂ) • u ∧ v' = (c : ℂ)⁻¹ • v := by
  constructor
  · intro e
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    change u i * v j ≠ 0 at hj
    have he (k l) : u k * v l = u' k * v' l := congrFun (congrFun e k) l
    have hui := left_ne_zero_of_mul hj
    have hvj := right_ne_zero_of_mul hj
    rw [he] at hj
    have hvj' := right_ne_zero_of_mul hj
    let c := v j / v' j
    have hc : c ≠ 0 := div_ne_zero hvj hvj'
    have hu : u' = c • u := by
      funext k
      apply mul_right_cancel₀ hvj'
      rw [← he, Pi.smul_apply, smul_eq_mul, mul_comm c, mul_assoc, div_mul_cancel₀ _ hvj']
    have hv : v = c • v' := by
      funext l
      apply mul_left_cancel₀ hui
      rw [he, hu, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ac_rfl
    have hu₀ : u ≠ 0 := fun hz => hui (congrFun hz i)
    have hn := unit_scale (u := u) (v := v') (c := c) hu₀ (by rw [← hu, ← hv]; exact h)
    refine ⟨⟨c, mem_sphere_zero_iff_norm.mpr hn⟩, ⟨hu, ?_⟩, ?_⟩
    · change v' = c⁻¹ • v
      rw [hv, inv_smul_smul₀ hc]
    · intro d hd
      exact Subtype.ext (smul_left_injective ℂ hu₀ (hd.1.symm.trans hu))
  · rintro ⟨c, ⟨rfl, rfl⟩, -⟩
    funext i j
    simp only [coordinates, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (c : ℂ) (u i),
      mul_inv_cancel₀ c.coe_ne_zero, one_mul]

end TauCeti.Conifold
