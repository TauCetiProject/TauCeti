/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# The triangle inequality for square roots and Young's inequality

An inequality `√a ≤ √b + √c` between square roots is equivalent to the family of inequalities
`a ≤ (1 + δ) b + (1 + δ⁻¹) c`, `δ > 0`, without square roots. The second form can be added up over a
finite family, and the coefficient of `b` can be taken close to `1`.

## Main results

* `TauCeti.sqrt_le_sqrt_add_sqrt_iff`: the equivalence.
-/

public section

namespace TauCeti

/-- For `b, c ≥ 0`, `√a ≤ √b + √c` if and only if `a ≤ (1 + δ) b + (1 + δ⁻¹) c` for every
`δ > 0`. -/
theorem sqrt_le_sqrt_add_sqrt_iff {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    √a ≤ √b + √c ↔ ∀ δ : ℝ, 0 < δ → a ≤ (1 + δ) * b + (1 + δ⁻¹) * c := by
  refine ⟨fun h δ hδ ↦ ?_, fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · -- Young's inequality for the product `2 √b √c`.
    have hy := two_mul_le_add_mul_sq (a := √b) (b := √c) hδ
    have ha := (Real.sqrt_le_iff.1 h).2
    rw [add_sq, Real.sq_sqrt hb, Real.sq_sqrt hc] at ha
    rw [Real.sq_sqrt hb, Real.sq_sqrt hc] at hy
    linarith
  · -- The best parameter is `√c / √b`; both roots are increased, so that they are positive.
    have hs : 0 < √b + ε / 2 := by positivity
    have ht : 0 < √c + ε / 2 := by positivity
    refine Real.sqrt_le_iff.2 ⟨by positivity, (h _ (div_pos ht hs)).trans ?_⟩
    have h1 : b ≤ (√b + ε / 2) ^ 2 := (Real.sqrt_le_left hs.le).1 (by linarith)
    have h2 : c ≤ (√c + ε / 2) ^ 2 := (Real.sqrt_le_left ht.le).1 (by linarith)
    calc _ ≤ (1 + (√c + ε / 2) / (√b + ε / 2)) * (√b + ε / 2) ^ 2 +
          (1 + ((√c + ε / 2) / (√b + ε / 2))⁻¹) * (√c + ε / 2) ^ 2 := by gcongr
      _ = (√b + √c + ε) ^ 2 := by
          field_simp
          ring

end TauCeti
