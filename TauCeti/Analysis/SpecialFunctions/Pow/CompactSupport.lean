/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Polynomial decay of compactly supported functions

Every positive power of the norm of a continuous compactly supported function is bounded
by a constant times any real power of `1 + ‖x‖`. This supplies polynomial decay hypotheses
for integral estimates and periodic averaging with compactly supported windows.
-/

public section

open scoped NNReal

/-- Every positive norm power of a continuous compactly supported function satisfies a
polynomial decay bound of arbitrary order. In particular, with `q = p.toReal` this supplies
the window hypothesis for periodic `Lᵖ` averaging whenever `0 < p < ∞`. -/
theorem HasCompactSupport.exists_norm_rpow_le_mul_one_add_norm_rpow
    {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {f : E → F}
    (hf : HasCompactSupport f) (hcont : Continuous f) {q : ℝ} (hq : 0 < q) (s : ℝ) :
    ∃ C : ℝ≥0, ∀ x, ‖f x‖ ^ q ≤ C * (1 + ‖x‖) ^ (-s) := by
  let g : E → ℝ := fun x ↦ ‖f x‖ ^ q * (1 + ‖x‖) ^ s
  have hpow : HasCompactSupport (fun x ↦ ‖f x‖ ^ q) :=
    hf.comp_left (g := fun y : F ↦ ‖y‖ ^ q) (by simp [Real.zero_rpow hq.ne'])
  have hg : HasCompactSupport g :=
    hpow.mul_right (f' := fun x ↦ (1 + ‖x‖) ^ s)
  have hc : Continuous g :=
    (hcont.norm.rpow_const (fun _ ↦ Or.inr hq.le)).mul
      ((continuous_const.add continuous_norm).rpow_const
        (fun x ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖x‖))))
  obtain ⟨B, hB⟩ := hg.exists_bound_of_continuous hc
  refine ⟨Real.toNNReal B, fun x ↦ ?_⟩
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hb : ‖f x‖ ^ q * (1 + ‖x‖) ^ s ≤ (Real.toNNReal B : ℝ) :=
    (le_abs_self (g x)).trans ((hB x).trans (Real.le_coe_toNNReal B))
  calc
    _ = (‖f x‖ ^ q * (1 + ‖x‖) ^ s) * (1 + ‖x‖) ^ (-s) := by
      rw [mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hx.le _)
