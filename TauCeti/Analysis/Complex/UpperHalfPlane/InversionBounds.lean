/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Inversion bounds on the upper half-plane

On the strip `|Re τ| ≤ 1/2`, inversion `τ ↦ -τ⁻¹` has an explicit lower bound on its height.
On the upper half-plane, the norm of the inverse-power scalar action is bounded in terms of
`Im τ` alone.
-/

public section

open Complex

namespace TauCeti

/-- If `|Re τ| ≤ 1/2` and `Im τ ≥ 0`, the height of
`-τ⁻¹` is at least `Im τ / (1/4 + (Im τ)²)`. -/
theorem im_div_quarter_add_sq_le_im_neg_inv {τ : ℂ} (hre : |τ.re| ≤ 1 / 2) (him : 0 ≤ τ.im) :
    τ.im / (1 / 4 + τ.im ^ 2) ≤ (-τ⁻¹).im := by
  simpa only [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] using
    div_sq_add_sq_le_im_neg_inv hre him

/-- At positive height, the inverted weight factor `(τ ^ k)⁻¹` multiplies an upper bound on
the norm of a vector by at most `(Im τ ^ k)⁻¹`. -/
theorem norm_inv_pow_smul_le_of_norm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {τ : ℂ} {k : ℕ} {v : E} {B : ℝ} (him : 0 < τ.im) (hB : ‖v‖ ≤ B) :
    ‖(τ ^ k)⁻¹ • v‖ ≤ (τ.im ^ k)⁻¹ * B := by
  have hpow : τ.im ^ k ≤ ‖τ‖ ^ k := pow_le_pow_left₀ him.le (im_le_norm τ) k
  refine (norm_smul_le _ _).trans ?_
  rw [norm_inv, norm_pow]
  exact mul_le_mul (inv_anti₀ (pow_pos him _) hpow) hB (norm_nonneg _) (by positivity)

end TauCeti
