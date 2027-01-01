/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# The derivative of a function that is monotone in the norm

On a real normed space, the operator norm of the derivative of a real function that is monotone in
the norm is, up to sign, its outward radial derivative: moving outwards along a ray increases the
norm at least as fast as any other motion. Monotonicity is only needed away from the origin, so the
results apply to functions with a singularity there, such as `exp (-‖x‖) / ‖x‖`.

## Main results

* `TauCeti.norm_fderiv_eq_neg_fderiv_of_antitone_norm`: for functions nonincreasing in the norm.
* `TauCeti.norm_fderiv_eq_fderiv_of_monotone_norm`: for functions nondecreasing in the norm.
-/

public section

open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function that is nonincreasing in the norm away from the origin has its steepest descent along
the outward radial direction: the operator norm of its derivative is minus its outward radial
derivative. At the origin and at points of nondifferentiability both sides vanish. -/
theorem norm_fderiv_eq_neg_fderiv_of_antitone_norm {v : E → ℝ}
    (hv : ∀ x y, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → v y ≤ v x) (x : E) :
    ‖fderiv ℝ v x‖ = -fderiv ℝ v x (NormedSpace.normalize x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · -- `v` is even, so its derivative at the origin vanishes.
    have heven : Function.Even v := fun y ↦ by
      rcases eq_or_ne y 0 with rfl | hy
      · rw [neg_zero]
      have hy' := norm_pos_iff.2 hy
      exact (hv _ _ hy' (norm_neg y).ge).antisymm (hv _ _ (by rwa [norm_neg]) (norm_neg y).le)
    simp [heven.fderiv_zero]
  by_cases hd : DifferentiableAt ℝ v x
  swap
  · simp [fderiv_zero_of_not_differentiableAt hd]
  set ω : E := NormedSpace.normalize x with hωx
  have hω : ‖ω‖ = 1 := NormedSpace.norm_normalize hx
  -- Moving outwards along the ray increases the norm at least as fast as any other motion.
  have key (w : E) : ‖w‖ * fderiv ℝ v x ω ≤ fderiv ℝ v x w := by
    have hline (z : E) : HasDerivAt (fun t : ℝ ↦ v (x + t • z)) (fderiv ℝ v x z) 0 :=
      hd.hasFDerivAt.hasDerivAt_add_smul_zero z
    have hnorm {t : ℝ} (ht : 0 ≤ t) : ‖x + t • w‖ ≤ ‖x + t • (‖w‖ • ω)‖ := by
      have hray : x + t • (‖w‖ • ω) = (‖x‖ + t * ‖w‖) • ω := by
        rw [add_smul, mul_smul, hωx, NormedSpace.norm_smul_normalize]
      rw [hray, norm_smul, hω, mul_one, Real.norm_of_nonneg (by positivity)]
      simpa [norm_smul, abs_of_nonneg ht] using norm_add_le x (t • w)
    -- For small `t` the point `x + t • w` is not the origin, so the monotonicity applies.
    have hne : ∀ᶠ t : ℝ in 𝓝 0, x + t • w ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by simpa using hx)
    have hmin : IsLocalMinOn (fun t : ℝ ↦ v (x + t • w) - v (x + t • (‖w‖ • ω))) (Set.Ici 0) 0 := by
      filter_upwards [nhdsWithin_le_nhds hne, self_mem_nhdsWithin] with t htw ht
      simpa using hv _ _ (norm_pos_iff.2 htw) (hnorm ht)
    simpa using hmin.hasDerivWithinAt_Ici_nonneg
      ((hline w).sub (hline (‖w‖ • ω))).hasDerivWithinAt
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ ?_ fun w ↦ ?_) ?_
  · simpa [hω] using key (-ω)
  · have h1 := key w
    have h2 := key (-w)
    rw [norm_neg, map_neg] at h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · simpa [hω] using (neg_le_abs _).trans ((fderiv ℝ v x).le_opNorm ω)

/-- A function that is nondecreasing in the norm away from the origin has its steepest ascent along
the outward radial direction: the operator norm of its derivative is its outward radial derivative.
At the origin and at points of nondifferentiability both sides vanish. -/
theorem norm_fderiv_eq_fderiv_of_monotone_norm {v : E → ℝ}
    (hv : ∀ x y, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → v x ≤ v y) (x : E) :
    ‖fderiv ℝ v x‖ = fderiv ℝ v x (NormedSpace.normalize x) := by
  simpa [fderiv_fun_neg] using
    norm_fderiv_eq_neg_fderiv_of_antitone_norm (v := fun y ↦ -v y)
      (fun x y hx h ↦ neg_le_neg (hv x y hx h)) x

end TauCeti
