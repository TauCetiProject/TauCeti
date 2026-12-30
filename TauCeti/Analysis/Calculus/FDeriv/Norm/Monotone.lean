/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The derivative of a function that is monotone in the norm

On a real normed space, the operator norm of the derivative of a real function that is monotone in
the norm is, up to sign, its outward radial derivative: moving outwards along a ray increases the
norm at least as fast as any other motion.

## Main results

* `TauCeti.norm_fderiv_eq_neg_fderiv_of_antitone_norm`: for functions nonincreasing in the norm.
* `TauCeti.norm_fderiv_eq_fderiv_of_monotone_norm`: for functions nondecreasing in the norm.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function that is nonincreasing in the norm has its steepest descent along the outward radial
direction: the operator norm of its derivative is minus its outward radial derivative. At the
origin and at points of nondifferentiability both sides vanish. -/
theorem norm_fderiv_eq_neg_fderiv_of_antitone_norm {v : E → ℝ}
    (hv : ∀ x y, ‖x‖ ≤ ‖y‖ → v y ≤ v x) (x : E) :
    ‖fderiv ℝ v x‖ = -fderiv ℝ v x (NormedSpace.normalize x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : IsLocalMax v 0 := .of_forall fun y ↦ hv 0 y (by simp)
    simp [h0.fderiv_eq_zero]
  by_cases hd : DifferentiableAt ℝ v x
  swap
  · simp [fderiv_zero_of_not_differentiableAt hd]
  set ω : E := NormedSpace.normalize x with hωx
  have hω : ‖ω‖ = 1 := NormedSpace.norm_normalize hx
  -- Moving outwards along the ray increases the norm at least as fast as any other motion.
  have key (w : E) : ‖w‖ * fderiv ℝ v x ω ≤ fderiv ℝ v x w := by
    have hline (z : E) : HasDerivAt (fun t : ℝ ↦ v (x + t • z)) (fderiv ℝ v x z) 0 :=
      hd.hasFDerivAt.hasLineDerivAt z
    have hnorm {t : ℝ} (ht : 0 ≤ t) : ‖x + t • w‖ ≤ ‖x + t • (‖w‖ • ω)‖ := by
      have hray : x + t • (‖w‖ • ω) = (‖x‖ + t * ‖w‖) • ω := by
        rw [add_smul, mul_smul, hωx, NormedSpace.norm_smul_normalize]
      rw [hray, norm_smul, hω, mul_one, Real.norm_of_nonneg (by positivity)]
      simpa [norm_smul, abs_of_nonneg ht] using norm_add_le x (t • w)
    have hmin : IsMinOn (fun t : ℝ ↦ v (x + t • w) - v (x + t • (‖w‖ • ω))) (Set.Ici 0) 0 :=
      fun t ht ↦ by simpa using hv _ _ (hnorm ht)
    have := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
      ((hline w).sub (hline (‖w‖ • ω))).hasFDerivAt.hasFDerivWithinAt
      (y := 1) (mem_posTangentConeAt_of_segment_subset
        ((convex_Ici (0 : ℝ)).segment_subset (by simp) (by simp)))
    simpa using this
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ ?_ fun w ↦ ?_) ?_
  · simpa [hω] using key (-ω)
  · have h1 := key w
    have h2 := key (-w)
    rw [norm_neg, map_neg] at h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · simpa [hω] using (neg_le_abs _).trans ((fderiv ℝ v x).le_opNorm ω)

/-- A function that is nondecreasing in the norm has its steepest ascent along the outward radial
direction: the operator norm of its derivative is its outward radial derivative. At the
origin and at points of nondifferentiability both sides vanish. -/
theorem norm_fderiv_eq_fderiv_of_monotone_norm {v : E → ℝ}
    (hv : ∀ x y, ‖x‖ ≤ ‖y‖ → v x ≤ v y) (x : E) :
    ‖fderiv ℝ v x‖ = fderiv ℝ v x (NormedSpace.normalize x) := by
  simpa [fderiv_fun_neg] using
    norm_fderiv_eq_neg_fderiv_of_antitone_norm (v := fun y ↦ -v y)
      (fun x y h ↦ neg_le_neg (hv x y h)) x

end TauCeti
