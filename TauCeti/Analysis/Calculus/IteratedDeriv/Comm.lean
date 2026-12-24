/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Iterated partial derivatives commute

For a smooth function `f` of two real or complex variables, the derivatives of any orders `l` in the
first variable and `m` in the second can be taken in either order
(`TauCeti.iteratedDeriv_iteratedDeriv_comm`). The case `l = m = 1` is `deriv_deriv_comm`.
-/

public section

open scoped ContDiff

namespace TauCeti

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 × 𝕜 → F}

/-- The case of a first derivative in the second variable. -/
private theorem iteratedDeriv_deriv_comm (hf : ContDiff 𝕜 ∞ f) (l : ℕ) (s t : 𝕜) :
    iteratedDeriv l (fun x ↦ deriv (fun y ↦ f (x, y)) t) s =
      deriv (fun y ↦ iteratedDeriv l (fun x ↦ f (x, y)) s) t := by
  induction l generalizing s with
  | zero => simp
  | succ l ih =>
    have h : ContDiffAt 𝕜 (minSmoothness 𝕜 2)
        (fun z : 𝕜 × 𝕜 ↦ iteratedDeriv l (fun x ↦ f (x, z.2)) z.1) (s, t) := by
      simp only [iteratedDeriv_eq_iterate]
      refine hf.contDiffAt.contDiffAt_iterate_deriv_fst ?_
      rw [minSmoothness_of_isRCLikeNormedField]
      have h : ((2 + l : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
      exact_mod_cast h
    simp only [iteratedDeriv_succ]
    rw [funext ih]
    exact deriv_deriv_comm h

/-- **Iterated partial derivatives commute.** For a smooth function of two scalar variables, the
derivatives of order `l` in the first variable and of order `m` in the second can be taken in either
order. -/
theorem iteratedDeriv_iteratedDeriv_comm (hf : ContDiff 𝕜 ∞ f) (l m : ℕ) (s t : 𝕜) :
    iteratedDeriv l (fun x ↦ iteratedDeriv m (fun y ↦ f (x, y)) t) s =
      iteratedDeriv m (fun y ↦ iteratedDeriv l (fun x ↦ f (x, y)) s) t := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    simp only [iteratedDeriv_succ']
    rw [← funext (iteratedDeriv_deriv_comm hf l s)]
    exact ih (contDiff_iff_contDiffAt.2 fun _ ↦ hf.contDiffAt.contDiffAt_deriv_snd (by simp))

end TauCeti
