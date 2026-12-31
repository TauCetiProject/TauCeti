/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Optimization.InteriorPoint.CentralPath
public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.DampedNewton
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.DampedNewton.Convergence

/-!
# Newton steps per centering step

Starting from a central point for parameter `t`, the gap estimate `TauCeti.centering_gap`
bounds the number of damped Newton steps before quadratic convergence for parameter `μ t`.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, 2004, §§11.5.1–11.5.2,
  (11.24)–(11.26), pp. 586–589, with backtracking in place of explicit damping.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

/-- **Newton steps per centering step.** For `m` constraints and `γ = 1/4 - log (5/4)`,
at most `m (μ - 1 - log μ) / γ` steps precede the quadratic phase. Adding
`log₂ log₂ (1/ε)` suffices for objective accuracy `ε ∈ (0, 1/2]`. -/
theorem centering_dampedNewtonSeq {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {S : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ} {t μ : ℝ}
    {x : E} (hf₀ : ConvexOn ℝ S f₀) (hg : ∀ i, ConvexOn ℝ S (g i)) (ht : 0 ≤ t) (hμ : 0 < μ)
    (hx : x ∈ strictFeasibleSet S g)
    (hmin : IsMinOn (fun z => t * f₀ z + logBarrier g z) (strictFeasibleSet S g) x)
    (hF : SelfConcordantOn (fun z => μ * t * f₀ z + logBarrier g z) (strictFeasibleSet S g))
    (hbar : ∀ y ∈ frontier (strictFeasibleSet S g),
      Tendsto (fun z => μ * t * f₀ z + logBarrier g z) (𝓝[strictFeasibleSet S g] y) atTop)
    (hpd : ∀ v : E, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ fun z => μ * t * f₀ z + logBarrier g z) x v v) :
    (∃ k₀ : ℕ, (k₀ : ℝ) ≤
        Fintype.card ι * (μ - 1 - Real.log μ) / (1 / 4 - Real.log (5 / 4)) ∧
        ∀ j : ℕ, 2 * newtonDecrement (fun z => μ * t * f₀ z + logBarrier g z)
          (dampedNewtonSeq (fun z => μ * t * f₀ z + logBarrier g z) x (k₀ + j)) ≤
            (1 / 2) ^ (2 ^ j)) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ l : ℕ,
        Fintype.card ι * (μ - 1 - Real.log μ) / (1 / 4 - Real.log (5 / 4)) +
            Real.logb 2 (Real.logb 2 (1 / ε)) ≤ l →
          ∀ y ∈ strictFeasibleSet S g,
            μ * t * f₀ (dampedNewtonSeq (fun z => μ * t * f₀ z + logBarrier g z) x l) +
                logBarrier g (dampedNewtonSeq (fun z => μ * t * f₀ z + logBarrier g z) x l) -
              (μ * t * f₀ y + logBarrier g y) ≤ ε := by
  let F := fun z => μ * t * f₀ z + logBarrier g z
  let B := Fintype.card ι * (μ - 1 - Real.log μ)
  have hp (y) (hy : y ∈ strictFeasibleSet S g) : F x - B ≤ F y :=
    sub_le_comm.mp (centering_gap hf₀ hg ht hμ hx hmin hy)
  have h := dampedNewtonSeq_two_phase hF hbar hx hpd hp
  rw [show μ * t * f₀ x + logBarrier g x - (F x - B) = B from sub_sub_cancel _ _] at h
  exact h

end TauCeti
