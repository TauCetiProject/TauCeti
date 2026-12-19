/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Convex.Lipschitz
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Gluing a Lipschitz annulus to a disk

A map on the unit ball and a map on a concentric annulus glue to a Lipschitz map
on the outer ball after rescaling the inner disk. The restriction to the outer
sphere is exactly the outer boundary data of the annulus.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Metric Set
open scoped ENNReal NNReal

namespace LipschitzOnWith

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoEMetricSpace Y]
  {f g : E → Y} {K L : ℝ≥0} {r R : ℝ}

/-- The piecewise map attaching an annulus to a rescaled unit ball is Lipschitz on the outer ball.
The argument of the inner map is divided by the inner radius. -/
theorem piecewise_closedBall_inv_smul [∀ x, Decidable (x ∈ closedBall (0 : E) r)] (hr : 0 < r)
    (hf : LipschitzOnWith K f (closedBall 0 1))
    (hg : LipschitzOnWith L g (closedBall 0 R ∩ {x | r ≤ ‖x‖}))
    (hfg : ∀ x ∈ sphere 0 r, f (r⁻¹ • x) = g x) :
    LipschitzOnWith (max (K * ‖r⁻¹‖₊) L)
      ((closedBall 0 r).piecewise (fun x ↦ f (r⁻¹ • x)) g) (closedBall 0 R) := by
  have hmaps : MapsTo (fun x : E ↦ r⁻¹ • x) (closedBall 0 R ∩ {x | ‖x‖ ≤ r})
      (closedBall 0 1) := by
    intro x hx
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    calc
      r⁻¹ * ‖x‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.2 hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have h := piecewise_of_convex (convex_closedBall (0 : E) R)
    continuous_norm.continuousOn (hf.comp (lipschitzWith_smul r⁻¹).lipschitzOnWith hmaps) hg
    (fun x _ hx ↦ hfg x (mem_sphere_zero_iff_norm.2 hx))
  have hpiece :
      (closedBall (0 : E) r).piecewise (fun x ↦ f (r⁻¹ • x)) g =
        {x | ‖x‖ ≤ r}.piecewise (fun x ↦ f (r⁻¹ • x)) g := by
    funext x
    by_cases hx : x ∈ closedBall (0 : E) r
    · rw [piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ (mem_closedBall_zero_iff.1 hx)]
    · rw [piecewise_eq_of_notMem _ _ _ hx,
        piecewise_eq_of_notMem _ _ _ (mt mem_closedBall_zero_iff.2 hx)]
  rw [hpiece]
  exact h

/-- Attach a Lipschitz annulus to a rescaled Lipschitz filling of its inner sphere. The resulting
Lipschitz map agrees with the rescaled disk on the inner ball and with the annulus on the entire
closed annulus, including the outer boundary sphere. -/
theorem exists_extension_closedBall_of_annulus (hr : 0 < r)
    (hf : LipschitzOnWith K f (closedBall 0 1))
    (hg : LipschitzOnWith L g (closedBall 0 R ∩ {x | r ≤ ‖x‖}))
    (hfg : ∀ x ∈ sphere 0 r, f (r⁻¹ • x) = g x) :
    ∃ F : E → Y, LipschitzOnWith (max (K * ‖r⁻¹‖₊) L) F (closedBall 0 R) ∧
      EqOn F (fun x ↦ f (r⁻¹ • x)) (closedBall 0 r) ∧
      EqOn F g {x | r ≤ ‖x‖} := by
  classical
  refine ⟨_, piecewise_closedBall_inv_smul hr hf hg hfg, ?_, ?_⟩
  · exact fun x hx ↦ piecewise_eq_of_mem _ _ _ hx
  · intro x hx
    have hx' : r ≤ ‖x‖ := hx
    rcases eq_or_lt_of_le hx' with heq | hlt
    · rw [piecewise_eq_of_mem _ _ _ (mem_closedBall_zero_iff.2 heq.ge)]
      exact hfg x (mem_sphere_zero_iff_norm.2 heq.symm)
    · exact piecewise_eq_of_notMem _ _ _ (fun hx' ↦ hlt.not_ge (mem_closedBall_zero_iff.1 hx'))

end LipschitzOnWith
