/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Metric
import TauCeti.Topology.MetricSpace.Holder

/-!
# Continuous representatives of functions of finite energy on the Sierpiński gasket

Energy controls the squared difference of two vertex values through the resistance.
The Euclidean bound on resistance thus gives a Hölder estimate with half the resistance
exponent. The vertex values determine a continuous function on the gasket, even though
the original function may be arbitrary off the vertices.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Theorem 7.4 (1) and Lemma 7.4.4.
-/

public section

noncomputable section

open Set
open scoped ENNReal NNReal

namespace TauCeti.SierpinskiGasket

/-- **Finite energy implies Hölder continuity on the vertices.** The Hölder constant is
bounded by a universal constant times the square root of the energy. -/
theorem exists_abs_sub_le_of_energyLimit_ne_top :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Plane → ℝ, energyLimit f ≠ ⊤ → ∀ x ∈ vertexSet, ∀ y ∈ vertexSet,
      |f x - f y| ≤
        C * √(energyLimit f).toReal * dist x y ^ (Real.log (5 / 3) / (2 * Real.log 2)) := by
  obtain ⟨C, hC, hR⟩ := exists_resistance_le
  refine ⟨√C, by positivity, fun f hf x hx y hy ↦ ?_⟩
  have h := ENNReal.toReal_le_of_le_ofReal (by positivity) (hR x hx y hy)
  have hs := (sq_sub_le_toReal_resistance_mul_toReal_energyLimit hf hx hy).trans
    (mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg)
  rw [← Real.sqrt_sq_eq_abs]
  refine (Real.sqrt_le_sqrt hs).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC.le,
    Real.sqrt_eq_rpow (dist x y ^ _), ← Real.rpow_mul dist_nonneg]
  rw [show Real.log (5 / 3) / Real.log 2 * (1 / 2) = Real.log (5 / 3) / (2 * Real.log 2)
    by ring]
  ring

/-- **Continuous extension from the vertices.** A function of finite energy agrees on the
vertices with a function continuous on the gasket. Any two such extensions agree on `K`. -/
theorem exists_continuousOn_eqOn_of_energyLimit_ne_top {K : Set Plane}
    (hK : sierpinskiIFS.IsAttractor K) {f : Plane → ℝ} (hf : energyLimit f ≠ ⊤) :
    ∃ g : Plane → ℝ, ContinuousOn g K ∧ EqOn g f vertexSet ∧
      ∀ h : Plane → ℝ, ContinuousOn h K → EqOn h f vertexSet → EqOn h g K := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_sub_le_of_energyLimit_ne_top
  have hβ : 0 < Real.log (5 / 3) / (2 * Real.log 2) :=
    div_pos (Real.log_pos (by norm_num)) (mul_pos two_pos (Real.log_pos (by norm_num)))
  have hholder : HolderOnWith ⟨C * √(energyLimit f).toReal, by positivity⟩
      ⟨_, hβ.le⟩ f vertexSet := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    rw [Real.dist_eq]
    exact hbound f hf x hx y hy
  obtain ⟨g, hg, hgK⟩ := hholder.exists_eqOn_holderOnWith_closure hβ
  rw [closure_vertexSet hK] at hgK
  have hc := hgK.continuousOn hβ
  exact ⟨g, hc, hg, fun h hh he ↦ (he.trans hg.symm).of_subset_closure hh hc
    (vertexSet_subset_of_isAttractor hK) (closure_vertexSet hK).ge⟩

end TauCeti.SierpinskiGasket
