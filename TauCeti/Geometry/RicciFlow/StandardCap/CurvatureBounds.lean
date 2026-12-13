/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.StandardCap.CylindricalEnd
import TauCeti.LinearAlgebra.Dimension.FactFinrank

/-!
# Curvature bounds of a standard cap

These bounds supply initial-metric estimates for noncompact standard-cap Ricci flow.
In ambient dimension at least three the scalar curvature has a uniform positive lower
bound. In every finite dimension the full curvature norm has a uniform upper bound.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Definition 12.1 and Lemma 12.3.
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Metric Module Set
open scoped ContDiff InnerProductSpace Manifold TauCeti

namespace TauCeti.IsStandardCapProfile

open TauCeti.Manifold

variable {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The positive scalar curvature of a standard cap of ambient dimension at least three
has a uniform positive lower bound depending on the profile. -/
theorem exists_pos_le_scalarCurvature_metric (hdim : 3 ≤ finrank ℝ V) :
    ∃ c > 0, ∀ x : V, c ≤ (hf.metric V).scalarCurvature x := by
  obtain ⟨R, hR, hend⟩ := hf.exists_scalarCurvature_metric_eq_cylinder (V := V)
  have hnonempty : (closedBall (0 : V) R).Nonempty := ⟨0, mem_closedBall_self hR.le⟩
  obtain ⟨y, -, hmin⟩ := (isCompact_closedBall (0 : V) R).exists_isMinOn hnonempty
    (hf.metric V).continuous_scalarCurvature.continuousOn
  let c := (hf.metric V).scalarCurvature y
  let k := (finrank ℝ V - 1 : ℝ) * (finrank ℝ V - 2 : ℝ) / 2
  have hd : (3 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hdim
  have hk : 0 < k := div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  refine ⟨min c k, lt_min (hf.scalarCurvature_metric_pos hdim y) hk, fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ R with hx | hx
  · exact (min_le_left _ _).trans (hmin (by simpa only [mem_closedBall_zero_iff] using hx))
  · rw [hend x hx.le]
    exact min_le_right _ _

/-- The full curvature of the standard cap has a uniform upper bound depending on its
profile and dimension. -/
theorem exists_riemannCurvatureNorm_metric_le :
    ∃ C > 0, ∀ x : V, (hf.metric V).riemannCurvatureNorm x ≤ C := by
  obtain ⟨R, hR⟩ := hf.exists_eq_sqrt_two
  obtain ⟨A, hA, hcore⟩ := (hf.metric V).exists_riemannCurvatureNorm_le_of_isCompact
    (isCompact_closedBall (0 : V) (max R 0))
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨A, hA, fun x ↦ hcore x (Subsingleton.elim x 0 ▸
      mem_closedBall_self (le_max_right R 0))⟩
  obtain ⟨n, _⟩ := exists_fact_finrank_eq_succ (R := ℝ) (M := V)
  let g := sphereRoundMetricOfRadius (E := V) (n := n) (Real.sqrt 2) (Real.sqrt_pos.2 two_pos)
  let : CompactSpace (sphere (0 : V) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨B, -, hsphere⟩ := g.exists_riemannCurvatureNorm_le_of_isCompact isCompact_univ
  refine ⟨max A B, hA.trans_le (le_max_left _ _), fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ (max R 0) with hx | hx
  · exact (hcore x (by simpa only [mem_closedBall_zero_iff] using hx)).trans (le_max_left _ _)
  rw [hf.riemannCurvatureNorm_metric_eq_of_lt (n := n) (fun r hr ↦ hR r hr.le)
    ((le_max_left R 0).trans_lt hx)]
  exact (hsphere _ (mem_univ _)).trans (le_max_right _ _)

end TauCeti.IsStandardCapProfile
