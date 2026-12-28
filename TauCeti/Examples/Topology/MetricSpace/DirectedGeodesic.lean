/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# A directed geodesic whose restriction is not geodesic

A value of negative infinity between the endpoints forces every path to attain that
value. The metric can still distinguish affine from nonaffine paths on a subinterval.
-/

public section

namespace TauCeti

open Set

/-- The Dirichlet metric with all off-diagonal steps starting before time zero
assigned negative infinity. The diagonal retains value zero. -/
noncomputable def truncatedDirichletMetric (p q : ℝ × ℝ) : EReal :=
  if p.2 < 0 ∧ p ≠ q then ⊥ else dirichletMetric p q

/-- The cutoff applies only to off-diagonal steps starting before zero. -/
theorem truncatedDirichletMetric_def (p q : ℝ × ℝ) :
    truncatedDirichletMetric p q = if p.2 < 0 ∧ p ≠ q then ⊥ else dirichletMetric p q :=
  by rfl

/-- A stationary step costs zero even before the cutoff. -/
@[simp] theorem truncatedDirichletMetric_self (p : ℝ × ℝ) :
    truncatedDirichletMetric p p = 0 := by
  simp [truncatedDirichletMetric_def]

/-- A nonstationary step from negative time has value negative infinity. -/
@[simp] theorem truncatedDirichletMetric_of_neg {p q : ℝ × ℝ} (h : p.2 < 0) (hne : p ≠ q) :
    truncatedDirichletMetric p q = ⊥ := by
  simp [truncatedDirichletMetric_def, h, hne]

/-- From time zero onward the cutoff leaves the Dirichlet metric unchanged. -/
@[simp] theorem truncatedDirichletMetric_of_nonneg {p : ℝ × ℝ} (h : 0 ≤ p.2) (q : ℝ × ℝ) :
    truncatedDirichletMetric p q = dirichletMetric p q := by
  simp [truncatedDirichletMetric_def, h.not_gt]

/-- Suppressing steps from negative times preserves the reverse triangle inequality. -/
theorem isNegativeDirectedMetric_truncatedDirichletMetric :
    IsNegativeDirectedMetric truncatedDirichletMetric where
  self := truncatedDirichletMetric_self
  ne_top p q := by
    rw [truncatedDirichletMetric_def]
    split
    · exact bot_ne_top
    · exact isNegativeDirectedMetric_dirichletMetric.ne_top p q
  triangle p q r := by
    by_cases hpq : p = q
    · subst q
      simp
    by_cases hp : p.2 < 0
    · rw [truncatedDirichletMetric_of_neg hp hpq]
      simp
    have hp₀ := le_of_not_gt hp
    by_cases hq : q.2 < 0
    · have h := dirichletMetric_of_not_lt (not_lt.mpr (hq.le.trans (le_of_not_gt hp))) hpq
      simp [hp₀, h]
    simpa [hp₀, le_of_not_gt hq] using
      isNegativeDirectedMetric_dirichletMetric.triangle p q r

/-- On a nontrivial interval starting before zero, the single endpoint step already
forces the path length to be negative infinity. -/
@[simp] theorem directedPathLength_truncatedDirichletMetric_of_neg
    {γ : ℝ → ℝ} {s t : ℝ} (hs : s < 0) (hst : s < t) :
    directedPathLength truncatedDirichletMetric γ s t = ⊥ :=
  eq_bot_iff.mpr ((directedPathLength_le _ _ hst).trans_eq
    (truncatedDirichletMetric_of_neg hs (fun e => hst.ne (congrArg Prod.snd e))))

/-- The cutoff preserves path length on intervals starting at nonnegative time. -/
@[simp] theorem directedPathLength_truncatedDirichletMetric_of_nonneg
    {γ : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) :
    directedPathLength truncatedDirichletMetric γ s t =
      directedPathLength dirichletMetric γ s t := by
  rw [directedPathLength_def, directedPathLength_def]
  refine iInf_congr fun n => iInf_congr fun τ => iInf_congr fun hτ =>
    iInf_congr fun h₀ => iInf_congr fun _ => Finset.sum_congr rfl fun i _ => ?_
  exact truncatedDirichletMetric_of_nonneg (hs.trans (h₀ ▸ hτ.monotone (Fin.zero_le _))) _

/-- On a nontrivial interval every path starting before zero is geodesic.
For later starts precisely the affine paths are geodesic. -/
theorem isDirectedGeodesic_truncatedDirichletMetric_iff
    {γ : ℝ → ℝ} {s t : ℝ} (hst : s < t) :
    IsDirectedGeodesic truncatedDirichletMetric γ s t ↔
      s < 0 ∨ ∀ r ∈ Icc s t, γ r = γ s + (r - s) / (t - s) * (γ t - γ s) := by
  by_cases hs : s < 0
  · rw [isDirectedGeodesic_iff, directedPathLength_truncatedDirichletMetric_of_neg hs hst,
      truncatedDirichletMetric_of_neg hs (fun e => hst.ne (congrArg Prod.snd e))]
    exact iff_of_true rfl (Or.inl hs)
  rw [or_iff_right hs, ← isDirectedGeodesic_dirichletMetric_iff hst,
    isDirectedGeodesic_iff, directedPathLength_truncatedDirichletMetric_of_nonneg (le_of_not_gt hs),
    truncatedDirichletMetric_of_nonneg (le_of_not_gt hs), isDirectedGeodesic_iff]

/-- The parabola is geodesic from time −1 to 1 but its restriction to [0, 1] is not. -/
theorem isDirectedGeodesic_and_not_isDirectedGeodesic_truncatedDirichletMetric_sq :
    IsDirectedGeodesic truncatedDirichletMetric (fun r => r ^ 2) (-1) 1 ∧
      ¬ IsDirectedGeodesic truncatedDirichletMetric (fun r => r ^ 2) 0 1 := by
  rw [isDirectedGeodesic_truncatedDirichletMetric_iff (by norm_num),
    isDirectedGeodesic_truncatedDirichletMetric_iff zero_lt_one]
  refine ⟨Or.inl (by norm_num), fun h => ?_⟩
  have hm := h.resolve_left (lt_irrefl _) (1 / 2) (by norm_num [mem_Icc])
  norm_num at hm

end TauCeti
