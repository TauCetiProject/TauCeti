/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Normed.Operator.Compact.Calkin

/-!
# The functional calculus and compact perturbations

The functional calculus preserves compact perturbations: polynomials do
(`IsCompactOperator.aeval_sub_aeval`), and the ideal of compact operators is closed, so the
Weierstrass approximation theorem extends this to continuous functions.

## Main results

* `IsCompactOperator.cfc_sub_cfc`: if `S - T` is compact for self-adjoint operators `S` and `T` on a
  real or complex Hilbert space, then so is `f(S) - f(T)`.
-/

public section

namespace IsCompactOperator

section CompactPerturbation

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

open Filter Topology in
/-- **The functional calculus preserves compact perturbations.** If `S` and `T` are self-adjoint
operators on a Hilbert space over `ℝ` or `ℂ` and `S - T` is compact, then `f(S) - f(T)` is compact
for every real function `f` continuous on both spectra. -/
theorem cfc_sub_cfc {S T : E →L[𝕜] E} (h : IsCompactOperator (S - T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ S ∪ spectrum ℝ T))
    (hS : IsSelfAdjoint S := by cfc_tac) (hT : IsSelfAdjoint T := by cfc_tac) :
    IsCompactOperator (cfc f S - cfc f T : E →L[𝕜] E) := by
  have hK : IsCompact (spectrum ℝ S ∪ spectrum ℝ T) :=
    (ContinuousFunctionalCalculus.isCompact_spectrum S).union
      (ContinuousFunctionalCalculus.isCompact_spectrum T)
  -- Extend `f` to the line, and approximate the extension by polynomials on an interval.
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hf⟩
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  choose p hp using fun n : ℕ ↦ exists_polynomial_near_of_continuousOn a b g
    g.continuous.continuousOn _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hu : TendstoUniformlyOn (fun n ↦ (p n).eval) f atTop (spectrum ℝ S ∪ spectrum ℝ T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn x hx
    have hgx : g x = f x := congrArg (fun k ↦ k ⟨x, hx⟩) hg
    rw [← hgx, dist_comm, Real.dist_eq]
    exact (hp n x ⟨ha hx, hb hx⟩).trans hn
  have hlim (R : E →L[𝕜] E) (hR : IsSelfAdjoint R)
      (hsub : spectrum ℝ R ⊆ spectrum ℝ S ∪ spectrum ℝ T) :
      Tendsto (fun n ↦ Polynomial.aeval R (p n)) atTop (𝓝 (cfc f R)) := by
    simp only [← cfc_polynomial _ R hR]
    exact tendsto_cfc_fun (hu.mono hsub) (.of_forall fun n ↦ (p n).continuous.continuousOn)
  exact isCompactOperator_of_tendsto
    ((hlim S hS Set.subset_union_left).sub (hlim T hT Set.subset_union_right))
    (.of_forall fun n ↦ h.aeval_sub_aeval (p n))

end CompactPerturbation

end IsCompactOperator
