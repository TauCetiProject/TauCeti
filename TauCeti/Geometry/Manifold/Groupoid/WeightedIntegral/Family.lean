/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Family

/-!
# Weighted integrals of continuous families of top forms

Let `C` be a groupoid whose objects form a manifold with an orientation `o`, and whose target map is
continuous, as for a proper étale presentation of an orbifold. Let `θ_p`, for `p` in a topological
space, be top forms on the objects, all supported in the orbit of one compact set, whose coordinate
expressions are jointly continuous in `p` and the point. This file shows that the weighted integral
of `θ_p` (`TauCeti.Quiver.weightedIntegral`) depends continuously on `p`
(`TauCeti.Quiver.continuous_weightedIntegral_of_continuousOn_inChartAt`).

If the groupoid has a continuous cutoff function, the weighted integrals of all the `θ_p` are the
integrals of `c • θ_p` for one such function `c`
(`TauCeti.Quiver.exists_isCutoff_forall_weightedIntegral_eq`); otherwise they are all zero
(`TauCeti.Quiver.weightedIntegral_of_not_exists`). In the first case the support condition of
cutoff functions puts the supports of all the `c • θ_p` into one compact set, and integrals of such
families are continuous (`TauCeti.continuous_integralTopForm_of_continuousOn_inChartAt`).

## Main results

* `TauCeti.Quiver.continuous_weightedIntegral_of_continuousOn_inChartAt`: the weighted integral of a
  family of top forms supported in the orbit of one compact set, with jointly continuous coordinate
  expressions, is continuous in the parameter.

## References

* A. Weinstein, *The volume of a differentiable stack*, Lett. Math. Phys. 90 (2009), 353–371
  (integration on proper étale groupoids with cutoff functions).
-/

public section

noncomputable section

open Set
open scoped Manifold

namespace TauCeti.Quiver

variable {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [CategoryTheory.Groupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I 1 C] [TopologicalSpace (Quiver.Total C)]
  {k : ℕ} {P : Type*} [TopologicalSpace P]

/-- **Weighted integrals of continuous families of top forms are continuous.** Let `θ_p`, for `p` in
a topological space, be top forms on the objects of a groupoid with continuous target map, all
supported in the orbit of one compact set `K`, whose coordinate expressions
`(p, z) ↦ (θ_p).inChartAt x z` are jointly continuous on every preferred chart target. Then the
weighted integral of `θ_p` is continuous in `p`. -/
theorem continuous_weightedIntegral_of_continuousOn_inChartAt
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C))
    (o : Manifold.Orientation I C (Fin k)) {θ : P → RoughForm I C ℝ k} {K : Set C}
    (hK : IsCompact K) (hsupp : ∀ p, _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (θ p) ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K))
    (hθ : ∀ x : C, ContinuousOn (fun q : P × E ↦ (θ q.1).inChartAt x q.2)
      (univ ×ˢ (extChartAt I x).target)) :
    Continuous fun p ↦ weightedIntegral o (θ p) := by
  by_cases hcut : ∃ c : C → ℝ, IsCutoff c ∧ Continuous c
  · obtain ⟨c, hc, hcc, hint⟩ := exists_isCutoff_forall_weightedIntegral_eq (I := I) (k := k) hcut
    simp only [hint]
    refine continuous_integralTopForm_of_continuousOn_inChartAt o
      ((hc.isCompact_preimage_inter hK).image ht) (fun p x hx ↦ ?_) fun x ↦ ?_
    · obtain ⟨a, haK, rfl⟩ := hsupp p (tsupport_smul_subset_right _ _ hx)
      exact ⟨a, ⟨haK, tsupport_smul_subset_left _ _ hx⟩, rfl⟩
    · simp only [RoughForm.inChartAt_fun_smul]
      exact (hcc.comp_continuousOn ((continuousOn_extChartAt_symm x).comp continuousOn_snd
        fun q (hq : q ∈ univ ×ˢ (extChartAt I x).target) ↦ hq.2)).smul (hθ x)
  · simp only [weightedIntegral_of_not_exists hcut]
    exact continuous_const

end TauCeti.Quiver
