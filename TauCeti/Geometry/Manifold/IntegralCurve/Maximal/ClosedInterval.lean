/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# Integral curves on closed subintervals of a maximal interval

An integral curve on the closed interval between zero and a time `t` is the restriction
of the maximal integral curve through its initial point. Uniqueness identifies the two
curves where both are defined, and the compact image of the given curve rules out a
finite endpoint of the maximal interval between zero and `t`.
-/

public section

open Set
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {V : (x : M) → TangentSpace I x} {γ : ℝ → M} {t : ℝ}

/-- The closed interval of an integral curve between `0` and `t` lies in the maximal interval
through its initial point, and the two curves agree throughout that closed interval. -/
theorem IsMIntegralCurveOn.uIcc_subset_maximalIntegralCurveInterval_and_eqOn
    (hγ : IsMIntegralCurveOn γ V (uIcc 0 t))
    (hV : CMDiff 1 (fun y ↦ (⟨y, V y⟩ : TangentBundle I M))) :
    uIcc 0 t ⊆ maximalIntegralCurveInterval V (γ 0) ∧
      EqOn (maximalIntegralCurve V (γ 0)) γ (uIcc 0 t) := by
  let J := maximalIntegralCurveInterval V (γ 0)
  have h0 : 0 ∈ J := zero_mem_maximalIntegralCurveInterval (hV (γ 0))
  have heq : EqOn (maximalIntegralCurve V (γ 0)) γ (J ∩ uIcc 0 t) :=
    ((isMIntegralCurveOn_maximalIntegralCurve hV).mono inter_subset_left).eqOn_of_isPreconnected
      (hγ.mono inter_subset_right)
      (ordConnected_maximalIntegralCurveInterval.inter inferInstance).isPreconnected
      ⟨h0, left_mem_uIcc⟩ (fun _ _ ↦ hV _) maximalIntegralCurve_zero
  have hK := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  have hmaps : MapsTo (maximalIntegralCurve V (γ 0)) (J ∩ uIcc 0 t) (γ '' uIcc 0 t) :=
    fun u hu ↦ ⟨u, hu.2, (heq hu).symm⟩
  have ht : t ∈ J := by
    rcases le_total 0 t with ht | ht
    · exact mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico hV hK ht
        (hmaps.mono (inter_subset_inter_right _ (uIcc_of_le ht ▸ Ico_subset_Icc_self)) Subset.rfl)
    · exact mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc hV hK ht
        (hmaps.mono (inter_subset_inter_right _ (uIcc_of_ge ht ▸ Ioc_subset_Icc_self)) Subset.rfl)
  have hsub := ordConnected_maximalIntegralCurveInterval.uIcc_subset h0 ht
  exact ⟨hsub, fun _ hu ↦ heq ⟨hsub hu, hu⟩⟩

end
