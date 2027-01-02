/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Comass
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.PositiveCone
public import TauCeti.Analysis.Normed.Module.Alternating.PositiveOneOne
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Pullbacks of two-forms close to the cone of positive `(1,1)`-forms

Let `V` be a finite-dimensional real inner product space with an orthogonal almost complex structure
`j`, and let `L : F → V` be a linear map from a normed space with an almost complex structure `j'`,
complex linear in the sense that `L ∘ j' = j ∘ L`. The cone
`TauCeti.AlmostComplexStructure.positiveCone` consists exactly of the positive `(1,1)`-forms
`ContinuousAlternatingMap.IsPositiveOneOne` for `j`
(`TauCeti.AlmostComplexStructure.mem_positiveCone_iff_isPositiveOneOne`), so the pullback by `L` of
a form in the cone is a positive `(1,1)`-form for `j'`. So the pullback
of a two-form `Θ` on `V` is at distance at most `‖L‖ ^ 2 dist(Θ, positiveCone)` from a positive
`(1,1)`-form for `j'`
(`TauCeti.AlmostComplexStructure.exists_isPositiveOneOne_norm_compContinuousLinearMap_sub_le`).
This carries estimates for the distance to the cone to coordinates that are not orthonormal.
-/

public section

open Metric exteriorPower
open scoped RealInnerProductSpace

namespace TauCeti.AlmostComplexStructure

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {j : AlmostComplexStructure V}

/-- For an orthogonal almost complex structure `j`, the cone of positive `(1,1)`-forms consists
exactly of the two-forms that are positive `(1,1)`-forms for `j`, viewed as a continuous linear
map. -/
theorem mem_positiveCone_iff_isPositiveOneOne (hj : ∀ v w, ⟪j v, j w⟫ = ⟪v, w⟫)
    {η : ⋀[ℝ]^2 V} :
    η ∈ j.positiveCone ↔
      (alternatingFormEquiv V 2 η).IsPositiveOneOne (LinearMap.toContinuousLinearMap j.toLinearMap)
    := by
  rw [mem_positiveCone, lieMap_eq_zero_iff_forall_inner_ιMulti_apply hj]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun v w ↦ ?_, fun v ↦ by simpa using h2 v⟩,
    fun hp ↦ ⟨fun v w ↦ ?_, fun v ↦ by simpa using hp.nonneg v⟩⟩
  · have h := h1 v (j w)
    rw [j.apply_apply, ← alternatingFormEquiv_apply, ← alternatingFormEquiv_apply,
      ContinuousAlternatingMap.apply_vecCons_neg_right] at h
    rw [LinearMap.coe_toContinuousLinearMap', ← h, neg_neg]
  · simpa using hp.apply_map_map (fun v ↦ j.apply_apply v) v w

/-- The pullback of a form in the cone of positive `(1,1)`-forms by a complex linear map is a
positive `(1,1)`-form. -/
theorem isPositiveOneOne_compContinuousLinearMap (hj : ∀ v w, ⟪j v, j w⟫ = ⟪v, w⟫)
    {j' : F →L[ℝ] F} {L : F →L[ℝ] V} (hL : ∀ v, L (j' v) = j (L v)) {η : ⋀[ℝ]^2 V}
    (hη : η ∈ j.positiveCone) :
    ((alternatingFormEquiv V 2 η).compContinuousLinearMap L).IsPositiveOneOne j' :=
  ((mem_positiveCone_iff_isPositiveOneOne hj).1 hη).compContinuousLinearMap hL

/-- The pullback of a two-form `Θ` by a complex linear map `L` is as close to a positive
`(1,1)`-form as `Θ` is to the cone of positive forms, up to the factor `‖L‖ ^ 2`: pull back the
nearest positive form. -/
theorem exists_isPositiveOneOne_norm_compContinuousLinearMap_sub_le
    (hj : ∀ v w, ⟪j v, j w⟫ = ⟪v, w⟫) {j' : F →L[ℝ] F} {L : F →L[ℝ] V}
    (hL : ∀ v, L (j' v) = j (L v)) (Θ : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ p : F [⋀^Fin 2]→L[ℝ] ℝ, p.IsPositiveOneOne j' ∧
      ‖Θ.compContinuousLinearMap L - p‖ ≤ ‖L‖ ^ 2 * infDist ((alternatingFormEquiv V 2).symm Θ)
        (j.positiveCone : Set (⋀[ℝ]^2 V)) := by
  obtain ⟨η, hη, hd⟩ := (j.isClosed_positiveCone).exists_infDist_eq_dist ⟨0, zero_mem _⟩
    ((alternatingFormEquiv V 2).symm Θ)
  refine ⟨_, isPositiveOneOne_compContinuousLinearMap hj hL hη, ?_⟩
  set q := alternatingFormEquiv V 2 η
  have e1 : Θ.compContinuousLinearMap L - q.compContinuousLinearMap L =
      (Θ - q).compContinuousLinearMap L := by
    ext v
    simp only [sub_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have e2 : ‖Θ - q‖ ≤ infDist ((alternatingFormEquiv V 2).symm Θ)
      (j.positiveCone : Set (⋀[ℝ]^2 V)) := by
    rw [hd, dist_eq_norm]
    refine le_trans (le_of_eq ?_) (norm_alternatingFormEquiv_le _)
    rw [map_sub, LinearEquiv.apply_symm_apply]
  rw [e1]
  refine ((Θ - q).norm_compContinuousLinearMap_le L).trans ?_
  rw [Fintype.card_fin, mul_comm]
  gcongr

end TauCeti.AlmostComplexStructure
