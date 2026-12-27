/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Projection
import TauCeti.Analysis.InnerProductSpace.Projection.Inner
import TauCeti.Analysis.InnerProductSpace.WeakSolution

/-!
# Projections preserving prescribed moments

For a projection onto a closed subspace `V` to preserve all inner products against a
test space `U`, the orthogonal projection onto `V` must be bounded below on `U`.
This condition is also sufficient with the same constant. The tests can be enlarged
by the untested directions of `V` without changing the bound, so the resulting map
fixes all of `V`. This is useful for constructing flux projections that preserve
moments against gradients while fixing divergence-free fields.
-/

public section

open scoped InnerProductSpace

namespace Submodule

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  (V U : Submodule 𝕜 H) {C : ℝ}

/-- A lower bound for projection onto `V` on `U` extends to the orthogonal sum of `U`
and the part of `V` perpendicular to `U`, provided the inverse bound is at least one. -/
theorem norm_le_mul_norm_starProjection_of_mem_sup_inf_orthogonal [V.HasOrthogonalProjection]
    (hC : 1 ≤ C) (h : ∀ u ∈ U, ‖u‖ ≤ C * ‖V.starProjection u‖)
    {x : H} (hx : x ∈ U ⊔ V ⊓ Uᗮ) : ‖x‖ ≤ C * ‖V.starProjection x‖ := by
  obtain ⟨u, hu, v, ⟨hv, hvu⟩, rfl⟩ := mem_sup.mp hx
  have huv : ⟪u, v⟫_𝕜 = 0 := (U.mem_orthogonal v).mp hvu u hu
  have hp : ⟪V.starProjection u, v⟫_𝕜 = 0 := by
    rw [inner_starProjection_left_of_mem hv, huv]
  rw [map_add, starProjection_eq_self_iff.mpr hv]
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans hC) (norm_nonneg _))
  simp only [mul_pow, norm_add_sq (𝕜 := 𝕜), huv, hp, map_zero, mul_zero, add_zero, mul_add]
  simp only [← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h u hu) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hC) 2)

/-- There is a projection onto `V` of norm at most `C ≥ 1` preserving
moments against `U` if and only if the orthogonal projection onto `V` has lower bound
`1 / C` on `U`. No closedness or finite dimensionality of the test space is required. -/
theorem exists_isProj_inner_eq_iff [CompleteSpace H] [CompleteSpace V] (hC : 1 ≤ C) :
    (∃ J : H →L[𝕜] H, LinearMap.IsProj V J ∧ ‖J‖ ≤ C ∧
      ∀ x, ∀ u ∈ U, ⟪J x, u⟫_𝕜 = ⟪x, u⟫_𝕜) ↔
    ∀ u ∈ U, ‖u‖ ≤ C * ‖V.starProjection u‖ := by
  constructor
  · rintro ⟨J, hJ, hn, he⟩ u hu
    have h : ContinuousLinearMap.adjoint J (V.starProjection u) = u := by
      apply ext_inner_left 𝕜
      intro x
      rw [ContinuousLinearMap.adjoint_inner_right, inner_starProjection_right_of_mem (hJ.map_mem x),
        he x u hu]
    calc
      ‖u‖ = ‖ContinuousLinearMap.adjoint J (V.starProjection u)‖ := congrArg norm h.symm
      _ ≤ _ := (ContinuousLinearMap.adjoint J).le_opNorm _
      _ ≤ _ := by rw [LinearIsometryEquiv.norm_map]; gcongr
  intro h
  let W := U ⊔ V ⊓ Uᗮ
  have hc : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨P, hn, -, hp⟩ := LinearMap.exists_continuousLinearMap_inner_apply_eq_of_mul_norm_le
    (V.orthogonalProjectionOnto.toLinearMap.comp W.subtype) W.subtype (inv_pos.mpr hc) (by
      intro w
      rw [inv_mul_le_iff₀ hc]
      simpa only [starProjection_apply, norm_coe, LinearMap.comp_apply, subtype_apply,
        ContinuousLinearMap.coe_coe] using
        V.norm_le_mul_norm_starProjection_of_mem_sup_inf_orthogonal U hC h w.property)
  let J := V.subtypeL.comp P
  have he (x : H) (w : H) (hw : w ∈ W) : ⟪J x, w⟫_𝕜 = ⟪x, w⟫_𝕜 := by
    simpa only [J, ContinuousLinearMap.comp_apply, subtypeL_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, subtype_apply, inner_orthogonalProjectionOnto_eq_of_mem_left]
      using hp x ⟨w, hw⟩
  have hm (x : H) : J x ∈ V := (P x).property
  have hu (x : H) (u : H) (hu : u ∈ U) := he x u (mem_sup_left hu)
  refine ⟨J, ⟨hm, ?_⟩, ?_, hu⟩
  · intro x hx
    have hmem : J x - x ∈ V ⊓ Uᗮ := by
      refine ⟨V.sub_mem (hm x) hx, (U.mem_orthogonal' _).mpr fun u hU ↦ ?_⟩
      rw [inner_sub_left, hu x u hU, sub_self]
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
    rw [inner_sub_left, he x _ (mem_sup_right hmem), sub_self]
  · rw [inv_inv] at hn
    apply ContinuousLinearMap.opNorm_le_bound _ hc.le
    intro x
    rw [ContinuousLinearMap.comp_apply, subtypeL_apply, norm_coe]
    exact (P.le_opNorm x).trans (by gcongr)

end Submodule
