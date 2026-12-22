/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map.Norm
import TauCeti.Analysis.Sobolev.Local.FirstOrder.NormRpow
import TauCeti.Analysis.Sobolev.WeakDeriv.NormRpow

/-!
# Examples: the norm of the differential of a Sobolev map

Checks of `TauCeti.mfderivNorm` and of the `Lᵖ` characterization of Sobolev maps
(`TauCeti.isSobolevMap_iff_memLpLocM_mfderivNorm`).

* The dilation `x ↦ 2 x` of a normed space has `‖Df‖ = 2` for the given norm on both sides
  (`mfderivNorm_dilation`), and `‖Df‖ = 1` when the norm of the source is doubled
  (`mfderivNorm_dilation_two_smul`).
* A line `t ↦ t e` in a normed space, `‖e‖ = 1`, has `‖Df‖ = 1` (`mfderivNorm_line`). The target
  may be infinite-dimensional, as for `t ↦ t e₁` in `ℓ²`.
* The first projection of `ℝ × ℝ` with the norm `max |v₁| |v₂|`, which comes from no inner product,
  has `‖Df‖ = 1` (`mfderivNorm_fst`).
* `t ↦ |t|^{1/2}` on the line has the weak differential norm `1 / (2 |t|^{1/2})`
  (`mfderivNorm_sqrtAbs`), and it is in `W^{1,p}_loc`, `1 ≤ p`, exactly for `p < 2`
  (`isSobolevMap_sqrtAbs_iff`). Hence this norm is locally `Lᵖ` exactly for `p < 2`
  (`memLpLocM_mfderivNorm_sqrtAbs_iff`).
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal Manifold

namespace TauCeti.DifferentialNormCheck

section Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The dilation `x ↦ 2 x` has a differential of norm `2`. -/
theorem mfderivNorm_dilation [Nontrivial E] (x : E) :
    mfderivNorm (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (fun _ ↦ normSeminorm ℝ E)
      (fun _ ↦ normSeminorm ℝ E) (fun y ↦ (2 : ℝ) • y)
      (fun y ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : E ↦ (2 : ℝ) • y) y) x = 2 := by
  have h : fderiv ℝ (fun y : E ↦ (2 : ℝ) • y) x = (2 : ℝ) • ContinuousLinearMap.id ℝ E :=
    ((hasFDerivAt_id x).const_smul (2 : ℝ)).fderiv
  refine (mfderivNorm_modelSpace _ _ x).trans ?_
  rw [mfderiv_eq_fderiv]
  refine (congrArg norm h).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_id]
  norm_num

/-- Doubling the norm of the source makes the dilation `x ↦ 2 x` norm preserving. The doubled norm
is a compatible continuous tangent norm by `TauCeti.isContinuousTangentNorm_const`. -/
theorem mfderivNorm_dilation_two_smul [Nontrivial E] (x : E) :
    mfderivNorm (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (fun _ ↦ (2 : NNReal) • normSeminorm ℝ E)
      (fun _ ↦ normSeminorm ℝ E) (fun y ↦ (2 : ℝ) • y)
      (fun y ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : E ↦ (2 : ℝ) • y) y) x = 1 := by
  refine (mfderivNorm_smul_left (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (ν := fun _ ↦ normSeminorm ℝ E)
    (2 : NNReal) x).trans ?_
  rw [mfderivNorm_dilation, NNReal.coe_ofNat, inv_mul_cancel₀ two_ne_zero]

/-- The line `t ↦ t e` in the direction of a unit vector `e` has a differential of norm `1`. -/
theorem mfderivNorm_line {e : F} (he : ‖e‖ = 1) (t : ℝ) :
    mfderivNorm (I := 𝓘(ℝ)) (J := 𝓘(ℝ, F)) (fun _ ↦ normSeminorm ℝ ℝ)
      (fun _ ↦ normSeminorm ℝ F) (fun s ↦ s • e)
      (fun s ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s : ℝ ↦ s • e) s) t = 1 := by
  have h : fderiv ℝ (fun s : ℝ ↦ s • e) t = (ContinuousLinearMap.id ℝ ℝ).smulRight e :=
    ((hasFDerivAt_id t).smul_const e).fderiv
  refine (mfderivNorm_modelSpace _ _ t).trans ?_
  rw [mfderiv_eq_fderiv]
  refine (congrArg norm h).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, he, one_mul]

/-- The first projection of `ℝ × ℝ`, whose norm is the maximum of the coordinates, has a
differential of norm `1`. -/
theorem mfderivNorm_fst (x : ℝ × ℝ) :
    mfderivNorm (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ)) (fun _ ↦ normSeminorm ℝ (ℝ × ℝ))
      (fun _ ↦ normSeminorm ℝ ℝ) Prod.fst
      (fun y ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (Prod.fst : ℝ × ℝ → ℝ) y) x = 1 := by
  refine (mfderivNorm_modelSpace _ _ x).trans ?_
  rw [mfderiv_eq_fderiv]
  exact (congrArg norm fderiv_fst).trans (ContinuousLinearMap.norm_fst ℝ ℝ ℝ)

end Linear

section Sqrt

/-- The derivative `sign t / (2 |t|^{1/2})` of `t ↦ |t|^{1/2}`, as a linear map; it is `0` at
`0`. -/
noncomputable def sqrtAbsDeriv (t : ℝ) :
    TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ) (‖t‖ ^ (1 / 2 : ℝ)) :=
  -- The tangent spaces of `ℝ` are type synonyms for `ℝ`.
  show ℝ →L[ℝ] ℝ from ((1 / 2 : ℝ) * ‖t‖ ^ ((1 / 2 : ℝ) - 2)) • innerSL ℝ t

/-- `sqrtAbsDeriv` as a family of linear maps `ℝ →L[ℝ] ℝ`. The equation holds by `rfl` because the
tangent spaces of `ℝ` are type synonyms for `ℝ`; the proofs below use it to pass between the
two. -/
theorem sqrtAbsDeriv_eq : (sqrtAbsDeriv : ℝ → ℝ →L[ℝ] ℝ) =
    fun t ↦ ((1 / 2 : ℝ) * ‖t‖ ^ ((1 / 2 : ℝ) - 2)) • innerSL ℝ t := by
  rfl

/-- The classical derivative of `t ↦ |t|^{1/2}` is a weak differential. -/
theorem hasWeakMFDerivMap_sqrtAbs :
    HasWeakMFDerivMap 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ ‖t‖ ^ (1 / 2 : ℝ)) sqrtAbsDeriv :=
  hasWeakMFDerivMap_modelWithCornersSelf_iff.2 <|
    hasWeakMFDerivFun_modelWithCornersSelf_iff.2 <| by
      rw [sqrtAbsDeriv_eq]
      exact hasWeakFDerivOn_norm_rpow (by simp) ⊤

/-- Away from the origin the norm of the weak differential of `t ↦ |t|^{1/2}` is
`1 / (2 |t|^{1/2})`. -/
theorem mfderivNorm_sqrtAbs {t : ℝ} (ht : t ≠ 0) :
    mfderivNorm (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) (fun _ ↦ normSeminorm ℝ ℝ) (fun _ ↦ normSeminorm ℝ ℝ)
      (fun t : ℝ ↦ ‖t‖ ^ (1 / 2 : ℝ)) sqrtAbsDeriv t = 1 / 2 * ‖t‖ ^ (-(1 / 2) : ℝ) := by
  refine (mfderivNorm_modelSpace _ _ t).trans ?_
  have ht' : 0 < ‖t‖ := norm_pos_iff.2 ht
  rw [congrFun sqrtAbsDeriv_eq t, norm_smul, innerSL_apply_norm,
    Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.rpow_add_one ht'.ne']
  norm_num

/-- For `1 ≤ p`, the map `t ↦ |t|^{1/2}` of the line is in `W^{1,p}_loc` exactly for `p < 2`. -/
theorem isSobolevMap_sqrtAbs_iff {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsSobolevMap 𝓘(ℝ) 𝓘(ℝ) p (fun t : ℝ ↦ ‖t‖ ^ (1 / 2 : ℝ)) ↔ p < 2 := by
  have hc : Continuous fun t : ℝ ↦ ‖t‖ ^ (1 / 2 : ℝ) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)
  have key {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ∞) :
      IsSobolevMap 𝓘(ℝ) 𝓘(ℝ) q (fun t : ℝ ↦ ‖t‖ ^ (1 / 2 : ℝ)) ↔ q < 2 := by
    have h := memW1pLoc_norm_rpow_iff (μ := (volume : Measure ℝ)) (Ω := ⊤) (s := 1 / 2) hq1 hq
      (by simp) (by norm_num)
    have hq2 : q < 2 ↔ q.toReal < 2 := by
      rw [← ENNReal.toReal_lt_toReal hq ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
    rw [isSobolevMap_iff_memW1pLocM, memW1pLocM_modelWithCornersSelf_iff, and_iff_right hc, h, hq2,
      Module.finrank_self]
    constructor <;> intro h <;> norm_num at h ⊢ <;> linarith
  rcases eq_or_ne p ∞ with rfl | hp'
  · refine iff_of_false (fun h ↦ ?_) (by simp)
    exact lt_irrefl _ ((key one_le_two ENNReal.ofNat_ne_top).1 (h.mono_exponent le_top))
  · exact key hp hp'

/-- For `1 ≤ p`, the norm of the weak differential of `t ↦ |t|^{1/2}` is locally `Lᵖ` exactly for
`p < 2`. -/
theorem memLpLocM_mfderivNorm_sqrtAbs_iff {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLpLocM 𝓘(ℝ) p (mfderivNorm (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) (fun _ ↦ normSeminorm ℝ ℝ)
      (fun _ ↦ normSeminorm ℝ ℝ) (fun t : ℝ ↦ ‖t‖ ^ (1 / 2 : ℝ)) sqrtAbsDeriv) ↔ p < 2 :=
  (isSobolevMap_iff_memLpLocM_mfderivNorm
    (continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)) hasWeakMFDerivMap_sqrtAbs
    (isContinuousTangentNorm_modelSpace ℝ) (isContinuousTangentNorm_modelSpace ℝ)).symm.trans
    (isSobolevMap_sqrtAbs_iff hp)

end Sqrt

end TauCeti.DifferentialNormCheck
