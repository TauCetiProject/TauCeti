/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic

/-!
# Interpolation of a compatible couple with rescaled endpoints

For a compatible couple `(X₀, X₁)` and nonzero scalars `a`, `b`, the couple `(a X₀, b X₁)`
(`TauCeti.CompatibleCouple.rescale`, defined with its sum-space identification
`CompatibleCouple.rescaleSumEquiv` in `TauCeti.Analysis.Normed.Interpolation.CompatibleCouple`)
has the same endpoint spaces and the same ambient space, but endpoint norms multiplied by `‖a‖`
and `‖b‖`. Its `K`-functional satisfies `K_{(a X₀, b X₁)}(t, u) = ‖a‖ K_{(X₀, X₁)}(t ‖b‖ / ‖a‖, u)`
for `t ≥ 0` (`CompatibleCouple.kFunctional_rescale`). This file shows that both interpolation
methods are homogeneous of the expected degrees in `(a, b)`:

* the complex and the real interpolation norms are multiplied by `‖a‖ ^ (1 - θ) * ‖b‖ ^ θ`
  (`CompatibleCouple.ComplexMethodSpace.norm_rescaleEquiv`,
  `CompatibleCouple.kMethodENorm_rescale`, `CompatibleCouple.KMethodSpace.norm_rescaleEquiv`).

For the couple `(X, X)` the complex method returns the norm of `X`, so the norm of `[X, b X]_θ`
is `‖b‖ ^ θ` times the norm of `X` (`CompatibleCouple.ComplexMethodSpace.norm_rescale_refl`).
Doubling the norm of the second endpoint thus multiplies the interpolation norm by `2 ^ θ`, the
exponent being the weight `θ` of the second endpoint; the real method has the same factor in front
of `c_{θ,q}` (`CompatibleCouple.kMethodENorm_rescale_refl`).

The two bounds come from exact interpolation (`ComplexMethodSpace.norm_map_le`,
`CompatibleCouple.kMethodENorm_map_le`), applied to multiplication by `a`, `b` and to
multiplication by their inverses.

## Main definitions

* `TauCeti.CompatibleCouple.ComplexMethodSpace.rescaleEquiv`,
  `TauCeti.CompatibleCouple.KMethodSpace.rescaleEquiv`: the induced identifications of the
  interpolation spaces.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §3.1 (the `K`-functional) and §4.1 (the complex method).
-/

public noncomputable section

open Set
open scoped ENNReal

namespace TauCeti

namespace CompatibleCouple

section Rescale

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {a b : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0)

/-! ### The real method -/

/-- The real interpolation norm of `(a X₀, b X₁)` is `‖a‖ ^ (1 - θ) * ‖b‖ ^ θ` times that of
`(X₀, X₁)`. -/
theorem kMethodENorm_rescale (θ : ℝ) (q : ℝ≥0∞) (u : C.SumSpace) :
    (C.rescale ha hb).kMethodENorm θ q (C.rescaleSumEquiv ha hb u) =
      ENNReal.ofReal (‖a‖ ^ (1 - θ) * ‖b‖ ^ θ) * C.kMethodENorm θ q u := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have h₁ := kMethodENorm_map_le (θ := θ) (q := q) (D := C.rescale ha hb)
    (C.rescaleSumEquiv ha hb : C.SumSpace →+ _)
    (C.rescaleSumEquiv_fstToSum ha hb) (C.rescaleSumEquiv_sndToSum ha hb) ha' hb'
    (fun x => (norm_smul a x).le) (fun x => (norm_smul b x).le) u
  rw [AddMonoidHom.coe_ofClass] at h₁
  refine le_antisymm h₁ ?_
  have h := kMethodENorm_map_le (θ := θ) (q := q) (D := C)
    ((C.rescaleSumEquiv ha hb).symm : (C.rescale ha hb).SumSpace →+ _)
    (C.rescaleSumEquiv_symm_fstToSum ha hb) (C.rescaleSumEquiv_symm_sndToSum ha hb)
    (inv_pos.2 ha') (inv_pos.2 hb') (fun x => by rw [norm_smul, norm_inv])
    (fun x => by rw [norm_smul, norm_inv]) (C.rescaleSumEquiv ha hb u)
  rw [AddMonoidHom.coe_ofClass, ContinuousLinearEquiv.symm_apply_apply, Real.inv_rpow ha'.le,
    Real.inv_rpow hb'.le, ← mul_inv] at h
  have hA : 0 < ‖a‖ ^ (1 - θ) * ‖b‖ ^ θ := by positivity
  calc ENNReal.ofReal (‖a‖ ^ (1 - θ) * ‖b‖ ^ θ) * C.kMethodENorm θ q u
      ≤ ENNReal.ofReal (‖a‖ ^ (1 - θ) * ‖b‖ ^ θ) *
          (ENNReal.ofReal (‖a‖ ^ (1 - θ) * ‖b‖ ^ θ)⁻¹ *
            (C.rescale ha hb).kMethodENorm θ q (C.rescaleSumEquiv ha hb u)) := by gcongr
    _ = (C.rescale ha hb).kMethodENorm θ q (C.rescaleSumEquiv ha hb u) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hA.le, mul_inv_cancel₀ hA.ne', ENNReal.ofReal_one,
          one_mul]

/-- `u` lies in the real interpolation space of `(X₀, X₁)` exactly when its image lies in that of
`(a X₀, b X₁)`. -/
@[simp]
theorem rescaleSumEquiv_mem_kMethod_iff {θ : ℝ} {q : ℝ≥0∞} {u : C.SumSpace} :
    C.rescaleSumEquiv ha hb u ∈ (C.rescale ha hb).kMethod θ q ↔ u ∈ C.kMethod θ q := by
  have hA : 0 < ‖a‖ ^ (1 - θ) * ‖b‖ ^ θ := by
    have := norm_pos_iff.2 ha
    have := norm_pos_iff.2 hb
    positivity
  simp [mem_kMethod_iff, kMethodENorm_rescale, lt_top_iff_ne_top, ENNReal.mul_eq_top,
    (ENNReal.ofReal_pos.2 hA).ne']

/-- For the couple `(X, X)`, the real interpolation norm of `(a X, b X)` is
`‖a‖ ^ (1 - θ) * ‖b‖ ^ θ * c_{θ,q}` times the norm of `X`. -/
theorem kMethodENorm_rescale_refl {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (θ : ℝ) (q : ℝ≥0∞) (u : ((refl 𝕜 X).rescale ha hb).SumSpace) :
    ((refl 𝕜 X).rescale ha hb).kMethodENorm θ q u =
      ENNReal.ofReal (‖a‖ ^ (1 - θ) * ‖b‖ ^ θ) * kMethodConst θ q *
        ‖((refl 𝕜 X).rescale ha hb).sumSpaceEmbed u‖ₑ := by
  obtain ⟨v, rfl⟩ := ((refl 𝕜 X).rescaleSumEquiv ha hb).surjective u
  rw [kMethodENorm_rescale, kMethodENorm_refl, sumSpaceEmbed_rescaleSumEquiv, mul_assoc]
  simp [← ofReal_norm, norm_refl_sumSpaceEmbed]

end Rescale

/-! ### The induced isomorphisms of the interpolation spaces -/

namespace KMethodSpace

variable {𝕜 X₀ X₁ V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {a b : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0) {θ : ℝ} {q : ℝ≥0∞}
  [Fact (1 ≤ q)]

/-- The isomorphism `(X₀, X₁)_{θ,q} ≃L[𝕜] (a X₀, b X₁)_{θ,q}`, acting as `rescaleSumEquiv` on the
sum spaces. It multiplies norms by `‖a‖ ^ (1 - θ) * ‖b‖ ^ θ` (`norm_rescaleEquiv`). -/
def rescaleEquiv : C.KMethodSpace θ q ≃L[𝕜] (C.rescale ha hb).KMethodSpace θ q :=
  mapEquiv (C.rescaleSumEquiv ha hb).toLinearEquiv
    (e₀ := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha))
    (e₁ := ContinuousLinearEquiv.smulLeft (Units.mk0 b hb))
    (fun x => by simp [Units.smul_mk0]) (fun x => by simp [Units.smul_mk0])

@[simp]
theorem toSumₗ_rescaleEquiv (u : C.KMethodSpace θ q) :
    toSumₗ (rescaleEquiv ha hb u) = C.rescaleSumEquiv ha hb (toSumₗ u) := by
  simp [rescaleEquiv]

@[simp]
theorem toSumₗ_rescaleEquiv_symm (v : (C.rescale ha hb).KMethodSpace θ q) :
    toSumₗ ((rescaleEquiv ha hb).symm v) = (C.rescaleSumEquiv ha hb).symm (toSumₗ v) := by
  simp [rescaleEquiv]

/-- The isomorphism `(X₀, X₁)_{θ,q} ≃L[𝕜] (a X₀, b X₁)_{θ,q}` multiplies norms by
`‖a‖ ^ (1 - θ) * ‖b‖ ^ θ`. -/
theorem norm_rescaleEquiv (u : C.KMethodSpace θ q) :
    ‖rescaleEquiv ha hb u‖ = ‖a‖ ^ (1 - θ) * ‖b‖ ^ θ * ‖u‖ := by
  have hA : 0 ≤ ‖a‖ ^ (1 - θ) * ‖b‖ ^ θ := by positivity
  rw [norm_def, norm_def, toSumₗ_rescaleEquiv, kMethodENorm_rescale, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hA]

end KMethodSpace

namespace ComplexMethodSpace

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)

/-- The inverse of multiplication by the unit `Units.mk0 a ha` is multiplication by `a⁻¹`. -/
private theorem smulLeft_mk0_symm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) : (ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (Units.mk0 a ha)).symm x = a⁻¹ • x :=
  (ContinuousLinearEquiv.symm_apply_eq _).2 (by simp [Units.smul_mk0, ha])

variable (θ : ℝ)

/-- The isomorphism `[X₀, X₁]_θ ≃L[ℂ] [a X₀, b X₁]_θ`, lying over `rescaleSumEquiv`
(`toSum_rescaleEquiv`). It multiplies norms by `‖a‖ ^ (1 - θ) * ‖b‖ ^ θ`
(`norm_rescaleEquiv`). -/
def rescaleEquiv : C.ComplexMethodSpace θ ≃L[ℂ] (C.rescale ha hb).ComplexMethodSpace θ :=
  mapEquiv θ (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha))
    (ContinuousLinearEquiv.smulLeft (Units.mk0 b hb))
    (fun x => by simpa [Units.smul_mk0] using C.rescale_fstToSum_smul_interFst ha hb x)
    (fun y => by
      simpa [smulLeft_mk0_symm_apply ha, smulLeft_mk0_symm_apply hb] using
        C.fstToSum_inv_smul_interFst_rescale ha hb y)

variable {θ}

@[simp]
theorem toSum_rescaleEquiv (u : C.ComplexMethodSpace θ) :
    toSum (rescaleEquiv ha hb θ u) = C.rescaleSumEquiv ha hb (toSum u) := by
  rw [rescaleEquiv, toSum_mapEquiv]
  exact DFunLike.congr_fun (C.sumLift_unique _ _ _
    (f := (C.rescaleSumEquiv ha hb : C.SumSpace →L[ℂ] (C.rescale ha hb).SumSpace))
    (ContinuousLinearMap.ext fun x => by simp [Units.smul_mk0])
    (ContinuousLinearMap.ext fun x => by simp [Units.smul_mk0])).symm (toSum u)

@[simp]
theorem toSum_rescaleEquiv_symm (v : (C.rescale ha hb).ComplexMethodSpace θ) :
    toSum ((rescaleEquiv ha hb θ).symm v) = (C.rescaleSumEquiv ha hb).symm (toSum v) := by
  rw [rescaleEquiv, toSum_mapEquiv_symm]
  exact DFunLike.congr_fun ((C.rescale ha hb).sumLift_unique _ _ _
    (f := ((C.rescaleSumEquiv ha hb).symm : (C.rescale ha hb).SumSpace →L[ℂ] C.SumSpace))
    (ContinuousLinearMap.ext fun x => by simp [smulLeft_mk0_symm_apply ha])
    (ContinuousLinearMap.ext fun x => by simp [smulLeft_mk0_symm_apply hb])).symm (toSum v)

/-- The isomorphism `[X₀, X₁]_θ ≃L[ℂ] [a X₀, b X₁]_θ` multiplies norms by
`‖a‖ ^ (1 - θ) * ‖b‖ ^ θ`. -/
theorem norm_rescaleEquiv (u : C.ComplexMethodSpace θ) :
    ‖rescaleEquiv ha hb θ u‖ = ‖a‖ ^ (1 - θ) * ‖b‖ ^ θ * ‖u‖ := by
  by_cases hθ : θ ∈ Icc 0 1
  swap
  · simp [eq_zero_of_notMem hθ u]
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hA : 0 < ‖a‖ ^ (1 - θ) * ‖b‖ ^ θ := by positivity
  refine le_antisymm ?_ ?_
  · rw [rescaleEquiv, mapEquiv_apply]
    exact norm_map_le _ _ _ hθ ha'.le hb'.le (fun x => by simp [Units.smul_mk0, norm_smul])
      (fun x => by simp [Units.smul_mk0, norm_smul]) u
  have h : ‖u‖ ≤ (‖a‖ ^ (1 - θ) * ‖b‖ ^ θ)⁻¹ * ‖rescaleEquiv ha hb θ u‖ := by
    conv_lhs => rw [← (rescaleEquiv ha hb θ).symm_apply_apply u]
    rw [rescaleEquiv, mapEquiv_symm_apply, mul_inv, ← Real.inv_rpow ha'.le,
      ← Real.inv_rpow hb'.le]
    -- the inverses of the multiplications by `a` and `b` multiply norms by `‖a‖⁻¹` and `‖b‖⁻¹`
    exact norm_map_le _ _ _ hθ (inv_pos.2 ha').le (inv_pos.2 hb').le
      (fun x => by simp [smulLeft_mk0_symm_apply ha, norm_smul])
      (fun x => by simp [smulLeft_mk0_symm_apply hb, norm_smul]) _
  calc ‖a‖ ^ (1 - θ) * ‖b‖ ^ θ * ‖u‖
      ≤ ‖a‖ ^ (1 - θ) * ‖b‖ ^ θ *
          ((‖a‖ ^ (1 - θ) * ‖b‖ ^ θ)⁻¹ * ‖rescaleEquiv ha hb θ u‖) := by gcongr
    _ = ‖rescaleEquiv ha hb θ u‖ := by rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]

/-- For the couple `(X, X)`, the norm of `[a X, b X]_θ` is `‖a‖ ^ (1 - θ) * ‖b‖ ^ θ` times the norm
of `X`. In particular `[X, 2 X]_θ` is `X` with norm multiplied by `2 ^ θ`. -/
theorem norm_rescale_refl {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : ((refl ℂ X).rescale ha hb).ComplexMethodSpace θ) :
    ‖u‖ = ‖a‖ ^ (1 - θ) * ‖b‖ ^ θ * ‖((refl ℂ X).rescale ha hb).sumSpaceEmbed (toSum u)‖ := by
  obtain ⟨v, rfl⟩ := (rescaleEquiv ha hb θ).surjective u
  rw [norm_rescaleEquiv, toSum_rescaleEquiv, sumSpaceEmbed_rescaleSumEquiv,
    norm_refl_sumSpaceEmbed, norm_refl]

end ComplexMethodSpace

end CompatibleCouple

end TauCeti
