/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic

/-!
# Rescaling the endpoints of a compatible couple

For a compatible couple `(X₀, X₁)` and nonzero scalars `a`, `b`, the couple `(a X₀, b X₁)`
(`TauCeti.CompatibleCouple.rescale`) has the same endpoint spaces and the same ambient space,
but endpoint norms multiplied by `‖a‖` and `‖b‖`: the element `C.embed₀ x` of the ambient space
is `(C.rescale ha hb).embed₀ (a • x)`, of norm `‖a‖ ‖x‖`, and likewise for `X₁`. The two couples
have the same sum space inside the ambient space (`CompatibleCouple.rescaleSumEquiv`), and both
interpolation methods are homogeneous of the expected degrees in `(a, b)`:

* the `K`-functional satisfies `K_{(a X₀, b X₁)}(t, u) = ‖a‖ K_{(X₀, X₁)}(t ‖b‖ / ‖a‖, u)`
  (`CompatibleCouple.kFunctional_rescale`);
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

* `TauCeti.CompatibleCouple.rescale`: the couple `(a X₀, b X₁)`.
* `TauCeti.CompatibleCouple.rescaleSumEquiv`: the identification of the sum spaces, sending
  `x₀ + x₁` to `a x₀ + b x₁` and inducing the identity on the ambient space.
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
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {a b : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0)

/-- The couple `(a X₀, b X₁)` for nonzero scalars `a`, `b`: the endpoints are `X₀` and `X₁`,
embedded by `x ↦ C.embed₀ (a⁻¹ • x)` and `x ↦ C.embed₁ (b⁻¹ • x)`. An element `C.embed₀ x` of the
ambient space is thus `(C.rescale ha hb).embed₀ (a • x)`, of norm `‖a‖ ‖x‖`: the first endpoint
norm is multiplied by `‖a‖`, and the second by `‖b‖`. -/
def rescale : CompatibleCouple 𝕜 X₀ X₁ V where
  embed₀ := C.embed₀.comp (a⁻¹ • ContinuousLinearMap.id 𝕜 X₀)
  embed₁ := C.embed₁.comp (b⁻¹ • ContinuousLinearMap.id 𝕜 X₁)
  embed₀_injective := C.embed₀_injective.comp (smul_right_injective X₀ (inv_ne_zero ha))
  embed₁_injective := C.embed₁_injective.comp (smul_right_injective X₁ (inv_ne_zero hb))

@[simp]
theorem rescale_embed₀_apply (x : X₀) : (C.rescale ha hb).embed₀ x = C.embed₀ (a⁻¹ • x) :=
  (rfl)

@[simp]
theorem rescale_embed₁_apply (x : X₁) : (C.rescale ha hb).embed₁ x = C.embed₁ (b⁻¹ • x) :=
  (rfl)

/-- Rescaling by `1` and `1` does not change the couple. -/
@[simp]
theorem rescale_one : C.rescale one_ne_zero one_ne_zero = C := by
  ext <;> simp

section Sum

variable [ContinuousAdd V]

/-- An element `(x₀, x₁)` of the intersection of `(X₀, X₁)` gives the element `(a x₀, b x₁)` of
the intersection of `(a X₀, b X₁)`. -/
theorem rescale_fstToSum_smul_interFst (x : C.inter) :
    (C.rescale ha hb).fstToSum (a • C.interFst x) =
      (C.rescale ha hb).sndToSum (b • C.interSnd x) :=
  (C.rescale ha hb).sumSpace_ext (by simpa [ha, hb] using C.embed₀_interFst x)

/-- An element `(y₀, y₁)` of the intersection of `(a X₀, b X₁)` gives the element
`(a⁻¹ y₀, b⁻¹ y₁)` of the intersection of `(X₀, X₁)`. -/
theorem fstToSum_inv_smul_interFst_rescale (y : (C.rescale ha hb).inter) :
    C.fstToSum (a⁻¹ • (C.rescale ha hb).interFst y) =
      C.sndToSum (b⁻¹ • (C.rescale ha hb).interSnd y) :=
  C.sumSpace_ext (by simpa using (C.rescale ha hb).embed₀_interFst y)

/-- The map `x₀ + x₁ ↦ a x₀ + b x₁` from the sum space of `(X₀, X₁)` to that of `(a X₀, b X₁)`. -/
private def rescaleSumMap : C.SumSpace →L[𝕜] (C.rescale ha hb).SumSpace :=
  C.sumLift ((C.rescale ha hb).fstToSum.comp (a • ContinuousLinearMap.id 𝕜 X₀))
    ((C.rescale ha hb).sndToSum.comp (b • ContinuousLinearMap.id 𝕜 X₁))
    (C.rescale_fstToSum_smul_interFst ha hb)

/-- The map `y₀ + y₁ ↦ a⁻¹ y₀ + b⁻¹ y₁` from the sum space of `(a X₀, b X₁)` to that of
`(X₀, X₁)`. -/
private def rescaleSumMapInv : (C.rescale ha hb).SumSpace →L[𝕜] C.SumSpace :=
  (C.rescale ha hb).sumLift (C.fstToSum.comp (a⁻¹ • ContinuousLinearMap.id 𝕜 X₀))
    (C.sndToSum.comp (b⁻¹ • ContinuousLinearMap.id 𝕜 X₁))
    (C.fstToSum_inv_smul_interFst_rescale ha hb)

private theorem sumSpaceEmbed_rescaleSumMap (u : C.SumSpace) :
    (C.rescale ha hb).sumSpaceEmbed (C.rescaleSumMap ha hb u) = C.sumSpaceEmbed u := by
  obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u
  simp [rescaleSumMap, ha, hb]

private theorem sumSpaceEmbed_rescaleSumMapInv (v : (C.rescale ha hb).SumSpace) :
    C.sumSpaceEmbed (C.rescaleSumMapInv ha hb v) = (C.rescale ha hb).sumSpaceEmbed v := by
  obtain ⟨y₀, y₁, rfl⟩ := (C.rescale ha hb).exists_fstToSum_add_sndToSum_eq v
  simp [rescaleSumMapInv]

/-- The sum spaces of `(X₀, X₁)` and `(a X₀, b X₁)` are the same subspace of the ambient space
(`sumSpaceEmbed_rescaleSumEquiv`); in terms of the endpoints, this identification sends
`x₀ + x₁` to `a x₀ + b x₁` (`rescaleSumEquiv_fstToSum`, `rescaleSumEquiv_sndToSum`). -/
def rescaleSumEquiv : C.SumSpace ≃L[𝕜] (C.rescale ha hb).SumSpace :=
  ContinuousLinearEquiv.ofContinuousLinearMap (C.rescaleSumMap ha hb) (C.rescaleSumMapInv ha hb)
    (ContinuousLinearMap.ext fun v => (C.rescale ha hb).sumSpace_ext <| by
      simp [sumSpaceEmbed_rescaleSumMap, sumSpaceEmbed_rescaleSumMapInv])
    (ContinuousLinearMap.ext fun u => C.sumSpace_ext <| by
      simp [sumSpaceEmbed_rescaleSumMap, sumSpaceEmbed_rescaleSumMapInv])

@[simp]
theorem sumSpaceEmbed_rescaleSumEquiv (u : C.SumSpace) :
    (C.rescale ha hb).sumSpaceEmbed (C.rescaleSumEquiv ha hb u) = C.sumSpaceEmbed u :=
  C.sumSpaceEmbed_rescaleSumMap ha hb u

@[simp]
theorem sumSpaceEmbed_rescaleSumEquiv_symm (v : (C.rescale ha hb).SumSpace) :
    C.sumSpaceEmbed ((C.rescaleSumEquiv ha hb).symm v) = (C.rescale ha hb).sumSpaceEmbed v :=
  C.sumSpaceEmbed_rescaleSumMapInv ha hb v

@[simp]
theorem rescaleSumEquiv_fstToSum (x : X₀) :
    C.rescaleSumEquiv ha hb (C.fstToSum x) = (C.rescale ha hb).fstToSum (a • x) :=
  (C.rescale ha hb).sumSpace_ext (by simp [ha])

@[simp]
theorem rescaleSumEquiv_sndToSum (x : X₁) :
    C.rescaleSumEquiv ha hb (C.sndToSum x) = (C.rescale ha hb).sndToSum (b • x) :=
  (C.rescale ha hb).sumSpace_ext (by simp [hb])

@[simp]
theorem rescaleSumEquiv_symm_fstToSum (x : X₀) :
    (C.rescaleSumEquiv ha hb).symm ((C.rescale ha hb).fstToSum x) = C.fstToSum (a⁻¹ • x) :=
  C.sumSpace_ext (by simp)

@[simp]
theorem rescaleSumEquiv_symm_sndToSum (x : X₁) :
    (C.rescaleSumEquiv ha hb).symm ((C.rescale ha hb).sndToSum x) = C.sndToSum (b⁻¹ • x) :=
  C.sumSpace_ext (by simp)

/-! ### The `K`-functional and the real method -/

/-- The `K`-functional of `(a X₀, b X₁)` is `K(t, u) = ‖a‖ K_{(X₀, X₁)}(t ‖b‖ / ‖a‖, u)`. -/
theorem kFunctional_rescale {t : ℝ} (ht : 0 ≤ t) (u : C.SumSpace) :
    (C.rescale ha hb).kFunctional t (C.rescaleSumEquiv ha hb u) =
      ‖a‖ * C.kFunctional (t * ‖b‖ / ‖a‖) u := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h₁ := kFunctional_map_le (D := C.rescale ha hb) (C.rescaleSumEquiv ha hb : C.SumSpace →+ _)
    (C.rescaleSumEquiv_fstToSum ha hb) (C.rescaleSumEquiv_sndToSum ha hb) ha'
    (fun x => (norm_smul a x).le) (fun x => (norm_smul b x).le) ht u
  rw [AddMonoidHom.coe_ofClass] at h₁
  refine le_antisymm h₁ ?_
  have h := kFunctional_map_le (D := C)
    ((C.rescaleSumEquiv ha hb).symm : (C.rescale ha hb).SumSpace →+ _)
    (C.rescaleSumEquiv_symm_fstToSum ha hb) (C.rescaleSumEquiv_symm_sndToSum ha hb)
    (inv_pos.2 ha') (fun x => by rw [norm_smul, norm_inv])
    (fun x => by rw [norm_smul, norm_inv]) (by positivity : 0 ≤ t * ‖b‖ / ‖a‖)
    (C.rescaleSumEquiv ha hb u)
  have ht' : t * ‖b‖ / ‖a‖ * ‖b‖⁻¹ / ‖a‖⁻¹ = t := by
    field_simp [norm_ne_zero_iff.2 hb]
  rw [AddMonoidHom.coe_ofClass, ContinuousLinearEquiv.symm_apply_apply, ht'] at h
  calc ‖a‖ * C.kFunctional (t * ‖b‖ / ‖a‖) u
      ≤ ‖a‖ * (‖a‖⁻¹ * (C.rescale ha hb).kFunctional t (C.rescaleSumEquiv ha hb u)) := by gcongr
    _ = (C.rescale ha hb).kFunctional t (C.rescaleSumEquiv ha hb u) := by
        rw [← mul_assoc, mul_inv_cancel₀ ha'.ne', one_mul]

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
  rw [kMethodENorm_rescale, kMethodENorm_refl, sumSpaceEmbed_rescaleSumEquiv, mul_assoc,
    ← eNorm_norm v, ← norm_refl_sumSpaceEmbed, eNorm_norm]

end Sum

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

variable (θ : ℝ)

/-- The isomorphism `[X₀, X₁]_θ ≃L[ℂ] [a X₀, b X₁]_θ`, lying over `rescaleSumEquiv`
(`toSum_rescaleEquiv`). It multiplies norms by `‖a‖ ^ (1 - θ) * ‖b‖ ^ θ`
(`norm_rescaleEquiv`). -/
def rescaleEquiv : C.ComplexMethodSpace θ ≃L[ℂ] (C.rescale ha hb).ComplexMethodSpace θ :=
  mapEquiv θ (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha))
    (ContinuousLinearEquiv.smulLeft (Units.mk0 b hb))
    (fun x => by simpa [Units.smul_mk0] using C.rescale_fstToSum_smul_interFst ha hb x)
    (fun y => (symm_apply_fstToSum (e := (C.rescaleSumEquiv ha hb).toLinearEquiv)
        (fun x => by simp [Units.smul_mk0]) _).symm.trans <|
      (congrArg (C.rescaleSumEquiv ha hb).symm ((C.rescale ha hb).fstToSum_interFst y)).trans
        (symm_apply_sndToSum (e := (C.rescaleSumEquiv ha hb).toLinearEquiv)
          (fun x => by simp [Units.smul_mk0]) _))

variable {θ}

@[simp]
theorem toSum_rescaleEquiv (u : C.ComplexMethodSpace θ) :
    toSum (rescaleEquiv ha hb θ u) = C.rescaleSumEquiv ha hb (toSum u) := by
  rw [rescaleEquiv, toSum_mapEquiv]
  exact DFunLike.congr_fun (C.sumLift_unique _ _ _
    (f := (C.rescaleSumEquiv ha hb : C.SumSpace →L[ℂ] (C.rescale ha hb).SumSpace))
    (ContinuousLinearMap.ext fun x => by simp [Units.smul_mk0])
    (ContinuousLinearMap.ext fun x => by simp [Units.smul_mk0])).symm (toSum u)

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
    refine norm_map_le _ _ _ hθ (inv_pos.2 ha').le (inv_pos.2 hb').le (fun x => ?_) (fun x => ?_) _
    · obtain ⟨x, rfl⟩ := (ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (Units.mk0 a ha)).surjective x
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      simp [Units.smul_mk0, norm_smul, ha]
    · obtain ⟨x, rfl⟩ := (ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (Units.mk0 b hb)).surjective x
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      simp [Units.smul_mk0, norm_smul, hb]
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
