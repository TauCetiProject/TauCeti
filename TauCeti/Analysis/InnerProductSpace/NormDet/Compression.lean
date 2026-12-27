/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Analysis.InnerProductSpace.Compression
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The Jacobian `normDet` and compressions to a range

For a map `u : U →L[𝕜] V` from a finite-dimensional inner product space into a Hilbert space and
an operator `T` on `V`, the compression `u† T u` of `T` along `u` and the compression of `T` to
the subspace `range u` have determinants related by the square of the Jacobian of `u`
(`ContinuousLinearMap.normDet_sq_mul_det_compression_range`):
`u.normDet ^ 2 * det (T compressed to range u) = det (u† T u)`.

For injective `u`, the map `u` factors as the inclusion of `range u` after the bijection
`u.rangeRestrict`, so compressing along `u` is compressing to `range u` and then along
`u.rangeRestrict` (`ContinuousLinearMap.compression_comp`). The determinant of the second step
splits off `det (u† u) = u.normDet ^ 2`, by `ContinuousLinearMap.det_compression_of_bijective`.
If `u` has a kernel, both sides vanish.

For linear maps `Θ : Y → V`, `G : F → V` and `Θ° : Y → F` of finite-dimensional spaces with
`c G* Θ = Θ°`, `c ≠ 0`, the operator `N G G*` pairs on the range of `Θ` as
`N |c|⁻² ⟨Θ° y', Θ° y⟩` (`LinearMap.inner_smul_comp_adjoint_apply_of_smul_adjoint_comp_eq`), so
`normDet (Θ) ^ 2` times the determinant of its compression to `range Θ` is
`(N |c|⁻²)^(dim Y) det (Θ°* Θ°)`
(`LinearMap.normDet_sq_mul_det_orthogonalCompression_of_smul_adjoint_comp_eq`).

## References

* The injective case is adapted from `New.Data.normDet_sq_mul_det_compression` in the file
  `src/New/OneLift/LiftVolumeHeight.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `aeeb0836a9` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean). The source is finite-dimensional and
  complex; here the scalars are `RCLike`, the ambient space is any Hilbert space, and `u` need
  not be injective.
* The two `LinearMap` results are adapted from `New.Data.inner_goodLift_comparisonOp` and
  `New.Data.IsComparisonOperator.exists_normDet_sq_mul_det_eq` in the same file of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`. There `Θ` is
  a theta lift, `G` a gluing map and the comparison operator a structure; here they are arbitrary
  maps.
* The statement and the singular case are adapted from
  [Tau Ceti PR #49025](https://github.com/TauCetiProject/TauCeti/pull/49025) by joethegrapedev.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 U V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [FiniteDimensional 𝕜 U]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

omit [FiniteDimensional 𝕜 U] in
/-- **Compressing along a bijection.** For a bijective `r`, the determinant of the compression
`r† S r` is the Gram determinant `det (r† r)` times the determinant of `S`. -/
theorem det_compression_of_bijective [CompleteSpace U] (S : V →L[𝕜] V) (r : U →L[𝕜] V)
    (hr : Function.Bijective r) :
    (S.compression r).det = (adjoint r ∘L r).det * S.det := by
  let e : U ≃ₗ[𝕜] V := .ofBijective r hr
  have he (y : U) : e y = r y := LinearEquiv.ofBijective_apply _ y
  have hconj : (S.compression r : U →ₗ[𝕜] U) =
      (adjoint r ∘L r : U →ₗ[𝕜] U) ∘ₗ
        (e.symm.toLinearMap ∘ₗ (S : _ →ₗ[𝕜] _) ∘ₗ e.toLinearMap) := by
    refine LinearMap.ext fun y ↦ ?_
    simp only [coe_coe, compression_apply, LinearMap.comp_apply, comp_apply,
      LinearEquiv.coe_toLinearMap, ← he, LinearEquiv.apply_symm_apply]
  have hS := LinearMap.det_conj (S : _ →ₗ[𝕜] _) e.symm
  rw [LinearEquiv.symm_symm] at hS
  rw [det, det, det, hconj, LinearMap.det_comp, hS]

/-- **Compressing to the range.** Multiplying the determinant of the compression of `T` to
`range u` by the squared Jacobian `u.normDet ^ 2` gives the determinant of the compression
`u† T u` of `T` along `u`. The ambient space may be infinite-dimensional, and for a non-injective
`u` both sides vanish. -/
theorem normDet_sq_mul_det_compression_range (T : V →L[𝕜] V) (u : U →L[𝕜] V) :
    haveI : CompleteSpace U := FiniteDimensional.completeSpace 𝕜 U
    haveI : CompleteSpace u.range := FiniteDimensional.completeSpace 𝕜 u.range
    ((u.normDet ^ 2 : ℝ) : 𝕜) * (T.compression u.range.subtypeL).det =
      (T.compression u).det := by
  have : CompleteSpace U := FiniteDimensional.completeSpace 𝕜 U
  have : CompleteSpace u.range := FiniteDimensional.completeSpace 𝕜 u.range
  by_cases hu : Function.Injective u
  · -- `u` is the inclusion of its range after the bijection `r = u.rangeRestrict`.
    set r := u.rangeRestrict
    have hr : Function.Bijective r :=
      ⟨(LinearMap.injective_rangeRestrict_iff _).mpr hu, u.surjective_rangeRestrict⟩
    -- `u` factors through its range, so `compression_comp` passes through the range.
    have hfac : u.range.subtypeL ∘L r = u :=
      subtypeL_comp_codRestrict u _ (LinearMap.mem_range_self _)
    set S := T.compression u.range.subtypeL
    have hT : T.compression u = S.compression r := by
      rw [← T.compression_comp, hfac]
    have hgram : adjoint u ∘L u = adjoint r ∘L r := by
      conv_lhs => rw [← hfac]
      rw [adjoint_comp, comp_assoc, ← Submodule.subtypeₗᵢ_toContinuousLinearMap,
        LinearIsometry.adjoint_comp_self_comp]
    rw [u.normDet_sq, hgram, hT, S.det_compression_of_bijective r hr]
  · -- A kernel vector of `u` is a kernel vector of `u† T u`.
    have hdet : (T.compression u).det = 0 := by
      rw [det, LinearMap.det_eq_zero_iff_ker_ne_bot]
      refine fun h ↦ hu fun x y hxy ↦ LinearMap.ker_eq_bot.mp h ?_
      simp only [coe_coe, compression_apply, hxy]
    have hnorm : u.normDet = 0 :=
      LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr fun h ↦ hu (LinearMap.ker_eq_bot.mp h)
    simp [hdet, hnorm]

/-- If the pullback pairing of `T` along `u` is the pairing of a scalar multiple of `S`, the
range-compression determinant times the squared Jacobian of `u` is `det S` times that scalar
to the dimension of the domain.

This is the determinant step of
[`New.Data.IsComparisonOperator.exists_normDet_sq_mul_det_eq`][comparison] in the RH formalization.

[comparison]: https://github.com/leanprover-community/riemann-hypothesis/blob/aeeb0836a93e06a2641d55f346b9cc43c66b1f58/src/New/OneLift/LiftVolumeHeight.lean#L613-L630 -/
theorem normDet_sq_mul_det_compression_range_of_inner_eq_smul
    (T : V →L[𝕜] V) (u : U →L[𝕜] V) (S : U →L[𝕜] U) (c : 𝕜)
    (h : ∀ x y : U, ⟪u x, T (u y)⟫_𝕜 = c * ⟪x, S y⟫_𝕜) :
    haveI : CompleteSpace U := FiniteDimensional.completeSpace 𝕜 U
    haveI : CompleteSpace u.range := FiniteDimensional.completeSpace 𝕜 u.range
    ((u.normDet ^ 2 : ℝ) : 𝕜) * (T.compression u.range.subtypeL).det =
      c ^ Module.finrank 𝕜 U * S.det := by
  have : CompleteSpace U := FiniteDimensional.completeSpace 𝕜 U
  have : CompleteSpace u.range := FiniteDimensional.completeSpace 𝕜 u.range
  have hcomp : T.compression u = c • S := by
    ext y
    apply ext_inner_left 𝕜
    intro x
    rw [T.inner_compression_apply u, smul_apply, inner_smul_right]
    exact h x y
  rw [T.normDet_sq_mul_det_compression_range u, hcomp, ContinuousLinearMap.det_smul]

end ContinuousLinearMap

namespace LinearMap

open Module

variable {𝕜 Y F V : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
  [FiniteDimensional 𝕜 Y] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

omit [FiniteDimensional 𝕜 Y] in
/-- **Comparison through a gluing map.** If `c G* Θ = Θ°` with `c ≠ 0`, then
`⟨Θ y', N G G* Θ y⟩ = N |c|⁻² ⟨Θ° y', Θ° y⟩`. -/
theorem inner_smul_comp_adjoint_apply_of_smul_adjoint_comp_eq (Θ : Y →ₗ[𝕜] V) (G : F →ₗ[𝕜] V)
    (Θ₀ : Y →ₗ[𝕜] F) {c : 𝕜} (hc : c ≠ 0) (h : c • G.adjoint ∘ₗ Θ = Θ₀) (N : 𝕜) (y' y : Y) :
    ⟪Θ y', (N • G ∘ₗ G.adjoint) (Θ y)⟫_𝕜 = N / (‖c‖ ^ 2 : ℝ) * ⟪Θ₀ y', Θ₀ y⟫_𝕜 := by
  have hG (z : Y) : G.adjoint (Θ z) = c⁻¹ • Θ₀ z := by
    rw [← h, LinearMap.smul_apply, LinearMap.comp_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hc' : ((‖c‖ ^ 2 : ℝ) : 𝕜) = (starRingEnd 𝕜) c * c := by
    simpa [RCLike.ofReal_pow] using (RCLike.conj_mul c).symm
  rw [LinearMap.smul_apply, LinearMap.comp_apply, inner_smul_right, ← adjoint_inner_left, hG,
    hG, inner_smul_left, inner_smul_right, hc', map_inv₀]
  field_simp

/-- **The Gram determinant times the compressed comparison operator.** If `c G* Θ = Θ°` with
`c ≠ 0`, then `normDet (Θ) ^ 2 · det (pr N G G*) = (N |c|⁻²)^d det (Θ°* Θ°)`, with `pr` the
compression to the range of `Θ` and `d = dim Y`. -/
theorem normDet_sq_mul_det_orthogonalCompression_of_smul_adjoint_comp_eq (Θ : Y →ₗ[𝕜] V)
    (G : F →ₗ[𝕜] V) (Θ₀ : Y →ₗ[𝕜] F) {c : 𝕜} (hc : c ≠ 0) (h : c • G.adjoint ∘ₗ Θ = Θ₀)
    (N : 𝕜) :
    ((Θ.normDet ^ 2 : ℝ) : 𝕜) * ((range Θ).orthogonalCompression (N • G ∘ₗ G.adjoint)).det =
      (N / (‖c‖ ^ 2 : ℝ)) ^ finrank 𝕜 Y * (Θ₀.adjoint ∘ₗ Θ₀).det := by
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  have : CompleteSpace (range Θ) := FiniteDimensional.completeSpace 𝕜 _
  have key := ContinuousLinearMap.normDet_sq_mul_det_compression_range_of_inner_eq_smul
    (N • G ∘ₗ G.adjoint).toContinuousLinearMap Θ.toContinuousLinearMap
    (Θ₀.adjoint ∘ₗ Θ₀).toContinuousLinearMap (N / (‖c‖ ^ 2 : ℝ)) fun x y ↦ by
      simpa [adjoint_inner_right] using
        inner_smul_comp_adjoint_apply_of_smul_adjoint_comp_eq Θ G Θ₀ hc h N x y
  have e := (range Θ).orthogonalCompression_eq_compression
    (N • G ∘ₗ G.adjoint).toContinuousLinearMap
  rw [coe_toContinuousLinearMap] at e
  rw [e]
  exact key

end LinearMap
