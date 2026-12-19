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

## References

* The injective case is adapted from `New.Data.normDet_sq_mul_det_compression` in the file
  `src/New/OneLift/LiftVolumeHeight.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `aeeb0836a9` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean). The source is finite-dimensional and
  complex; here the scalars are `RCLike`, the ambient space is any Hilbert space, and `u` need
  not be injective.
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
