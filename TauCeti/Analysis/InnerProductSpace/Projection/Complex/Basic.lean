/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
public import TauCeti.Analysis.Normed.Operator.ComplexSmulI
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Ring.Idempotent.Pair

/-!
# Complex parts of a real orthogonal projection

Suppose a closed real subspace `K` of a complex inner product space admits a real orthogonal
projection `p`. Its imaginary translate `iK` then has an orthogonal projection `q`, obtained by
conjugating `p` by multiplication by `i`. The complex-linear part
of `p` is `(p + q) / 2` and its conjugate-linear part is `(p - q) / 2`. Thus the two parts give
the bounded operators used in modular theory before any standardness assumptions on `K`.
In a Hilbert space, `p - q` is injective exactly when `K` is standard.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Propositions 2.2 and 3.1.
-/

public section

namespace ClosedSubmodule

open Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (K : ClosedSubmodule ℝ H)

/-- Multiplication by `i` as a real isometry maps the underlying submodule onto that of `iK`. -/
@[simp] theorem map_toSubmodule_smulILinearIsometryEquiv :
    K.toSubmodule.map (smulILinearIsometryEquiv H).toLinearEquiv.toLinearMap =
      K.mulI.toSubmodule := by
  rw [mulI, mapEquiv_apply]
  congr 1
  ext x
  simp [Units.smul_def]

variable [K.toSubmodule.HasOrthogonalProjection]

/-- If a real subspace admits orthogonal projection, so does its imaginary translate. -/
instance instHasOrthogonalProjectionMulI : K.mulI.toSubmodule.HasOrthogonalProjection := by
  rw [← K.map_toSubmodule_smulILinearIsometryEquiv]
  infer_instance

/-- The projection onto `iK` in the simp normal form of `K.mulI.toSubmodule`. -/
instance instHasOrthogonalProjectionMapUnitI :
    (K.toSubmodule.map (scalarSMulCLE H UnitI).toLinearMap).HasOrthogonalProjection :=
  inferInstanceAs K.mulI.toSubmodule.HasOrthogonalProjection

/-- Conjugating the projection onto `K` by multiplication by `i` gives the projection onto `iK`. -/
theorem starProjection_mulI_apply (x : H) :
    K.mulI.toSubmodule.starProjection x = -(I • K.toSubmodule.starProjection (I • x)) := by
  have h := Submodule.starProjection_map_apply (smulILinearIsometryEquiv H) K.toSubmodule x
  rw [smulILinearIsometryEquiv_apply, smulILinearIsometryEquiv_symm_apply, neg_smul, map_neg,
    smul_neg] at h
  simpa only [K.map_toSubmodule_smulILinearIsometryEquiv] using h

/-- The complex-linear part of the real projection is the average of the projections. -/
theorem complexLinearPart_starProjection_apply (x : H) :
    K.toSubmodule.starProjection.complexLinearPart x =
      (2⁻¹ : ℝ) • (K.toSubmodule.starProjection x + K.mulI.toSubmodule.starProjection x) := by
  rw [ContinuousLinearMap.complexLinearPart_apply, starProjection_mulI_apply, sub_eq_add_neg]

/-- If `P` is the complex-linear part of the real projection onto `K`, then
`x - P x` belongs to the symplectic complement of `K` for every `x ∈ K`. -/
theorem sub_complexLinearPart_starProjection_mem_symplComp
    {K : ClosedSubmodule ℝ H} [K.toSubmodule.HasOrthogonalProjection]
    {x : H} (hx : x ∈ K) :
    x - K.toSubmodule.starProjection.complexLinearPart x ∈ K.symplComp := by
  have hp : K.toSubmodule.starProjection x = x :=
    Submodule.starProjection_eq_self_iff.mpr ((mem_toSubmodule_iff _ _).mpr hx)
  have he : x - K.toSubmodule.starProjection.complexLinearPart x =
      (2⁻¹ : ℝ) • (x - K.mulI.toSubmodule.starProjection x) := by
    rw [K.complexLinearPart_starProjection_apply, hp]
    module
  rw [he]
  exact K.symplComp.smul_mem _
    ((K.mulI.mem_orthogonal_toSubmodule_iff _).mp (Submodule.sub_starProjection_mem_orthogonal x))

/-- A complex-linear isometry mapping `K` onto `L` intertwines the complex-linear parts
of the real orthogonal projections, even if its range is a proper subspace. -/
theorem map_complexLinearPart_starProjection_of_image_eq {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {L : ClosedSubmodule ℝ H'} [L.toSubmodule.HasOrthogonalProjection]
    {V : H →ₗᵢ[ℂ] H'} (hm : V '' (K : Set H) = (L : Set H')) (x : H) :
    V (K.toSubmodule.starProjection.complexLinearPart x) =
      L.toSubmodule.starProjection.complexLinearPart (V x) := by
  let T : H →ₗᵢ[ℝ] H' := ⟨V.toLinearMap.restrictScalars ℝ, V.norm_map⟩
  -- Restricting scalars changes the linearity data but preserves the underlying map.
  have hT : ⇑T = ⇑V := rfl
  have hmap : K.toSubmodule.map T.toLinearMap = L.toSubmodule :=
    SetLike.coe_injective hm
  let U := V.toContinuousLinearMap
  have hp : (U.restrictScalars ℝ).comp K.toSubmodule.starProjection =
      L.toSubmodule.starProjection.comp (U.restrictScalars ℝ) := by
    ext y
    have : (K.toSubmodule.map T.toLinearMap).HasOrthogonalProjection := hmap.symm ▸
      (inferInstance : L.toSubmodule.HasOrthogonalProjection)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    simpa only [hmap, hT, U, LinearIsometry.coe_toContinuousLinearMap] using
      T.map_starProjection K.toSubmodule y
  have h := congrArg ContinuousLinearMap.complexLinearPart hp
  rw [ContinuousLinearMap.complexLinearPart_restrictScalars_comp,
    ContinuousLinearMap.complexLinearPart_comp_restrictScalars] at h
  simpa only [U, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] using
    DFunLike.congr_fun h x

/-- For a unitary, matching membership in the two subspaces suffices for transport. -/
theorem map_complexLinearPart_starProjection {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {L : ClosedSubmodule ℝ H'} [L.toSubmodule.HasOrthogonalProjection]
    {V : H ≃ₗᵢ[ℂ] H'} (hm : ∀ x, V x ∈ L ↔ x ∈ K) (x : H) :
    V (K.toSubmodule.starProjection.complexLinearPart x) =
      L.toSubmodule.starProjection.complexLinearPart (V x) := by
  have h : K.toSubmodule.map (V.toLinearEquiv.restrictScalars ℝ).toLinearMap = L.toSubmodule :=
    Submodule.map_equiv_eq_iff.mpr hm
  exact K.map_complexLinearPart_starProjection_of_image_eq (L := L) (V := V.toLinearIsometry)
    (congrArg SetLike.coe h) x

/-- The conjugate-linear part of the real projection is half the difference of the projections. -/
theorem complexAntilinearPart_starProjection_apply (x : H) :
    K.toSubmodule.starProjection.complexAntilinearPart x =
      (2⁻¹ : ℝ) • (K.toSubmodule.starProjection x - K.mulI.toSubmodule.starProjection x) := by
  rw [ContinuousLinearMap.complexAntilinearPart_apply, starProjection_mulI_apply, sub_neg_eq_add]

noncomputable section

open scoped ContinuousLinearMap

/-- The sum of the two real projections onto `K` and `iK`, as a complex-linear operator. -/
def projectionSum : H →L[ℂ] H :=
  (2 : ℝ) • K.toSubmodule.starProjection.complexLinearPart

/-- The difference of the two real projections onto `K` and `iK`, as an antilinear operator. -/
def projectionSub : H →L⋆[ℂ] H :=
  (2 : ℝ) • K.toSubmodule.starProjection.complexAntilinearPart

theorem projectionSum_def :
    K.projectionSum = (2 : ℝ) • K.toSubmodule.starProjection.complexLinearPart :=
  (rfl)

theorem projectionSub_def :
    K.projectionSub = (2 : ℝ) • K.toSubmodule.starProjection.complexAntilinearPart :=
  (rfl)

/-- The complex-linear part of the real projection is half the projection sum. -/
theorem complexLinearPart_starProjection_eq_inv_two_smul :
    K.toSubmodule.starProjection.complexLinearPart = (2 : ℝ)⁻¹ • K.projectionSum := by
  rw [projectionSum_def, inv_smul_smul₀ two_ne_zero]

/-- The reflection `1 - P` of the complex-linear part `P` of the real projection is half of
`2 - R`, for the projection sum `R`. -/
theorem one_sub_complexLinearPart_starProjection_eq :
    1 - K.toSubmodule.starProjection.complexLinearPart = (2 : ℝ)⁻¹ • (2 - K.projectionSum) := by
  rw [complexLinearPart_starProjection_eq_inv_two_smul, smul_sub,
    ← one_add_one_eq_two (R := H →L[ℂ] H), ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

/-- Evaluate the complex-linear sum as a sum of two real projections. -/
@[simp]
theorem projectionSum_apply (x : H) :
    K.projectionSum x = K.toSubmodule.starProjection x + K.mulI.toSubmodule.starProjection x := by
  rw [projectionSum, smul_apply, K.complexLinearPart_starProjection_apply,
    smul_inv_smul₀ two_ne_zero]

/-- Evaluate the antilinear difference as a difference of real projections. -/
@[simp]
theorem projectionSub_apply (x : H) :
    K.projectionSub x = K.toSubmodule.starProjection x - K.mulI.toSubmodule.starProjection x := by
  rw [projectionSub, smul_apply, K.complexAntilinearPart_starProjection_apply,
    smul_inv_smul₀ two_ne_zero]

/-- Pairing with the projection difference gives a symmetric form, conjugate-linear in
each variable. -/
theorem inner_projectionSub_comm (x y : H) :
    inner ℂ x (K.projectionSub y) = inner ℂ y (K.projectionSub x) := by
  have re (v w : H) :
      (inner ℂ v (K.projectionSub w)).re = (inner ℂ w (K.projectionSub v)).re := by
    rw [← inner_real_eq_re_inner, ← inner_real_eq_re_inner, projectionSub_apply,
      projectionSub_apply, real_inner_comm _ v, inner_sub_left, inner_sub_right]
    exact congrArg₂ (· - ·)
      (K.toSubmodule.starProjection_isSymmetric w v)
      (K.mulI.toSubmodule.starProjection_isSymmetric w v)
  refine Complex.ext (re x y) ?_
  simpa [inner_smul_left, inner_smul_right, map_smulₛₗ] using re (Complex.I • x) y

/-- The real projection difference is unchanged on passing to the symplectic complement. -/
theorem starProjection_sub_starProjection_mulI_symplComp :
    K.symplComp.toSubmodule.starProjection - K.symplComp.mulI.toSubmodule.starProjection =
      K.toSubmodule.starProjection - K.mulI.toSubmodule.starProjection := by
  ext x
  simp only [mulI_symplComp, ClosedSubmodule.symplComp, mulI_mulI_eq, toSubmodule_orthogonal_eq,
    Submodule.starProjection_orthogonal_val, sub_apply]
  abel

/-- The antilinear projection difference is invariant under symplectic complementation. -/
@[simp]
theorem projectionSub_symplComp : K.symplComp.projectionSub = K.projectionSub := by
  ext x
  simpa only [projectionSub_apply, sub_apply] using
    DFunLike.congr_fun K.starProjection_sub_starProjection_mulI_symplComp x

/-- Restricting the projection sum to real scalars recovers the sum of real projections. -/
theorem restrictScalars_projectionSum :
    K.projectionSum.restrictScalars ℝ =
      K.toSubmodule.starProjection + K.mulI.toSubmodule.starProjection := by
  ext x
  rw [ContinuousLinearMap.coe_restrictScalars', add_apply, projectionSum_apply]

/-- The reflection of the projection sum is the sum of the complementary projections. -/
theorem restrictScalars_two_sub_projectionSum :
    (2 - K.projectionSum).restrictScalars ℝ =
      K.toSubmoduleᗮ.starProjection + K.mulI.toSubmoduleᗮ.starProjection := by
  ext x
  simp only [ContinuousLinearMap.coe_restrictScalars', sub_apply, ContinuousLinearMap.ofNat_apply,
    two_smul, projectionSum_apply, add_apply, Submodule.starProjection_orthogonal_val,
    add_sub_add_comm]

/-- The complex-linear projection sum is positive. -/
theorem projectionSum_nonneg : 0 ≤ K.projectionSum := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive,
    ← ContinuousLinearMap.isPositive_restrictScalars_iff, restrictScalars_projectionSum,
    ← ContinuousLinearMap.isPositive_toLinearMap_iff, ContinuousLinearMap.toLinearMap_add]
  exact (Submodule.isSymmetricProjection_starProjection _).isPositive.add
    (Submodule.isSymmetricProjection_starProjection _).isPositive

open scoped ComplexOrder in
/-- The complex-linear part of the real orthogonal projection is positive. -/
theorem complexLinearPart_starProjection_nonneg :
    0 ≤ K.toSubmodule.starProjection.complexLinearPart := by
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp K.projectionSum_nonneg).smul_of_nonneg
    (Complex.zero_le_real.mpr (by positivity : (0 : ℝ) ≤ 2⁻¹))
  rw [Complex.coe_smul, ← complexLinearPart_starProjection_eq_inv_two_smul] at hp
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr hp

/-- In a Hilbert space the average of the projections onto `K` and `iK` is self-adjoint. -/
theorem isSelfAdjoint_complexLinearPart_starProjection [CompleteSpace H]
    (K : ClosedSubmodule ℝ H) :
    IsSelfAdjoint K.toSubmodule.starProjection.complexLinearPart :=
  K.complexLinearPart_starProjection_nonneg.isSelfAdjoint

instance instIsStarNormalComplexLinearPartStarProjection [CompleteSpace H]
    (K : ClosedSubmodule ℝ H) :
    IsStarNormal K.toSubmodule.starProjection.complexLinearPart :=
  K.isSelfAdjoint_complexLinearPart_starProjection.isStarNormal

/-- Taking the real orthogonal complement reflects the sum about the identity. -/
@[simp]
theorem projectionSum_orthogonal : Kᗮ.projectionSum = 2 - K.projectionSum := by
  ext x
  rw [← ContinuousLinearMap.coe_restrictScalars' (R := ℝ) (2 - K.projectionSum),
    restrictScalars_two_sub_projectionSum, projectionSum_apply]
  simp only [mulI_orthogonal,
    toSubmodule_orthogonal_eq, add_apply]

/-- Multiplication by `i` exchanges the two projections, preserving their sum. -/
@[simp]
theorem projectionSum_mulI : K.mulI.projectionSum = K.projectionSum := by
  ext x
  simp only [projectionSum_apply, mulI_mulI_eq, add_comm]

/-- Passing to the symplectic complement reflects the average of the projections about `1 / 2`. -/
theorem complexLinearPart_starProjection_symplComp :
    K.symplComp.toSubmodule.starProjection.complexLinearPart =
      1 - K.toSubmodule.starProjection.complexLinearPart := by
  rw [K.symplComp.complexLinearPart_starProjection_eq_inv_two_smul, projectionSum_orthogonal,
    projectionSum_mulI, one_sub_complexLinearPart_starProjection_eq]

/-- The projection sum is at most twice the identity in the operator order. -/
theorem projectionSum_le_two : K.projectionSum ≤ 2 := by
  rw [← sub_nonneg, ← projectionSum_orthogonal]
  exact projectionSum_nonneg Kᗮ

/-- The sum is injective exactly when the projections have trivial common kernel. -/
theorem injective_projectionSum_iff :
    Function.Injective K.projectionSum ↔ Kᗮ ⊓ K.mulIᗮ = ⊥ := by
  rw [← ContinuousLinearMap.coe_restrictScalars' (R := ℝ) K.projectionSum,
    restrictScalars_projectionSum, ← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot,
    Submodule.ker_starProjection_add_starProjection]
  simp only [← toSubmodule_orthogonal_eq, ← toSubmodule_inf, ← toSubmodule_bot, toSubmodule_inj]

/-- In a Hilbert space, injectivity of the projection difference characterizes standardness. -/
theorem injective_starProjection_sub_starProjection_mulI_iff [CompleteSpace H]
    (K : ClosedSubmodule ℝ H) :
    Function.Injective (K.toSubmodule.starProjection - K.mulI.toSubmodule.starProjection) ↔
      K ⊓ K.mulI = ⊥ ∧ K ⊔ K.mulI = ⊤ := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot,
    Submodule.ker_starProjection_sub_starProjection, sup_eq_bot_iff]
  simp only [← toSubmodule_orthogonal_eq, ← toSubmodule_inf, ← toSubmodule_bot,
    toSubmodule_inj, inf_orthogonal]
  rw [← orthogonal_eq_top_iff (K ⊔ K.mulI)ᗮ, orthogonal_orthogonal_eq]

/-- Density of the complex span excludes the eigenvalue zero. -/
theorem injective_projectionSum (hc : K ⊔ K.mulI = ⊤) :
    Function.Injective K.projectionSum := by
  rw [injective_projectionSum_iff, inf_orthogonal, hc, top_orthogonal_eq_bot]

/-- Separation excludes the eigenvalue two. -/
theorem injective_two_sub_projectionSum (hs : K ⊓ K.mulI = ⊥) :
    Function.Injective ⇑(2 - K.projectionSum) := by
  rw [← projectionSum_orthogonal, injective_projectionSum_iff, mulI_orthogonal,
    orthogonal_orthogonal_eq, orthogonal_orthogonal_eq, hs]

/-- For `R` the projection sum, `z (2 - R) + conj(z) R` is injective whenever
`z` lies off the imaginary axis. -/
theorem injective_smul_two_sub_projectionSum_add_star_smul {z : ℂ} (hz : z.re ≠ 0) :
    Function.Injective ⇑(z • (2 - K.projectionSum) + star z • K.projectionSum) := by
  refine (injective_iff_map_eq_zero _).mpr fun v h => ?_
  have him : (inner ℂ v (K.projectionSum v)).im = 0 :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp K.projectionSum_nonneg).isSymmetric
      |>.im_inner_self_apply v
  have hi : (inner ℂ v v).im = 0 := inner_self_im (𝕜 := ℂ) v
  -- The real part of the coefficient is twice the real part of z times the squared norm.
  have e := congrArg (fun w => (inner ℂ v w).re) h
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.ofNat_apply, two_smul,
    inner_add_right, inner_sub_right, inner_smul_right, Complex.add_re, Complex.mul_re,
    Complex.sub_re, Complex.sub_im, Complex.add_im, Complex.star_def, Complex.conj_re, him, hi,
    inner_zero_right, Complex.zero_re] at e
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine Complex.ext ?_ hi
  exact (mul_eq_zero.mp (show z.re * (inner ℂ v v).re = 0 by linarith)).resolve_left hz

/-- The projection sum fixes every vector common to `K` and its symplectic complement. -/
theorem projectionSum_eq_self_of_mem_symplComp {x : H} (hx : x ∈ K) (hy : x ∈ K.symplComp) :
    K.projectionSum x = x := by
  rw [projectionSum_apply, Submodule.starProjection_eq_self_iff.mpr
    ((mem_toSubmodule_iff x _).mpr hx), (Submodule.starProjection_apply_eq_zero_iff
      K.mulI.toSubmodule).mpr ((K.mulI.mem_orthogonal_toSubmodule_iff x).mpr hy), add_zero]

/-- Squaring the antilinear projection difference gives the polynomial `R (2 - R)`. -/
theorem projectionSub_projectionSub_apply (x : H) :
    K.projectionSub (K.projectionSub x) = K.projectionSum ((2 - K.projectionSum) x) := by
  have h := K.toSubmodule.isIdempotentElem_starProjection.sub_sq_eq_add_mul_two_sub
    K.mulI.toSubmodule.isIdempotentElem_starProjection
  simpa only [pow_two, mul_apply_eq_comp, sub_apply, add_apply, ContinuousLinearMap.ofNat_apply,
    two_smul, projectionSub_apply, projectionSum_apply] using DFunLike.congr_fun h x

/-- The projection difference intertwines the sum `R` with `2 - R`. -/
theorem projectionSub_projectionSum_apply (x : H) :
    K.projectionSub (K.projectionSum x) = (2 - K.projectionSum) (K.projectionSub x) := by
  have h := K.toSubmodule.isIdempotentElem_starProjection.sub_mul_add_eq_two_sub_mul
    K.mulI.toSubmodule.isIdempotentElem_starProjection
  simpa only [mul_apply_eq_comp, sub_apply, add_apply, ContinuousLinearMap.ofNat_apply,
    two_smul, projectionSub_apply, projectionSum_apply] using DFunLike.congr_fun h x

end

end ClosedSubmodule
