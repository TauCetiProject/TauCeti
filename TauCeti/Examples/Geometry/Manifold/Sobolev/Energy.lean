/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.Sobolev.Colocal.Energy.Inhomogeneous
import TauCeti.Examples.Geometry.Manifold.Sobolev.Colocal
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Sobolev.Colocal.Energy.Function
import TauCeti.Topology.LocallyConstant.Sign

/-!
# Examples for the energy classes of measurable maps

* **Constant maps.** A nonzero constant map `ℝⁿ → ℝ`, `n ≠ 0`, is in every homogeneous energy class,
  and for `p < ∞` it is not in the inhomogeneous class with basepoint `0`
  (`TauCeti.Examples.not_memInhomogeneousW1pM_const`).
* **The inverse on the line.** The map `x ↦ x⁻¹` is colocally weakly differentiable, but its
  differential is not locally integrable, so for `1 ≤ p` it is not in the local homogeneous class
  (`TauCeti.Examples.not_memHomogeneousW1pLocM_inv`).
* **A bounded differential does not suffice in the chain rule.** Let `u : ℝ → ℝ ∖ {0}` be
  `u x = x` for `x ≠ 0` and `u 0 = 1` (`TauCeti.Examples.jumpMap`). Its colocal weak differential is
  the identity, so `u` is in every local homogeneous energy class
  (`TauCeti.Examples.memHomogeneousW1pLocM_jumpMap`). The sign function on `ℝ ∖ {0}` is `C¹` with
  differential zero, but its composition with `u` jumps at `0` and is not colocally weakly
  differentiable (`TauCeti.Examples.not_isColocallyWeaklyDifferentiable_sign_comp_jumpMap`).
-/

public section

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Manifold Topology

namespace TauCeti.Examples

/-! ### Constant maps -/

/-- A nonzero constant map from `ℝⁿ`, `n ≠ 0`, to `ℝ` is not in the inhomogeneous energy class with
basepoint `0` and finite exponent, although it is in the homogeneous one
(`TauCeti.memHomogeneousW1pM_const`). -/
theorem not_memInhomogeneousW1pM_const {n : ℕ} [NeZero n] {p : ℝ≥0∞} (hp : p ≠ ∞) {c : ℝ}
    (hc : c ≠ 0) :
    ¬ MemInhomogeneousW1pM 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) p
      (fun _ ↦ normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) (fun _ ↦ normSeminorm ℝ ℝ) 0 volume
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) := by
  intro h
  have h' := memInhomogeneousW1pM_const_iff.1 h
  rw [memLp_const_iff hp] at h'
  simp [hc] at h'

/-! ### The inverse on the line -/

/-- The map `x ↦ x⁻¹` is not in the local homogeneous energy class for `1 ≤ p`: its colocal weak
differential has norm `(x²)⁻¹`, which is not integrable near the origin. -/
theorem not_memHomogeneousW1pLocM_inv {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ¬ MemHomogeneousW1pLocM 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p (fun _ ↦ normSeminorm ℝ ℝ)
      (fun _ ↦ normSeminorm ℝ ℝ) fun x : ℝ ↦ x⁻¹ := by
  intro h
  have h₁ := h.mono_exponent hp
  have hL := memLpLocM_modelWithCornersSelf_iff.1
    (hasColocalWeakMFDeriv_inv.memHomogeneousW1pLocM_iff.1 h₁)
  -- The map is dominated by `1 + ‖Du‖`, so it would be in `W^{1,1}_loc(ℝ)`.
  refine not_memW1pLocM_inv ((memW1pLocM_iff_memInhomogeneousW1pLocM le_rfl
    (isContinuousTangentNorm_modelSpace ℝ) 0).2 (memInhomogeneousW1pLocM_iff.2 ⟨h₁, ?_⟩))
  refine memLpLocM_modelWithCornersSelf_iff.2 ((((memLpLocM_modelWithCornersSelf_iff.1
    (memLpLocM_const (1 : ℝ))).add hL)).of_le
      (measurable_inv.dist measurable_const).aestronglyMeasurable (.of_forall fun x ↦ ?_))
  have hn : mfderivNorm (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (fun _ ↦ normSeminorm ℝ ℝ)
      (fun _ ↦ normSeminorm ℝ ℝ) (fun x : ℝ ↦ x⁻¹)
      (fun x ↦ (-(x ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ) x = |x⁻¹| ^ 2 := by
    -- The tangent spaces of `ℝ` are `ℝ` by definition, so `norm_smul` is applied to maps
    -- `ℝ →L[ℝ] ℝ` as a term; `rw` does not see through `TangentSpace`.
    refine (mfderivNorm_modelSpace (fun x : ℝ ↦ x⁻¹) _ x).trans
      ((norm_smul (-(x ^ 2)⁻¹) (ContinuousLinearMap.id ℝ ℝ)).trans ?_)
    simp
  rw [Real.norm_of_nonneg dist_nonneg, Real.dist_0_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rw [Pi.add_apply, hn]
  nlinarith [sq_nonneg (|x⁻¹| - 1), sq_nonneg |x⁻¹|]

/-! ### A map into the punctured line -/

/-- The map `u : ℝ → ℝ ∖ {0}` with `u x = x` for `x ≠ 0` and `u 0 = 1`. -/
noncomputable def jumpMap (x : ℝ) : puncturedSpace ℝ :=
  if h : x = 0 then ⟨1, mem_puncturedSpace.2 one_ne_zero⟩ else ⟨x, mem_puncturedSpace.2 h⟩

/-- Away from the origin, `TauCeti.Examples.jumpMap` is the identity. -/
theorem coe_jumpMap_of_ne_zero {x : ℝ} (hx : x ≠ 0) : (jumpMap x : ℝ) = x := by
  simp [jumpMap, hx]

/-- The value at the origin of `TauCeti.Examples.jumpMap` is `1`. -/
@[simp]
theorem coe_jumpMap_zero : (jumpMap 0 : ℝ) = 1 := by simp [jumpMap]

private theorem measurable_jumpMap : Measurable jumpMap := by
  refine (MeasurableEmbedding.subtypeVal (s := (puncturedSpace ℝ : Set ℝ))
    (puncturedSpace ℝ).isOpen.measurableSet).measurable_comp_iff.1 ?_
  have : (Subtype.val ∘ jumpMap) = fun x : ℝ ↦ if x = 0 then 1 else x := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    · simp [coe_jumpMap_of_ne_zero hx, hx]
  exact this ▸ Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id

/-- The colocal weak differential of `TauCeti.Examples.jumpMap` is the identity, for the
identification of the tangent spaces of `ℝ ∖ {0}` with `ℝ`. -/
theorem hasColocalWeakMFDeriv_jumpMap :
    HasColocalWeakMFDeriv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) jumpMap fun _ ↦ ContinuousLinearMap.id ℝ ℝ := by
  refine hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun.2
    ⟨isChartAEMeasurableMap_modelWithCornersSelf_iff.2 measurable_jumpMap.aemeasurable,
      fun φ hφ hφc ↦ hasWeakMFDerivFun_modelWithCornersSelf_iff.2 ?_⟩
  -- The extension by zero of a test function on `ℝ ∖ {0}` is a test function on `ℝ`.
  have hφe : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (Subtype.val.extend φ 0) :=
    hφ.extend_zero_of_tsupport_subset
      ((hφc.tsupport_extend_zero_subset continuous_subtypeVal).trans
        (by rintro _ ⟨y, -, rfl⟩; exact y.property))
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  refine ((hφe.contDiff.contDiffOn (s := ((⊤ : Opens ℝ) : Set ℝ))).hasWeakFDerivOn_fderiv
    (μ := volume)).congr_ae ?_ |>.congr_ae_deriv ?_
  · filter_upwards [ae_restrict_of_ae hne] with x hx
    refine Eq.trans ?_ (Subtype.val_injective.extend_apply φ 0 (jumpMap x))
    rw [coe_jumpMap_of_ne_zero hx]
  · filter_upwards [ae_restrict_of_ae hne] with x hx
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hcomp : Subtype.val.extend φ 0 ∘ Subtype.val = φ :=
      funext (Subtype.val_injective.extend_apply φ 0)
    have hd :=
      Manifold.mvfderiv_comp_subtype_val (J := 𝓘(ℝ, ℝ)) (Subtype.val.extend φ 0) (jumpMap x)
    rw [hcomp] at hd
    -- The tangent spaces of `ℝ ∖ {0}` and of `ℝ` are both `ℝ` by definition, so `hd` is applied to
    -- `v : ℝ` as a term; `rw` does not see through `TangentSpace`.
    refine Eq.trans ?_ ((congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v) hd).trans
      (mvfderiv_eq_fderiv_apply _ _ _)).symm
    rw [coe_jumpMap_of_ne_zero hx]

/-- The map `TauCeti.Examples.jumpMap` is in the local homogeneous energy class for every exponent,
for the norm of `ℝ` on the tangent spaces of `ℝ` and of `ℝ ∖ {0}`. -/
theorem memHomogeneousW1pLocM_jumpMap (p : ℝ≥0∞) :
    MemHomogeneousW1pLocM 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p (fun _ ↦ normSeminorm ℝ ℝ)
      (fun _ : puncturedSpace ℝ ↦ normSeminorm ℝ ℝ) jumpMap := by
  refine memHomogeneousW1pLocM_iff.2 ⟨_, hasColocalWeakMFDeriv_jumpMap, ?_⟩
  have h1 : mfderivNorm (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (fun _ ↦ normSeminorm ℝ ℝ)
      (fun _ : puncturedSpace ℝ ↦ normSeminorm ℝ ℝ) jumpMap (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) =
        fun _ ↦ 1 :=
    -- The tangent spaces of `ℝ` and of `ℝ ∖ {0}` are `ℝ` by definition, so the norms agree by
    -- `rfl` and `1 : ℝ` is a tangent vector; `rw` does not see through `TangentSpace`.
    funext fun x ↦ mfderivNorm_eq_one (fun _ ↦ rfl)
      ⟨(1 : ℝ), (norm_ne_zero_iff (E := ℝ)).2 one_ne_zero⟩
  rw [h1]
  exact memLpLocM_const 1

/-- The sign function on `ℝ ∖ {0}` is locally constant. -/
private theorem isLocallyConstant_sign_puncturedSpace :
    IsLocallyConstant fun y : puncturedSpace ℝ ↦ (SignType.sign (y : ℝ) : ℝ) :=
  (continuous_subtypeVal.isLocallyConstant_sign fun y ↦ mem_puncturedSpace.1 y.property).comp
    fun s : SignType ↦ (s : ℝ)

/-- The sign function on `ℝ ∖ {0}` is `C¹`. -/
theorem contMDiff_sign_puncturedSpace :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 fun y : puncturedSpace ℝ ↦ (SignType.sign (y : ℝ) : ℝ) :=
  isLocallyConstant_sign_puncturedSpace.contMDiff

/-- The differential of the sign function on `ℝ ∖ {0}` is zero. -/
theorem mvfderiv_sign_puncturedSpace (y : puncturedSpace ℝ) :
    mvfderiv 𝓘(ℝ, ℝ) (fun y : puncturedSpace ℝ ↦ (SignType.sign (y : ℝ) : ℝ)) y = 0 :=
  isLocallyConstant_sign_puncturedSpace.mvfderiv_eq_zero y

/-- **A bounded differential does not suffice in the chain rule.** The composition of
`TauCeti.Examples.jumpMap` with the sign function on `ℝ ∖ {0}`, a `C¹` function with differential
zero, is not colocally weakly differentiable. -/
theorem not_isColocallyWeaklyDifferentiable_sign_comp_jumpMap :
    ¬ IsColocallyWeaklyDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      ((fun y : puncturedSpace ℝ ↦ (SignType.sign (y : ℝ) : ℝ)) ∘ jumpMap) := by
  refine fun h ↦ not_isColocallyWeaklyDifferentiable_sign (h.congr_ae ?_)
  rw [EventuallyEq, Manifold.ae_modelWithCornersSelf volume]
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hne] with x hx
  rw [Function.comp_apply, coe_jumpMap_of_ne_zero hx]

end TauCeti.Examples
