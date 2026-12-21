/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Endomorphism
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Fredholm.Basic

/-!
# Checks of determinant lines and their orientation transport

The determinant line of a Fredholm operator `T` is `det (ker T) ⊗ (det (coker T))^*`
(`LinearMap.detLine`), and orientations of these lines are transported along continuous paths of
Fredholm operators (`TauCeti.detLineOrientationTransport`). This file tests the construction on
operators of the real line `ℝ`, where every determinant line can be written down.

* **The identity.** The identity of `ℝ` has kernel and cokernel `0`, so its determinant line is
  `Λ⁰ 0 ⊗ (Λ⁰ 0)^* ≅ ℝ`, with generator the empty exterior product tensored with the evaluation at
  the empty exterior product (`LinearMap.detLineEquivOfBijective_symm_one_eq_ιMulti_tmul`).
  Orientation transport along the constant path at the identity acts by `+1`: it fixes the
  orientation given by invertibility, which has sign `1`.
* **Two reversals.** Along the path `t ↦ cos (π t) • id` from `id` through `-id` back to `id`,
  each half reverses the orientation given by invertibility, since the determinant changes sign
  (`TauCeti.DetLineExample.detLineOrientationTransport_zero_one`,
  `TauCeti.DetLineExample.detLineOrientationTransport_one_two`). The composite of the two halves
  therefore acts by `(-1) * (-1) = +1`
  (`TauCeti.DetLineExample.detLineOrientationTransport_one_two_comp_zero_one`),
  which agrees with the transport along the whole path, computed directly from the positive product
  of the determinants at its ends
  (`TauCeti.DetLineExample.detLineOrientationTransport_zero_two`), as the concatenation law
  `TauCeti.detLineOrientationTransport_trans` requires.
* **Orientations do not determine linear transport.** On the determinant line of the identity,
  multiplication by `1` and multiplication by `2` both preserve every orientation, so both induce
  the orientation transport along the constant path, yet they send the generator to different
  vectors (`TauCeti.DetLineExample.exists_ne_map_eq_detLineOrientationTransport`). Orientation
  transport therefore determines no linear isomorphism between the determinant lines; linear
  transport needs extra data, such as a connection or a trivialization.

## References

* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, Math. Scand. 118 (2016), 203–268, arXiv:1304.6368.
-/

public section

open Module ContinuousLinearMap

namespace TauCeti.DetLineExample

/-! ### The identity of `ℝ` -/

-- Stating `Function.bijective_id` for the linear map underlying `ContinuousLinearMap.id` fixes
-- that map in the determinant-line identifications below.
/-- The identity of `ℝ`, as a linear map, is bijective. -/
theorem bijective_id : Function.Bijective (ContinuousLinearMap.id ℝ ℝ : ℝ →ₗ[ℝ] ℝ) :=
  Function.bijective_id

/-- The identity of `ℝ` has kernel of dimension `0`. -/
example : finrank ℝ (LinearMap.ker (ContinuousLinearMap.id ℝ ℝ : ℝ →ₗ[ℝ] ℝ)) = 0 :=
  LinearMap.finrank_ker_eq_zero_of_injective bijective_id.1

/-- The identity of `ℝ` has cokernel of dimension `0`. -/
example :
    finrank ℝ (ℝ ⧸ LinearMap.range (ContinuousLinearMap.id ℝ ℝ : ℝ →ₗ[ℝ] ℝ)) = 0 :=
  LinearMap.finrank_quotient_range_eq_zero_of_surjective bijective_id.2

/-- The determinant line of the identity of `ℝ` is `Λ⁰ 0 ⊗ (Λ⁰ 0)^* ≅ ℝ`: its generator given by
invertibility is the empty exterior product of the kernel tensored with the evaluation of the
cokernel's determinant line at its empty exterior product. -/
example : (LinearMap.detLineEquivOfBijective bijective_id).symm 1 =
    exteriorPower.ιMulti ℝ _ 0 ⊗ₜ
      (detLineEquivOfFinrankEqZero
        (LinearMap.finrank_quotient_range_eq_zero_of_surjective bijective_id.2)).toLinearMap :=
  LinearMap.detLineEquivOfBijective_symm_one_eq_ιMulti_tmul bijective_id

/-- The orientation of the determinant line of the identity of `ℝ` given by invertibility, that of
the element `1` under `LinearMap.detLineEquivOfBijective`. -/
noncomputable def idRay :
    Module.Ray ℝ (ContinuousLinearMap.id ℝ ℝ : ℝ →ₗ[ℝ] ℝ).detLine :=
  rayOfNeZero ℝ ((LinearMap.detLineEquivOfBijective bijective_id).symm 1)
    ((LinearMap.detLineEquivOfBijective bijective_id).symm.map_ne_zero_iff.2 one_ne_zero)

/-- The orientation given by invertibility has sign `1`. -/
theorem detLineSign_idRay : idRay.detLineSign = 1 :=
  (Module.Ray.detLineSign_eq_one_iff bijective_id idRay).2 rfl

/-- **Identity transport acts by `+1`.** Along the constant path at the identity of `ℝ`,
orientation transport fixes the orientation given by invertibility. -/
theorem detLineOrientationTransport_const_idRay (a b : ℝ) :
    detLineOrientationTransport (T := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) a b
      continuousOn_const (fun _ _ ↦ isFredholm_of_finiteDimensional _) idRay = idRay := by
  rw [detLineOrientationTransport_const, id_eq]

/-! ### Two successive reversals -/

/-- The path `t ↦ cos (π t) • id` of operators of `ℝ`, which is `id` at `0` and `2` and `-id` at
`1`. -/
noncomputable def cosPath (t : ℝ) : ℝ →L[ℝ] ℝ :=
  Real.cos (Real.pi * t) • ContinuousLinearMap.id ℝ ℝ

/-- The path `t ↦ cos (π t) • id` is continuous. -/
theorem continuousOn_cosPath (s : Set ℝ) : ContinuousOn cosPath s :=
  ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
    continuous_const).continuousOn

/-- Every operator of `ℝ` is Fredholm, in particular every `cos (π t) • id`. -/
theorem isFredholm_cosPath (s : Set ℝ) : ∀ t ∈ s, IsFredholm (cosPath t) :=
  fun _ _ ↦ isFredholm_of_finiteDimensional _

/-- The operator `cos (π t) • id` is multiplication by `cos (π t)`. -/
theorem cosPath_apply (t x : ℝ) : cosPath t x = Real.cos (Real.pi * t) * x := by
  simp [cosPath]

/-- The determinant of `cos (π t) • id` on the line `ℝ` is `cos (π t)`. -/
theorem det_cosPath (t : ℝ) :
    LinearMap.det (cosPath t : ℝ →ₗ[ℝ] ℝ) = Real.cos (Real.pi * t) := by
  simp [cosPath]

/-- The operator `cos (π t) • id` is bijective when `cos (π t) ≠ 0`. -/
theorem bijective_cosPath {t : ℝ} (h : Real.cos (Real.pi * t) ≠ 0) :
    Function.Bijective (cosPath t) := by
  have : ⇑(cosPath t) = fun x ↦ Real.cos (Real.pi * t) * x := funext (cosPath_apply t)
  rw [this]
  exact (Equiv.mulLeft₀ _ h).bijective

/-- At `0` the path is `id`, which is invertible. -/
theorem cos_pi_mul_zero_ne_zero : Real.cos (Real.pi * 0) ≠ 0 := by simp

/-- At `1` the path is `-id`, which is invertible. -/
theorem cos_pi_mul_one_ne_zero : Real.cos (Real.pi * 1) ≠ 0 := by simp

/-- At `2` the path is `id` again, which is invertible. -/
theorem cos_pi_mul_two_ne_zero : Real.cos (Real.pi * 2) ≠ 0 := by
  simp [mul_comm Real.pi]

/-- The orientation of the determinant line of `cos (π t) • id` given by invertibility, at a
parameter `t` with `cos (π t) ≠ 0`. -/
noncomputable def cosPathRay {t : ℝ} (h : Real.cos (Real.pi * t) ≠ 0) :
    Module.Ray ℝ (cosPath t : ℝ →ₗ[ℝ] ℝ).detLine :=
  rayOfNeZero ℝ ((LinearMap.detLineEquivOfBijective (bijective_cosPath h)).symm 1)
    ((LinearMap.detLineEquivOfBijective (bijective_cosPath h)).symm.map_ne_zero_iff.2 one_ne_zero)

/-- **The first half reverses orientations.** From `id` at `0` to `-id` at `1` the determinant
changes sign, so transport carries the orientation given by invertibility to the opposite of the
orientation given by invertibility. -/
theorem detLineOrientationTransport_zero_one :
    detLineOrientationTransport 0 1 (continuousOn_cosPath _) (isFredholm_cosPath _)
      (cosPathRay cos_pi_mul_zero_ne_zero) = -cosPathRay cos_pi_mul_one_ne_zero :=
  detLineOrientationTransport_detLineEquivOfBijective_of_neg _ _ _ _
    (by rw [det_cosPath, det_cosPath]; norm_num)

/-- **The second half reverses orientations.** From `-id` at `1` back to `id` at `2` the
determinant changes sign again. -/
theorem detLineOrientationTransport_one_two :
    detLineOrientationTransport 1 2 (continuousOn_cosPath _) (isFredholm_cosPath _)
      (cosPathRay cos_pi_mul_one_ne_zero) = -cosPathRay cos_pi_mul_two_ne_zero :=
  detLineOrientationTransport_detLineEquivOfBijective_of_neg _ _ _ _
    (by rw [det_cosPath, det_cosPath, mul_comm Real.pi, mul_comm Real.pi]; norm_num)

/-- **Two reversals act by `(-1) * (-1) = +1`.** Composing the transports along the two halves
carries the orientation given by invertibility at `0` to the one at `2`. -/
theorem detLineOrientationTransport_one_two_comp_zero_one :
    detLineOrientationTransport 1 2 (continuousOn_cosPath _) (isFredholm_cosPath _)
        (detLineOrientationTransport 0 1 (continuousOn_cosPath _) (isFredholm_cosPath _)
          (cosPathRay cos_pi_mul_zero_ne_zero)) = cosPathRay cos_pi_mul_two_ne_zero := by
  rw [detLineOrientationTransport_zero_one, detLineOrientationTransport_neg,
    detLineOrientationTransport_one_two, neg_neg]

/-- **Transport along the whole path preserves orientations.** The determinants `1` at `0` and
`1` at `2` have positive product, so transport from `0` to `2` carries the orientation given by
invertibility to the one given by invertibility. -/
theorem detLineOrientationTransport_zero_two :
    detLineOrientationTransport 0 2 (continuousOn_cosPath _) (isFredholm_cosPath _)
      (cosPathRay cos_pi_mul_zero_ne_zero) = cosPathRay cos_pi_mul_two_ne_zero :=
  -- This is computed without passing through `1`.
  detLineOrientationTransport_detLineEquivOfBijective_of_pos _ _ _ _
    (by rw [det_cosPath, det_cosPath, mul_comm Real.pi, mul_comm Real.pi]; norm_num)

/-- The two computations agree, as the concatenation law of orientation transport requires. -/
example :
    detLineOrientationTransport 1 2 (continuousOn_cosPath _) (isFredholm_cosPath _)
        (detLineOrientationTransport 0 1 (continuousOn_cosPath _) (isFredholm_cosPath _)
          (cosPathRay cos_pi_mul_zero_ne_zero)) =
      detLineOrientationTransport 0 2 (continuousOn_cosPath _) (isFredholm_cosPath _)
        (cosPathRay cos_pi_mul_zero_ne_zero) := by
  rw [detLineOrientationTransport_one_two_comp_zero_one,
    detLineOrientationTransport_zero_two]

/-! ### Orientations do not determine linear transport -/

/-- **Orientation transport determines no linear map.** On the determinant line of the identity of
`ℝ`, multiplication by `1` and multiplication by `2` both induce the orientation transport along
the constant path at the identity, since positive scalars fix every orientation, but they send the
generator given by invertibility to different vectors. -/
theorem exists_ne_map_eq_detLineOrientationTransport (a b : ℝ) :
    ∃ φ ψ : (ContinuousLinearMap.id ℝ ℝ : ℝ →ₗ[ℝ] ℝ).detLine ≃ₗ[ℝ]
        (ContinuousLinearMap.id ℝ ℝ : ℝ →ₗ[ℝ] ℝ).detLine,
      ⇑(Module.Ray.map φ) = detLineOrientationTransport
          (T := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) a b continuousOn_const
          (fun _ _ ↦ isFredholm_of_finiteDimensional _) ∧
        ⇑(Module.Ray.map ψ) = detLineOrientationTransport
          (T := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) a b continuousOn_const
          (fun _ _ ↦ isFredholm_of_finiteDimensional _) ∧
        φ ((LinearMap.detLineEquivOfBijective bijective_id).symm 1) ≠
          ψ ((LinearMap.detLineEquivOfBijective bijective_id).symm 1) := by
  refine ⟨LinearEquiv.smulOfUnit 1, LinearEquiv.smulOfUnit (Units.mk0 2 two_ne_zero), ?_, ?_, ?_⟩
  · rw [detLineOrientationTransport_const]
    funext o
    exact Module.Ray.units_smul_of_pos 1 one_pos o
  · rw [detLineOrientationTransport_const]
    funext o
    exact Module.Ray.units_smul_of_pos _ two_pos o
  · intro h
    have h' := congrArg (LinearMap.detLineEquivOfBijective bijective_id) h
    simp only [LinearEquiv.smulOfUnit_apply, map_smul, LinearEquiv.apply_symm_apply] at h'
    norm_num at h'

end TauCeti.DetLineExample
