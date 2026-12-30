/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Determinants of continuous linear endomorphisms

The determinant of a continuous endomorphism `A + t • id` of a normed space depends
continuously on `t`. On finite coordinate spaces, taking the determinant and multiplying by it
on the rank-one coordinate space is multiplicative.

Let `F` be a finite-dimensional complex normed space. A real-linear automorphism `D` of `F` which
is complex-linear from the standard structure `i` to another complex structure `K`, `K² = -1`,
identifies the orientation of `F` defined by `i` with the one defined by `K`. If `K` is close to
`i`, the two orientations agree, that is `det D > 0`. Indeed the complex-linear part of `D` is
`S ∘ D` with `S = (1 - i K) / 2`. It has positive real determinant, being complex-linear and
injective, and `det S` is close to `1`.

## Main definitions

* `ContinuousLinearMap.detLineHom`: the rank-one coordinate action used for determinant
  automorphy factors.

## Main results

* `ContinuousLinearMap.tendsto_det_add_smul_id`: `det (A + t • id) → det A` as `t → 0`.
* `ContinuousLinearMap.eventually_forall_det_pos_of_apply_I_smul`: an injective real-linear map
  that is complex-linear from `i` to a complex structure close to `i` has positive determinant.
-/

public section

open Filter Topology

namespace ContinuousLinearMap

section Coordinates

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- An endomorphism acts on determinant coordinates by scalar multiplication by its determinant. -/
noncomputable def detLineHom {r : ℕ} :
    ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) →* ((Fin 1 → 𝕜) →L[𝕜] Fin 1 → 𝕜) :=
  (algebraMap 𝕜 ((Fin 1 → 𝕜) →L[𝕜] Fin 1 → 𝕜)).toMonoidHom.comp
    (LinearMap.det.comp toLinearMapRingHom.toMonoidHom)

@[simp] theorem detLineHom_apply {r : ℕ}
    (f : (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) :
    detLineHom f = LinearMap.det f.toLinearMap • ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) := by
  simp [detLineHom, Algebra.algebraMap_eq_smul_one, one_def]

end Coordinates

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- `det (A + t • id) → det A` as `t → 0`. -/
theorem tendsto_det_add_smul_id (A : E →L[𝕜] E) :
    Tendsto (fun t : 𝕜 => (A + t • ContinuousLinearMap.id 𝕜 E).det) (𝓝 0) (𝓝 A.det) := by
  have : Continuous fun t : 𝕜 => (A + t • ContinuousLinearMap.id 𝕜 E).det :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  simpa using this.tendsto 0

section ComplexStructure

open Complex Function

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- For every real-linear endomorphism `K` of `F` close to multiplication by `i`, each injective
real-linear endomorphism `D` of `F` with `D ∘ i = K ∘ D` has positive determinant. Such a `D` is an
automorphism, so `K` is then a complex structure, `K² = -1`, and `D` is complex-linear from `i` to
`K`. -/
theorem eventually_forall_det_pos_of_apply_I_smul :
    ∀ᶠ K in 𝓝 (I • ContinuousLinearMap.id ℝ F), ∀ D : F →L[ℝ] F,
      (∀ v, D (I • v) = K (D v)) → Injective D → 0 < D.det := by
  let S (K : F →L[ℝ] F) : F →L[ℝ] F :=
    (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ F - (I • ContinuousLinearMap.id ℝ F) ∘L K)
  have hSapp (K : F →L[ℝ] F) (v : F) : S K v = (2⁻¹ : ℝ) • (v - I • K v) := by simp [S]
  have hS₀ : S (I • ContinuousLinearMap.id ℝ F) = ContinuousLinearMap.id ℝ F := by
    ext v
    have h : I • (I • ContinuousLinearMap.id ℝ F) v = -v := by simp [smul_smul]
    rw [hSapp, h, sub_neg_eq_add, ← two_smul ℝ v, inv_smul_smul₀ two_ne_zero, id_apply]
  have hdet : ∀ᶠ K in 𝓝 (I • ContinuousLinearMap.id ℝ F), 0 < (S K).det := by
    have hS : Continuous S := by fun_prop
    refine (continuous_det.comp hS).continuousAt.eventually (lt_mem_nhds ?_)
    rw [Function.comp_apply, hS₀]
    simp [ContinuousLinearMap.det]
  filter_upwards [hdet] with K hK D hD hinj
  -- The complex-linear part of `D` is `S K ∘ D`.
  have hpart (v : F) : D.complexLinearPart v = S K (D v) := by
    rw [complexLinearPart_apply, hD, hSapp]
  have hSinj : Injective (S K) := ((S K).toContinuousLinearEquivOfDetNeZero hK.ne').injective
  have hT : 0 < ((D.complexLinearPart : F →ₗ[ℂ] F).restrictScalars ℝ).det :=
    LinearMap.det_restrictScalars_pos_iff_injective.2 fun v w hvw ↦
      hinj (hSinj ((hpart v).symm.trans (hvw.trans (hpart w))))
  have hmul : ((D.complexLinearPart : F →ₗ[ℂ] F).restrictScalars ℝ).det = (S K).det * D.det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
    exact congrArg _ (LinearMap.ext hpart)
  exact pos_of_mul_pos_right (hmul ▸ hT) hK.le

end ComplexStructure

end ContinuousLinearMap
