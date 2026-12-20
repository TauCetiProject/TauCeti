/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.LinearAlgebra.Determinant

/-!
# Determinant coordinates and continuity along scalar shifts

The determinant of a continuous endomorphism `A + t • id` of a normed space depends
continuously on `t`. On finite coordinate spaces, taking the determinant and multiplying by it
on the rank-one coordinate space is multiplicative.

## Main definitions

* `ContinuousLinearMap.detLineHom`: the rank-one coordinate action used for determinant
  automorphy factors.

## Main results

* `ContinuousLinearMap.tendsto_det_add_smul_id`: `det (A + t • id) → det A` as `t → 0`.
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

end ContinuousLinearMap
