/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Complex structures close to the standard one induce the standard orientation

Let `F` be a finite-dimensional complex normed space. A real-linear automorphism `D` of `F` which
is complex-linear from the standard structure `i` to another complex structure `K`, `K² = -1`,
identifies the orientation of `F` defined by `i` with the one defined by `K`. If `K` is close to
`i`, the two orientations agree, that is `det D > 0`
(`ContinuousLinearMap.eventually_forall_det_pos_of_apply_I_smul`).

The complex-linear part of `D` is `S ∘ D` with `S = (1 - i K) / 2`. It has positive real
determinant, being complex-linear and injective, and `det S` is close to `1`.
-/

public section

open Complex Filter Function
open scoped Topology

namespace ContinuousLinearMap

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

end ContinuousLinearMap
