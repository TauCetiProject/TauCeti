/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Real linear maps out of `ℂ` as pairs of values

A real linear map `η : ℂ → F` is determined by its values at the basis `1`, `i` of `ℂ`
(`Complex.basisOneI`). `Complex.continuousLinearMapEquivFinTwo F` is the resulting continuous
real linear equivalence `(ℂ →L[ℝ] F) ≃L[ℝ] (Fin 2 → F)`, sending `η` to `![η 1, η i]`
(`Complex.continuousLinearMapEquivFinTwo_apply`), with inverse `t ↦ (z ↦ re z • t 0 + im z • t 1)`
(`Complex.continuousLinearMapEquivFinTwo_symm_apply`).
-/

public section

noncomputable section

namespace Complex

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The real linear maps `ℂ → F`, identified with `Fin 2 → F` by their values at the basis `1`, `i`
of `ℂ` (`Complex.basisOneI`). -/
def continuousLinearMapEquivFinTwo : (ℂ →L[ℝ] F) ≃L[ℝ] (Fin 2 → F) :=
  (basisOneI.equivFunL.arrowCongr (ContinuousLinearEquiv.refl ℝ F)).trans
    (ContinuousLinearEquiv.piRing (Fin 2))

variable {F}

/-- `Complex.continuousLinearMapEquivFinTwo F` reads a real linear map `ℂ → F` through its values
at `1` and `i`. -/
@[simp]
theorem continuousLinearMapEquivFinTwo_apply (η : ℂ →L[ℝ] F) :
    continuousLinearMapEquivFinTwo F η = ![η 1, η I] := by
  ext i
  fin_cases i <;> simp [continuousLinearMapEquivFinTwo, ContinuousLinearEquiv.piRing]

/-- The inverse of `Complex.continuousLinearMapEquivFinTwo F` is the real linear map `ℂ → F` with
values `t 0` at `1` and `t 1` at `i`. -/
@[simp]
theorem continuousLinearMapEquivFinTwo_symm_apply (t : Fin 2 → F) (z : ℂ) :
    (continuousLinearMapEquivFinTwo F).symm t z = z.re • t 0 + z.im • t 1 := by
  have h := continuousLinearMapEquivFinTwo_apply ((continuousLinearMapEquivFinTwo F).symm t)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  have hz : z = z.re • (1 : ℂ) + z.im • I := by simp [real_smul]
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul]
  exact congrArg₂ (· + ·) (congrArg _ (congrFun h 0).symm) (congrArg _ (congrFun h 1).symm)

end Complex
