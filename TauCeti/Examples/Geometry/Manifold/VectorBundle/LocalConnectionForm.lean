/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.ConnectionCurvature

/-!
# Connection forms on trivial bundles

The zero connection form has zero curvature. On the trivial line bundle over `ℝ × ℝ`, the
connection form `x dy` has curvature `Ω(∂_x, ∂_y) = 1`, which fixes the sign of the curvature.
-/

open scoped Manifold

open TauCeti

/-- The zero connection form on a trivial bundle over a normed space is flat. -/
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    RoughForm.connectionCurvature (0 : RoughForm 𝓘(ℝ, E) E (F →L[ℝ] F) 1) = 0 := by
  simp

/-- The connection form `x dy` has `Ω(∂_x, ∂_y) = 1`. -/
example (p : ℝ × ℝ) :
    RoughForm.connectionCurvature (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ)
        (fun q ↦ ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ →L[ℝ] ℝ)
          (0 : Fin 1) (q.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (.id ℝ ℝ)))
        p ![(1, 0), (0, 1)] = .id ℝ ℝ := by
  let B : ℝ × ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have hA : HasFDerivAt (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (fun q ↦ q.1 • B)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight B) p :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight B)
  refine (RoughForm.connectionCurvature_ofSubsingletonLIE_apply hA.differentiableAt _ _).trans ?_
  rw [TauCeti.connectionCurvature_apply, hA.fderiv]
  ext
  simp [B, Ring.lie_def]
