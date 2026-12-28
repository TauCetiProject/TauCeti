/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Companion operators for complex linear ODEs

This module constructs a first-order companion operator from arbitrary scale, drift and scalar
equation coefficients. It also supplies its coordinate API, analyticity, and the assembly of
successive scalar derivative identities into the companion system.

AI assistance: aided by Muse Spark and Codex, with Claude review assistance.
-/

public noncomputable section

open Complex Finset
open scoped BigOperators

namespace TauCeti

/-- The rows of the scaled drift companion operator. -/
private def scaledDriftCompanionRows {n : ℕ} (scale : ℂ)
    (drift coeff : ℂ → Fin (n + 1) → ℂ) (z : ℂ) :
    Fin (n + 1) → ((Fin (n + 1) → ℂ) →L[ℂ] ℂ) :=
  Fin.lastCases
    ((scale * drift z (Fin.last n)) • ContinuousLinearMap.proj (R := ℂ) (Fin.last n) -
      ∑ j, (scale * coeff z j) • ContinuousLinearMap.proj (R := ℂ) j)
    (fun j ↦ scale • ContinuousLinearMap.proj (R := ℂ) j.succ +
      (scale * drift z j.castSucc) • ContinuousLinearMap.proj (R := ℂ) j.castSucc)

/-- The first-order companion operator for arbitrary scale, drift and equation coefficients. -/
def scaledDriftCompanion {n : ℕ} (scale : ℂ) (drift coeff : ℂ → Fin (n + 1) → ℂ) (z : ℂ) :
    (Fin (n + 1) → ℂ) →L[ℂ] Fin (n + 1) → ℂ :=
  ContinuousLinearMap.pi (scaledDriftCompanionRows scale drift coeff z)

/-- Evaluation of the companion operator on its last coordinate. -/
@[simp] theorem scaledDriftCompanion_apply_last {n : ℕ} (scale : ℂ)
    (drift coeff : ℂ → Fin (n + 1) → ℂ) (z : ℂ) (v : Fin (n + 1) → ℂ) :
    scaledDriftCompanion scale drift coeff z v (Fin.last n) =
      scale * drift z (Fin.last n) * v (Fin.last n) - ∑ j, scale * coeff z j * v j := by
  simp [scaledDriftCompanion, scaledDriftCompanionRows]

/-- Evaluation of the companion operator on an earlier coordinate. -/
@[simp] theorem scaledDriftCompanion_apply_castSucc {n : ℕ} (scale : ℂ)
    (drift coeff : ℂ → Fin (n + 1) → ℂ) (z : ℂ) (v : Fin (n + 1) → ℂ) (j : Fin n) :
    scaledDriftCompanion scale drift coeff z v j.castSucc =
      scale * (v j.succ + drift z j.castSucc * v j.castSucc) := by
  simp [scaledDriftCompanion, scaledDriftCompanionRows, mul_add, mul_assoc]

/-- Holomorphic scalar coefficients give an analytic first-order companion system. -/
theorem analyticAt_scaledDriftCompanion {n : ℕ} {scale : ℂ}
    {drift coeff : ℂ → Fin (n + 1) → ℂ} {z₀ : ℂ}
    (hdrift : ∀ j, AnalyticAt ℂ (fun z ↦ drift z j) z₀)
    (hcoeff : ∀ j, AnalyticAt ℂ (fun z ↦ coeff z j) z₀) :
    AnalyticAt ℂ (scaledDriftCompanion scale drift coeff) z₀ := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [Filter.eventually_all.2 fun j ↦ (hdrift j).eventually_analyticAt,
    Filter.eventually_all.2 fun j ↦ (hcoeff j).eventually_analyticAt] with z hd hc
  have hd' (j : Fin (n + 1)) := (hd j).differentiableAt
  have hc' (j : Fin (n + 1)) := (hc j).differentiableAt
  refine differentiableAt_clm_apply.2 fun v ↦ differentiableAt_pi.2 <|
    Fin.lastCases ?_ fun j ↦ ?_
  · simp only [scaledDriftCompanion_apply_last]
    fun_prop
  · simp only [scaledDriftCompanion_apply_castSucc]
    fun_prop

/-- Successive scalar derivative identities and the final relation assemble into the native
first-order companion system. -/
theorem hasDerivAt_pi_scaledDriftCompanion {n : ℕ} {scale : ℂ}
    {drift coeff : ℂ → Fin (n + 1) → ℂ} {J : Fin (n + 1) → ℂ → ℂ} {z : ℂ}
    (hstep : ∀ j : Fin n, HasDerivAt (J j.castSucc)
      (scale * (J j.succ z + drift z j.castSucc * J j.castSucc z)) z)
    (hlast : HasDerivAt (J (Fin.last n))
      (scale * drift z (Fin.last n) * J (Fin.last n) z -
        ∑ j, scale * coeff z j * J j z) z) :
    HasDerivAt (fun z j ↦ J j z)
      (scaledDriftCompanion scale drift coeff z (fun j ↦ J j z)) z := by
  rw [hasDerivAt_pi]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [scaledDriftCompanion_apply_last] using hlast
  · simpa only [scaledDriftCompanion_apply_castSucc] using hstep j

end TauCeti

end
