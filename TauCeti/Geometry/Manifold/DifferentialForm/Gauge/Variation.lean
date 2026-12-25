/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Affine variations of gauge curvature

A reference connection identifies the affine space of connections with the space of
one-forms. The constant, linear and quadratic terms in `TauCeti.gaugeCurvature_add_smul`
change when the reference is translated, but their sum and its directional derivative
are independent of that choice.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]

variable (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) (A b : SmoothForm I M 𝔨 1)
  (hβ : ∀ u v, β u v = -β v u)

include hβ in
/-- Differentiate curvature along an affine line of connections at a fixed tangent tuple. -/
theorem hasDerivAt_gaugeCurvature (x : M) (v : Fin 2 → TangentSpace I x) :
    HasDerivAt (fun t : ℝ ↦ (gaugeCurvature β (A + t • b)).val x v)
      ((gaugeCovariantExtDeriv β A b).val x v) 0 := by
  have hd := hasDerivAt_id' (0 : ℝ)
  have h := ((hasDerivAt_const (0 : ℝ) ((gaugeCurvature β A).val x v)).add
    (hd.smul_const ((gaugeCovariantExtDeriv β A b).val x v))).add
      (((hd.pow 2).div_const 2).smul_const ((SmoothForm.wedgeWith β b b).val x v))
  simpa [gaugeCurvature_add_smul β hβ, Pi.add_def] using h

include hβ in
/-- Curvature in affine coordinates about a reference connection. -/
theorem gaugeCurvature_add (a : SmoothForm I M 𝔨 1) :
    gaugeCurvature β (A + a) = gaugeCurvature β A + gaugeCovariantExtDeriv β A a +
      (1 / 2 : ℝ) • SmoothForm.wedgeWith β a a := by
  simpa only [one_smul, one_pow] using gaugeCurvature_add_smul β hβ A a 1

include hβ in
/-- Translating the reference by `b` and the coordinate by `-b` preserves the full
curvature polynomial, including the commutator term. -/
theorem gaugeCurvature_change_reference (a : SmoothForm I M 𝔨 1) :
    gaugeCurvature β (A + b) + gaugeCovariantExtDeriv β (A + b) (a - b) +
        (1 / 2 : ℝ) • SmoothForm.wedgeWith β (a - b) (a - b) =
      gaugeCurvature β A + gaugeCovariantExtDeriv β A a +
        (1 / 2 : ℝ) • SmoothForm.wedgeWith β a a := by
  rw [← gaugeCurvature_add β (A + b) hβ, ← gaugeCurvature_add β A hβ,
    add_assoc, add_sub_cancel]

include hβ in
/-- The derivative in the direction `b` written entirely in terms of the reference `A`
and the affine coordinate `a`. -/
theorem hasDerivAt_gaugeCurvature_affine (a : SmoothForm I M 𝔨 1)
    (x : M) (v : Fin 2 → TangentSpace I x) :
    HasDerivAt (fun t : ℝ ↦ (gaugeCurvature β (A + (a + t • b))).val x v)
      ((gaugeCovariantExtDeriv β A b + SmoothForm.wedgeWith β a b).val x v) 0 := by
  have h : gaugeCovariantExtDeriv β (A + a) b =
      gaugeCovariantExtDeriv β A b + SmoothForm.wedgeWith β a b := by
    rw [gaugeCovariantExtDeriv_apply, gaugeCovariantExtDeriv_apply, map_add,
      LinearMap.add_apply, add_assoc]
  simp only [← add_assoc, ← h]
  exact hasDerivAt_gaugeCurvature β (A + a) b hβ x v

end TauCeti
