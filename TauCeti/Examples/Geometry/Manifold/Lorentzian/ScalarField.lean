/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.Manifold.Lorentzian.ScalarField.Einstein

/-!
# Checks for the Einstein–scalar field system

* In dimension `d ≠ 2`, for the massless field, `V = 0`, the metric equation gives
  `Ric = κ dφ ⊗ dφ` and the scalar curvature is `κ g⁻¹(dφ, dφ)`.
* For the quadratic potential `V(s) = s²`, the constant field `1` solves the system for no metric,
  since `V'(1) = 2`. It does solve the metric equation whenever `G + κ g = 0`, so the wave equation
  cannot be left out of the system.
-/

open Module TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {k : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {κ : ℝ} {φ : M → ℝ}

example (hd : finrank ℝ E ≠ 2) (h : g.IsEinsteinScalarField cov κ 0 φ) (x : M) :
    cov.ricciTensor x = κ • ((mvfderiv I φ x).smulRight (mvfderiv I φ x)).toBilinForm := by
  ext v w
  simpa using LinearMap.congr_fun₂
    ((g.einsteinTensor_eq_smul_scalarFieldStress_iff cov hd κ 0 φ x).1 (h.einsteinTensor_eq x)) v w

example (hd : finrank ℝ E ≠ 2) (h : g.IsEinsteinScalarField cov κ 0 φ) (x : M) :
    g.scalarCurvature cov x = κ * g x (g.gradient φ x) (g.gradient φ x) := by
  simpa using h.scalarCurvature_eq hd x

example [Nonempty M] : ¬ g.IsEinsteinScalarField cov κ (fun s ↦ s ^ 2) fun _ ↦ 1 := by
  intro h
  have hV : HasDerivAt (fun s : ℝ ↦ s ^ 2) 2 1 := by simpa using hasDerivAt_pow 2 (1 : ℝ)
  exact two_ne_zero (hV.deriv.symm.trans (isEinsteinScalarField_const_iff.1 h).1)

example (h : g.IsVacuumEinstein cov κ) (x : M) :
    g.einsteinTensor cov x =
      κ • (g.scalarFieldStress (fun s ↦ s ^ 2) (fun _ ↦ 1) x).toBilinForm := by
  ext v w
  have hG := LinearMap.congr_fun₂ ((g.isVacuumEinstein_def cov κ).1 h x) v w
  simp only [LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
    smul_eq_mul, LinearMap.zero_apply] at hG
  rw [scalarFieldStress_const]
  simpa using eq_neg_of_add_eq_zero_left hG
