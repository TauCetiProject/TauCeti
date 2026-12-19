/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries
public import Mathlib.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.InnerProductSpace.OrientedJacobian
import TauCeti.Analysis.InnerProductSpace.TwoDim

/-!
# Loops of symmetric maps of `ℂ` and propagators of determinant one

Identify `ℂ` with the Euclidean plane, with its real inner product and its area form
`ω(v, w) = Im (conj v * w)` (`Complex.orientation.areaForm`). A path `S` of real-linear maps of
`ℂ` that are symmetric for the inner product gives the linear equation `w' = i S(t) w`, the form in
which the normal operators of orbit tori and the asymptotic operators of Floer theory are written
in a unitary trivialization. Multiplication by `i` is the quarter turn of `ℂ`, so `i S(t)` is skew
for `ω` (`Orientation.areaForm_rightAngleRotation_add_areaForm_rightAngleRotation_eq_zero_iff`).
Hence the propagator `Ψ = dysonSeriesLeft (i S)` of this equation preserves `ω`, and since
`ω (A v) (A w) = det A * ω v w` (`Orientation.areaForm_apply_apply`), it has determinant one at
all times (`TauCeti.det_dysonSeriesLeft_eq_one`). In particular the return map of a periodic loop
of symmetric maps has determinant one.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.2 (the symplectic linear group and its Lie algebra).
-/

public section

noncomputable section

open Complex
open scoped RealInnerProductSpace

attribute [local instance] Complex.finrank_real_complex_fact

namespace TauCeti

/-- **The propagator of a symmetric loop has determinant one.** For a continuous path `S` of
symmetric real-linear maps of `ℂ`, the propagator `Ψ = dysonSeriesLeft (i S)` of `w' = i S(t) w`
has `det Ψ(t) = 1` for every `t`: it preserves the area form of `ℂ`. In particular the return map
of a loop of symmetric maps has determinant one. -/
theorem det_dysonSeriesLeft_eq_one {S : ℝ → ℂ →L[ℝ] ℂ} (hS : Continuous S)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (t : ℝ) :
    (dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) t).det = 1 := by
  have hM : Continuous fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s :=
    (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (I • ContinuousLinearMap.id ℝ ℂ)).continuous.comp hS
  -- Multiplication by `i` is the quarter turn of `ℂ`, so `i S(r)` is skew for the area form.
  have hskew (r : ℝ) (v w : ℂ) : Complex.orientation.areaForm (I • S r v) w +
      Complex.orientation.areaForm v (I • S r w) = 0 := by
    simpa only [Complex.rightAngleRotation, smul_eq_mul, ContinuousLinearMap.coe_coe] using
      (Complex.orientation.areaForm_rightAngleRotation_add_areaForm_rightAngleRotation_eq_zero_iff
        (S r : ℂ →ₗ[ℝ] ℂ)).2 (hsym r) v w
  have hpres := apply_dysonSeriesLeft_apply_dysonSeriesLeft hM Complex.orientation.areaForm'
    (fun r v w ↦ by simpa using hskew r v w) t 1 I
  have hdet := Complex.orientation.areaForm_apply_apply
    ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) t : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) 1 I
  simp only [Orientation.areaForm'_apply, LinearMap.coe_toContinuousLinearMap'] at hpres
  rw [ContinuousLinearMap.coe_coe] at hdet
  rw [hdet, Complex.areaForm] at hpres
  simpa using hpres

end TauCeti
