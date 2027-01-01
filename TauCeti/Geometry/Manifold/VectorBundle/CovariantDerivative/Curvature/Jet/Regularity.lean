/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet.TwoJet
public import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Smooth dependence of coordinate curvature on metric jets

At every nonsingular value matrix, the Christoffel symbols, their derivatives and
the curvature and Ricci contractions are smooth functions of the metric jet slots.
The arguments allow arbitrary differentiability order and do not require that the
jets come from a metric field.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open TauCeti.Manifold
open scoped ContDiff

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞ω} {x : X}
  {g : X → Matrix ι ι ℝ} {dg : X → ι → ι → ι → ℝ}
  {ddg : X → ι → ι → ι → ι → ℝ}

/-- Christoffel symbols inherit the smoothness of the value and first jet at an
invertible metric value. -/
theorem ContDiffAt.christoffelOfJet
    (hg : ∀ i j, ContDiffAt ℝ n (fun y ↦ g y i j) x) (hdet : (g x).det ≠ 0)
    (hdg : ∀ a i j, ContDiffAt ℝ n (fun y ↦ dg y a i j) x) (i j k : ι) :
    ContDiffAt ℝ n (fun y ↦ christoffelOfJet (g y) (dg y) i j k) x := by
  simp only [christoffelOfJet_def]
  exact contDiffAt_const.mul (ContDiffAt.sum fun l _ ↦
    (ContDiffAt.matrix_inv_apply hg hdet k l).mul (((hdg i j l).add (hdg j i l)).sub (hdg l i j)))

/-- The Christoffel derivative formula is smooth in the same nonsingular jet domain. -/
theorem ContDiffAt.christoffelDerivOfJet
    (hg : ∀ i j, ContDiffAt ℝ n (fun y ↦ g y i j) x) (hdet : (g x).det ≠ 0)
    (hdg : ∀ a i j, ContDiffAt ℝ n (fun y ↦ dg y a i j) x)
    (hddg : ∀ a b i j, ContDiffAt ℝ n (fun y ↦ ddg y a b i j) x) (m i j k : ι) :
    ContDiffAt ℝ n (fun y ↦ christoffelDerivOfJet (g y) (dg y) (ddg y) m i j k) x := by
  simp only [christoffelDerivOfJet_def]
  exact ContDiffAt.sum fun l _ ↦ (ContDiffAt.matrix_inv_apply hg hdet k l).mul
    ((contDiffAt_const.mul (((hddg m i j l).add (hddg m j i l)).sub (hddg m l i j))).sub
      (ContDiffAt.sum fun q _ ↦ (hdg m q l).mul (ContDiffAt.christoffelOfJet hg hdet hdg i j q)))

/-- Curvature coefficients inherit the joint smoothness of the coordinate jet. -/
theorem ContDiffAt.riemannOfJet
    (hg : ∀ i j, ContDiffAt ℝ n (fun y ↦ g y i j) x) (hdet : (g x).det ≠ 0)
    (hdg : ∀ a i j, ContDiffAt ℝ n (fun y ↦ dg y a i j) x)
    (hddg : ∀ a b i j, ContDiffAt ℝ n (fun y ↦ ddg y a b i j) x) (i j k l : ι) :
    ContDiffAt ℝ n (fun y ↦ riemannOfJet (g y) (dg y) (ddg y) i j k l) x := by
  have hΓ := ContDiffAt.christoffelOfJet hg hdet hdg
  have hDΓ := ContDiffAt.christoffelDerivOfJet hg hdet hdg hddg
  simp only [riemannOfJet_def]
  exact ((hDΓ i j k l).sub (hDΓ j i k l)).add (ContDiffAt.sum fun m _ ↦
    ((hΓ j k m).mul (hΓ i m l)).sub ((hΓ i k m).mul (hΓ j m l)))

/-- The coordinate scalar curvature depends smoothly on nonsingular metric jets. -/
theorem ContDiffAt.scalarCurvatureOfJet
    (hg : ∀ i j, ContDiffAt ℝ n (fun y ↦ g y i j) x) (hdet : (g x).det ≠ 0)
    (hdg : ∀ a i j, ContDiffAt ℝ n (fun y ↦ dg y a i j) x)
    (hddg : ∀ a b i j, ContDiffAt ℝ n (fun y ↦ ddg y a b i j) x) :
    ContDiffAt ℝ n (fun y ↦ scalarCurvatureOfJet (g y) (dg y) (ddg y)) x := by
  simp only [scalarCurvatureOfJet_def]
  exact ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦
    (ContDiffAt.matrix_inv_apply hg hdet j k).mul
      (ContDiffAt.sum fun i _ ↦ ContDiffAt.riemannOfJet hg hdet hdg hddg i j k i)

variable {q : X → MetricTwoJet ι}

/-- The inverse derivative represented by a two-jet inherits the smoothness of its value
and first slot. -/
theorem ContDiffAt.invDerivOfJet
    (hg : ∀ i j, ContDiffAt ℝ n (fun y ↦ (q y).value i j) x)
    (hdet : (q x).value.det ≠ 0)
    (hdg : ∀ a i j, ContDiffAt ℝ n (fun y ↦ (q y).first a i j) x) (a k l : ι) :
    ContDiffAt ℝ n (fun y ↦ invDerivOfJet (q y) a k l) x := by
  simp only [invDerivOfJet_def]
  exact (ContDiffAt.sum fun u _ ↦ ContDiffAt.sum fun v _ ↦
    ((ContDiffAt.matrix_inv_apply hg hdet k u).mul (hdg a u v)).mul
      (ContDiffAt.matrix_inv_apply hg hdet v l)).neg

/-- The Ricci contraction is smooth in the coordinate two-jet at every nonsingular value. -/
theorem ContDiffAt.ricciOfJet
    (hg : ∀ i j, ContDiffAt ℝ n (fun y ↦ (q y).value i j) x)
    (hdet : (q x).value.det ≠ 0)
    (hdg : ∀ a i j, ContDiffAt ℝ n (fun y ↦ (q y).first a i j) x)
    (hddg : ∀ a b i j, ContDiffAt ℝ n (fun y ↦ (q y).second a b i j) x) (i j : ι) :
    ContDiffAt ℝ n (fun y ↦ ricciOfJet (q y) i j) x := by
  simp only [ricciOfJet_def]
  exact ContDiffAt.sum fun k _ ↦ ContDiffAt.riemannOfJet hg hdet hdg hddg k i j k
