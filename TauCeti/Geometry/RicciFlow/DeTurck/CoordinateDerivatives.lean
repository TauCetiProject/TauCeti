/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.DeTurck.Principal
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Derivatives of the coordinate Ricci–DeTurck coefficients

For a nonsingular matrix field, differentiation of the inverse uses the derivative
of inversion on the group of units. Applied to a twice differentiable metric
field, the product rule identifies the differentiated Christoffel coefficients
and DeTurck vector with their coordinate two-jet formulas.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open scoped ContDiff Matrix.Norms.Frobenius

namespace Module.Basis

open TauCeti.Manifold TauCeti.RicciDeTurck

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (b : Module.Basis ι ℝ V)
  {g gbar : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}

/-- Model-space coordinates of the inverse-metric contraction of the two Christoffel maps. -/
def modelDeTurck (b : Module.Basis (ι) ℝ V)
    (gbar g : V → V →L[ℝ] V →L[ℝ] ℝ) (k : ι) (z : V) : ℝ :=
  ∑ i, ∑ j, (metricMatrix b g z)⁻¹ i j *
    (b.repr (christoffelSecondKind g z (b i) (b j)) k -
      b.repr (christoffelSecondKind gbar z (b i) (b j)) k)

/-- The DeTurck contraction in the model-space basis. -/
theorem modelDeTurck_def (b : Module.Basis (ι) ℝ V)
    (gbar g : V → V →L[ℝ] V →L[ℝ] ℝ) (k : ι) (z : V) :
    b.modelDeTurck gbar g k z =
    ∑ i, ∑ j, (metricMatrix b g z)⁻¹ i j *
      (b.repr (christoffelSecondKind g z (b i) (b j)) k -
        b.repr (christoffelSecondKind gbar z (b i) (b j)) k) := by
  simp only [modelDeTurck]

/-- At symmetric metric values, the model-space gauge is given by the two coordinate jets. -/
theorem modelDeTurck_eq_deTurckVector
    (hg : DifferentiableAt ℝ g x) (hbar : DifferentiableAt ℝ gbar x)
    (hs : LinearMap.IsSymm (g x).toBilinForm)
    (hbars : LinearMap.IsSymm (gbar x).toBilinForm) (k : ι) :
    modelDeTurck b gbar g k x =
      deTurckVector (coordinateMetricJet b (metricMatrix b gbar) x)
        (coordinateMetricJet b (metricMatrix b g) x) k := by
  rw [modelDeTurck_def, deTurckVector_def]
  simp only [repr_christoffelSecondKind_eq_christoffelOfJet b hg hs,
    repr_christoffelSecondKind_eq_christoffelOfJet b hbar hbars,
    coordinateMetricJet_value, coordinateMetricJet_first, metricMatrix_eq_toMatrix₂,
    metricMatrix_apply]

/-- The derivative of the coordinate gauge uses the derivatives of the inverse metric and
of both Levi-Civita connections. -/
theorem fderiv_modelDeTurck (hg : ContDiffAt ℝ 2 g x) (hbar : ContDiffAt ℝ 2 gbar x)
    (hs : LinearMap.IsSymm (g x).toBilinForm)
    (hbars : LinearMap.IsSymm (gbar x).toBilinForm)
    (hn : (g x).toBilinForm.Nondegenerate) (hbarn : (gbar x).toBilinForm.Nondegenerate)
    (a k : ι) :
    fderiv ℝ (modelDeTurck b gbar g k) x (b a) =
      deTurckVectorFirst (coordinateMetricJet b (metricMatrix b gbar) x)
        (coordinateMetricJet b (metricMatrix b g) x) a k := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let A := fun i j z ↦ (metricMatrix b g z)⁻¹ i j
  let C := fun i j z ↦ b.repr (christoffelSecondKind g z (b i) (b j)) k
  let D := fun i j z ↦ b.repr (christoffelSecondKind gbar z (b i) (b j)) k
  let S := fun i j z ↦ A i j z * (C i j z - D i j z)
  have hg' := hg.differentiableAt (by norm_num)
  have hG := differentiableAt_metricMatrix b hg'
  have hdet : (metricMatrix b g x).det ≠ 0 := by
    rw [metricMatrix_eq_toMatrix₂, ← Matrix.nondegenerate_iff_det_ne_zero,
      LinearMap.nondegenerate_toMatrix₂_iff]
    exact hn
  have hA (i j : ι) : DifferentiableAt ℝ (A i j) x :=
    hG.matrix_inv_entry hdet i j
  have hC (i j : ι) : DifferentiableAt ℝ (C i j) x :=
    (hasFDerivAt_repr_christoffelSecondKind b hg hn i j k).differentiableAt
  have hD (i j : ι) : DifferentiableAt ℝ (D i j) x :=
    (hasFDerivAt_repr_christoffelSecondKind b hbar hbarn i j k).differentiableAt
  have hS (i j : ι) : DifferentiableAt ℝ (S i j) x :=
    (hA i j).mul ((hC i j).sub (hD i j))
  have hmodel : modelDeTurck b gbar g k = fun z ↦ ∑ i, ∑ j, S i j z :=
    funext fun z ↦ modelDeTurck_def b gbar g k z
  rw [hmodel]
  rw [fderiv_fun_sum (A := fun i z ↦ ∑ j, S i j z) (u := Finset.univ)
    fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hS i j]
  simp only [sum_apply, deTurckVectorFirst_def]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_sum (A := S i) (u := Finset.univ) fun j _ ↦ hS i j]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  unfold S
  rw [fderiv_fun_mul (d := fun z ↦ C i j z - D i j z) (hA i j) ((hC i j).sub (hD i j)),
    fderiv_fun_sub (hC i j) (hD i j)]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  dsimp only [A, C, D]
  rw [fderiv_inverse_metric_entry b hG hdet,
    fderiv_repr_christoffelSecondKind_eq_christoffelDerivOfJet b hg hs hn,
    fderiv_repr_christoffelSecondKind_eq_christoffelDerivOfJet b hbar hbars hbarn,
    repr_christoffelSecondKind_eq_christoffelOfJet b hg' hs,
    repr_christoffelSecondKind_eq_christoffelOfJet b (hbar.differentiableAt (by norm_num)) hbars]
  simp only [coordinateMetricJet_value, coordinateMetricJet_first, coordinateMetricJet_second,
    metricMatrix_apply, metricMatrix_eq_toMatrix₂]
  ring

end Module.Basis
