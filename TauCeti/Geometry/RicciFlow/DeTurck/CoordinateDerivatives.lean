/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.DeTurck.Principal
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Inv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Matrix

/-!
# Derivatives of the coordinate Ricci–DeTurck coefficients

`Module.Basis.modelDeTurckVector` is the model-space contraction of the difference
between the two Christoffel maps with the inverse of the current metric.
At a point where both metric fields are differentiable and have symmetric values, its value is
`deTurckVectorOfJet` of the coordinate metric jets. If both fields are also `C²` there and their
values are nondegenerate, its first derivative is `deTurckVectorDerivOfJet` of those jets.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open scoped ContDiff

namespace Module.Basis

open TauCeti.Manifold TauCeti.RicciDeTurck

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (b : Module.Basis ι ℝ V)
  {g gbar : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}

/-- Model-space coordinates of the inverse-metric contraction of the difference of the two
Christoffel maps. -/
def modelDeTurckVector (b : Module.Basis (ι) ℝ V)
    (gbar g : V → V →L[ℝ] V →L[ℝ] ℝ) (k : ι) (z : V) : ℝ :=
  ∑ i, ∑ j, (LinearMap.toMatrix₂Aux ℝ b b (g z).toBilinForm)⁻¹ i j *
    (b.repr (christoffelSecondKind g z (b i) (b j)) k -
      b.repr (christoffelSecondKind gbar z (b i) (b j)) k)

/-- The DeTurck contraction in the model-space basis. -/
theorem modelDeTurckVector_def (b : Module.Basis (ι) ℝ V)
    (gbar g : V → V →L[ℝ] V →L[ℝ] ℝ) (k : ι) (z : V) :
    b.modelDeTurckVector gbar g k z =
    ∑ i, ∑ j, (LinearMap.toMatrix₂Aux ℝ b b (g z).toBilinForm)⁻¹ i j *
      (b.repr (christoffelSecondKind g z (b i) (b j)) k -
        b.repr (christoffelSecondKind gbar z (b i) (b j)) k) := by
  simp only [modelDeTurckVector]

/-- The model-space gauge of a metric relative to itself is the zero function. -/
@[simp] theorem modelDeTurckVector_self (g : V → V →L[ℝ] V →L[ℝ] ℝ) (k : ι) :
    b.modelDeTurckVector g g k = 0 := by
  funext z
  simp [modelDeTurckVector_def]

/-- At a point where both metric fields are differentiable and symmetric, the model-space
gauge is given by the two coordinate jets. -/
theorem modelDeTurckVector_eq_deTurckVectorOfJet
    (hg : DifferentiableAt ℝ g x) (hbar : DifferentiableAt ℝ gbar x)
    (hs : LinearMap.IsSymm (g x).toBilinForm)
    (hbars : LinearMap.IsSymm (gbar x).toBilinForm) (k : ι) :
    modelDeTurckVector b gbar g k x =
      deTurckVectorOfJet (coordinateMetricJet b (fun z ↦
        LinearMap.toMatrix₂Aux ℝ b b (gbar z).toBilinForm) x)
        (coordinateMetricJet b (fun z ↦ LinearMap.toMatrix₂Aux ℝ b b (g z).toBilinForm) x) k := by
  rw [modelDeTurckVector_def, deTurckVectorOfJet_def]
  simp only [repr_christoffelSecondKind_eq_christoffelOfJet b hg hs,
    repr_christoffelSecondKind_eq_christoffelOfJet b hbar hbars,
    coordinateMetricJet_value, coordinateMetricJet_first, ← LinearMap.toMatrix₂Aux_eq,
    LinearMap.toMatrix₂Aux_apply, ContinuousLinearMap.toBilinForm_apply]

/-- For two bilinear-form fields that are `C²` at `x` and symmetric and nondegenerate at `x`,
the derivative of `modelDeTurckVector` in the direction `b a`, in coordinate `k`, equals
`deTurckVectorDerivOfJet` of their coordinate two-jets. -/
theorem fderiv_modelDeTurckVector_apply (hg : ContDiffAt ℝ 2 g x) (hbar : ContDiffAt ℝ 2 gbar x)
    (hs : LinearMap.IsSymm (g x).toBilinForm)
    (hbars : LinearMap.IsSymm (gbar x).toBilinForm)
    (hn : (g x).toBilinForm.Nondegenerate) (hbarn : (gbar x).toBilinForm.Nondegenerate)
    (a k : ι) :
    fderiv ℝ (modelDeTurckVector b gbar g k) x (b a) =
      deTurckVectorDerivOfJet (coordinateMetricJet b (fun z ↦
        LinearMap.toMatrix₂Aux ℝ b b (gbar z).toBilinForm) x)
        (coordinateMetricJet b (fun z ↦ LinearMap.toMatrix₂Aux ℝ b b (g z).toBilinForm) x)
        a k := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let A := fun i j z ↦ (LinearMap.toMatrix₂Aux ℝ b b (g z).toBilinForm)⁻¹ i j
  let C := fun i j z ↦ b.repr (christoffelSecondKind g z (b i) (b j)) k
  let D := fun i j z ↦ b.repr (christoffelSecondKind gbar z (b i) (b j)) k
  let S := fun i j z ↦ A i j z * (C i j z - D i j z)
  have hg' := hg.differentiableAt (by norm_num)
  have hG := hg'.toMatrix₂Aux_toBilinForm b b
  have hdet : (LinearMap.toMatrix₂Aux ℝ b b (g x).toBilinForm).det ≠ 0 := by
    rw [LinearMap.toMatrix₂Aux_eq]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hn
  have hInv := (Matrix.hasFDerivAt_inv hdet.isUnit).comp x hG.hasFDerivAt
  have hA (i j : ι) : DifferentiableAt ℝ (A i j) x :=
    ((Matrix.entryContinuousLinearMap ℝ ℝ i j).hasFDerivAt.comp x hInv).differentiableAt
  have hC (i j : ι) : DifferentiableAt ℝ (C i j) x :=
    (hasFDerivAt_repr_christoffelSecondKind b hg hn i j k).differentiableAt
  have hD (i j : ι) : DifferentiableAt ℝ (D i j) x :=
    (hasFDerivAt_repr_christoffelSecondKind b hbar hbarn i j k).differentiableAt
  have hS (i j : ι) : DifferentiableAt ℝ (S i j) x :=
    (hA i j).mul ((hC i j).sub (hD i j))
  have hmodel : modelDeTurckVector b gbar g k = fun z ↦ ∑ i, ∑ j, S i j z :=
    funext fun z ↦ modelDeTurckVector_def b gbar g k z
  rw [hmodel]
  rw [fderiv_fun_sum (A := fun i z ↦ ∑ j, S i j z) (u := Finset.univ)
    fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hS i j]
  simp only [sum_apply, deTurckVectorDerivOfJet_def]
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
  rw [fderiv_inv_apply_eq_invDerivOfJet b hG hdet,
    fderiv_repr_christoffelSecondKind_eq_christoffelDerivOfJet b hg hs hn,
    fderiv_repr_christoffelSecondKind_eq_christoffelDerivOfJet b hbar hbars hbarn,
    repr_christoffelSecondKind_eq_christoffelOfJet b hg' hs,
    repr_christoffelSecondKind_eq_christoffelOfJet b (hbar.differentiableAt (by norm_num)) hbars]
  simp only [coordinateMetricJet_value, coordinateMetricJet_first, coordinateMetricJet_second,
    ← LinearMap.toMatrix₂Aux_eq, LinearMap.toMatrix₂Aux_apply,
    ContinuousLinearMap.toBilinForm_apply]
  ring

end Module.Basis
