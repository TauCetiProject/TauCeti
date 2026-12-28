/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
public import TauCeti.Geometry.Lie.Interior
public import TauCeti.Geometry.Lie.RightInvariantVectorField

/-!
# Partial derivatives along two exponential lines

Let `G` be a real Lie group, `g` in `G`, and `X`, `Y` in its Lie algebra. For a smooth vector-valued
function `f` on `G`, the function `(s, t) ↦ f (exp(sX) g exp(tY))` is smooth, and its partial
derivatives on the lines `s = 0` and `t = 0` are the derivatives of `f` along the right-invariant
vector field of `X` and the left-invariant vector field of `Y`. The case `Y = -X` differentiates `f`
along conjugation by a one-parameter subgroup.

## Main results

* `TauCeti.Lie.contDiff_comp_mulInvariantExp_mul_mulInvariantExp`: a vector-valued function on two
  exponential lines multiplied around a fixed group element is smooth in both parameters.
* `TauCeti.Lie.spatialFDeriv_mulInvariantExp_mul_mulInvariantExp` and
  `TauCeti.Lie.timeFDeriv_mulInvariantExp_mul_mulInvariantExp`: identify its two partial
  derivatives with left- and right-invariant differentiation.
-/

public section

noncomputable section

namespace TauCeti.Lie

open _root_.Manifold VectorField
open scoped ContDiff _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable [CompleteSpace E] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- A smooth vector-valued function evaluated on two exponential lines multiplied around a fixed
group element is smooth in both parameters. -/
theorem contDiff_comp_mulInvariantExp_mul_mulInvariantExp
    {f : G → F'} (hf : ContMDiff I 𝓘(ℝ, F') ∞ f) (g : G)
    (X Y : GroupLieAlgebra I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      f (mulInvariantExp (I := I) (G := G) (p.1 • X) * g *
        mulInvariantExp (I := I) (G := G) (p.2 • Y))) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  exact (hf.comp (contMDiff_mulInvariantExp_smul_mul_mul_mulInvariantExp_smul g X Y)).contDiff

/-- Differentiating the second exponential parameter gives left-invariant differentiation by
`Y`. -/
theorem spatialFDeriv_mulInvariantExp_mul_mulInvariantExp
    (f : C^∞⟮I, G; 𝓘(ℝ, F'), F'⟯) (g : G)
    (X Y : GroupLieAlgebra I G) (s : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    spatialFDeriv (𝕜 := ℝ) (fun p : ℝ × ℝ =>
      f (mulInvariantExp (I := I) (G := G) (p.1 • X) * g *
        mulInvariantExp (I := I) (G := G) (p.2 • Y))) 0 s 1 =
      mvfderiv I f (mulInvariantExp (I := I) (G := G) (s • X) * g)
        (mulInvariantVectorField Y
          (mulInvariantExp (I := I) (G := G) (s • X) * g)) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  let F : ℝ × ℝ → F' := fun p =>
    f (mulInvariantExp (I := I) (G := G) (p.1 • X) * g *
      mulInvariantExp (I := I) (G := G) (p.2 • Y))
  have hF : ContDiff ℝ 2 F :=
    (contDiff_comp_mulInvariantExp_mul_mulInvariantExp f.contMDiff g X Y).of_le
      (by simp)
  have hFdiff : DifferentiableAt ℝ F (s, 0) := hF.differentiable (by norm_num) (s, 0)
  have hpartial := (hasFDerivAt_timeSlice hFdiff).hasDerivAt
  have hfAt := f.contMDiff.mdifferentiable (by simp)
    (mulInvariantExp (I := I) (G := G) (s • X) * g) |>.hasMFDerivAt
  have hdirection := HasMFDerivAt.hasDerivAt_comp_mul_mulInvariantExp_smul_zero hfAt Y
  have hdirection' : HasDerivAt (fun t => F (s, t))
      ((mfderiv I 𝓘(ℝ, F') f (mulInvariantExp (I := I) (G := G) (s • X) * g))
        (mulInvariantVectorField Y
          (mulInvariantExp (I := I) (G := G) (s • X) * g))) 0 := by
    -- Naming the hypothesis makes the canonical real scalar-structure identification explicit.
    exact hdirection
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact hpartial.unique hdirection'

/-- Differentiating the first exponential parameter gives right-invariant differentiation by
`X`. -/
theorem timeFDeriv_mulInvariantExp_mul_mulInvariantExp
    (f : C^∞⟮I, G; 𝓘(ℝ, F'), F'⟯) (g : G)
    (X Y : GroupLieAlgebra I G) (t : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    timeFDeriv (fun p : ℝ × ℝ =>
      f (mulInvariantExp (I := I) (G := G) (p.1 • X) * g *
        mulInvariantExp (I := I) (G := G) (p.2 • Y))) 0 t =
      mvfderiv I f (g * mulInvariantExp (I := I) (G := G) (t • Y))
        (mulRightInvariantVectorField X
          (g * mulInvariantExp (I := I) (G := G) (t • Y))) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  let F : ℝ × ℝ → F' := fun p =>
    f (mulInvariantExp (I := I) (G := G) (p.1 • X) * g *
      mulInvariantExp (I := I) (G := G) (p.2 • Y))
  have hF : ContDiff ℝ 2 F :=
    (contDiff_comp_mulInvariantExp_mul_mulInvariantExp f.contMDiff g X Y).of_le
      (by simp)
  have hFdiff : DifferentiableAt ℝ F (0, t) := hF.differentiable (by norm_num) (0, t)
  have hpartial := hasDerivAt_parameterCurve hFdiff
  have hfAt := f.contMDiff.mdifferentiable (by simp)
    (g * mulInvariantExp (I := I) (G := G) (t • Y)) |>.hasMFDerivAt
  have hdirection := HasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_mul_zero hfAt X
  have hdirection' : HasDerivAt (fun s => F (s, t))
      ((mfderiv I 𝓘(ℝ, F') f (g * mulInvariantExp (I := I) (G := G) (t • Y)))
        (mulRightInvariantVectorField X
          (g * mulInvariantExp (I := I) (G := G) (t • Y)))) 0 := by
    -- Reassociate the product while naming the canonical real scalar-structure identification.
    rw [show (fun s => F (s, t)) = fun s =>
      f (mulInvariantExp (I := I) (G := G) (s • X) *
        (g * mulInvariantExp (I := I) (G := G) (t • Y))) by
      funext s
      simp only [F, mul_assoc]]
    exact hdirection
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact hpartial.unique hdirection'

end TauCeti.Lie
