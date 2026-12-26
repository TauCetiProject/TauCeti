/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
public import TauCeti.Geometry.Lie.RightInvariantVectorField
public import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Commutation of left- and right-invariant vector fields

This file proves that left- and right-invariant vector fields on a Lie group commute. Over any
nontrivially normed field, multiplication `G × G → G` relates the horizontal lift of the
right-invariant field of `X` and the vertical lift of the left-invariant field of `Y` to these two
fields, and the lifts commute.

On a real Lie group the same symmetry is given for the exponential lines: the two partial
derivatives of `(s, t) ↦ f (exp(sX) g exp(tY))` are the right- and left-invariant derivatives of
`f`, and Clairaut symmetry shows that the corresponding derivations of smooth scalar functions
commute.

## Main results

* `mlieBracket_mulRightInvariantVectorField_mulInvariantVectorField`: the bracket of a
  right-invariant and a left-invariant vector field vanishes everywhere.
* `mlieBracket_mulInvariantVectorField_mulRightInvariantVectorField`: the same vanishing result
  with the bracket arguments reversed.
* `contDiff_comp_mulInvariantExp_mul_mulInvariantExp`: a vector-valued function on two exponential
  lines multiplied around a fixed group element is smooth in both parameters.
* `spatialFDeriv_mulInvariantExp_mul_mulInvariantExp` and
  `timeFDeriv_mulInvariantExp_mul_mulInvariantExp`: identify its two partial derivatives with
  left- and right-invariant differentiation.
* `mvfderiv_mulRightInvariantVectorField_mulInvariantVectorField_commute`: left- and
  right-invariant scalar differentiation commute at every group point.
-/

public section

noncomputable section

namespace TauCeti.Lie

open _root_.Manifold VectorField
open scoped ContDiff _root_.Manifold

section Bracket

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness 𝕜 3) G]

/-- Right- and left-invariant vector fields commute everywhere. -/
@[simp]
theorem mlieBracket_mulRightInvariantVectorField_mulInvariantVectorField
    (X Y : GroupLieAlgebra I G) :
    mlieBracket I (mulRightInvariantVectorField X) (mulInvariantVectorField Y) = 0 := by
  have : LieGroup I 1 G := LieGroup.of_le (I := I) (G := G) (m := 1) (n := minSmoothness 𝕜 3)
    ((show (1 : ℕ∞ω) ≤ 3 by norm_num).trans le_minSmoothness)
  have : IsManifold I (minSmoothness 𝕜 2) G :=
    .of_le (n := minSmoothness 𝕜 3) (minSmoothness_monotone (by norm_num))
  have hmul : ContMDiff (I.prod I) I (minSmoothness 𝕜 3) fun p : G × G ↦ p.1 * p.2 :=
    contMDiff_mul I _
  have hd (p : G × G) : MDifferentiableAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2) p :=
    (contMDiff_mul I 1).mdifferentiableAt one_ne_zero
  funext g
  -- Multiplication relates the lifts `(X^R, 0)` and `(0, Y^L)`, which commute, to `X^R` and `Y^L`.
  have h := mfderiv_mlieBracket_of_eventually_related (y := ((1 : G), g))
    (V := Manifold.prodVectorField (mulRightInvariantVectorField X) 0)
    (W := Manifold.prodVectorField 0 (mulInvariantVectorField Y))
    (V' := mulRightInvariantVectorField X) (W' := mulInvariantVectorField Y)
    hmul.contMDiffAt (minSmoothness_monotone (by norm_num))
    (Manifold.mdifferentiableAt_prodVectorField
      (GroupLieAlgebra.mdifferentiableAt_mulRightInvariantVectorField X)
      ((Bundle.contMDiff_zeroSection 𝕜 (TangentSpace I)).mdifferentiableAt one_ne_zero))
    (Manifold.mdifferentiableAt_prodVectorField
      ((Bundle.contMDiff_zeroSection 𝕜 (TangentSpace I)).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_mulInvariantVectorField Y))
    (GroupLieAlgebra.mdifferentiableAt_mulRightInvariantVectorField X)
    (mdifferentiableAt_mulInvariantVectorField Y)
    (.of_forall fun p ↦ by
      refine (mfderiv_prod_eq_add_apply (hd p)).trans ?_
      simp [mfderiv_mul_right_mulRightInvariantVectorField])
    (.of_forall fun p ↦ by
      refine (mfderiv_prod_eq_add_apply (hd p)).trans ?_
      simp [mfderiv_mul_left_mulInvariantVectorField])
  rw [Manifold.mlieBracket_prodVectorField_horizontal_vertical
    (GroupLieAlgebra.mdifferentiableAt_mulRightInvariantVectorField X)
    (mdifferentiableAt_mulInvariantVectorField Y), map_zero, one_mul] at h
  exact h.symm

/-- Left- and right-invariant vector fields commute everywhere, with the bracket arguments in the
opposite order. -/
@[simp]
theorem mlieBracket_mulInvariantVectorField_mulRightInvariantVectorField
    (X Y : GroupLieAlgebra I G) :
    mlieBracket I (mulInvariantVectorField X) (mulRightInvariantVectorField Y) = 0 := by
  rw [mlieBracket_swap, mlieBracket_mulRightInvariantVectorField_mulInvariantVectorField, neg_zero]

end Bracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section Complete

variable [CompleteSpace E]
variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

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

/-- Left- and right-invariant scalar differentiation commute at every group point. -/
theorem mvfderiv_mulRightInvariantVectorField_mulInvariantVectorField_commute
    (f : C^∞⟮I, G; ℝ⟯) (g : G) (X Y : GroupLieAlgebra I G) :
    mvfderiv I (tangentToLeftInvariantDerivation Y f) g
        (mulRightInvariantVectorField X g) =
      mvfderiv I (rightInvariantDerivative X f) g
        (mulInvariantVectorField Y g) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let γX : ℝ → G := fun t => mulInvariantExp (I := I) (G := G) (t • X)
  let γY : ℝ → G := fun t => mulInvariantExp (I := I) (G := G) (t • Y)
  let F : ℝ × ℝ → ℝ := fun p => f (γX p.1 * g * γY p.2)
  let LYf := tangentToLeftInvariantDerivation (I := I) (G := G) Y f
  let RXf := rightInvariantDerivative (I := I) X f
  have hF : ContDiff ℝ 2 F :=
    (contDiff_comp_mulInvariantExp_mul_mulInvariantExp f.contMDiff g X Y).of_le
      (by simp)
  -- Identify the two partial derivatives with the invariant directional derivatives.
  have hspaceFun : (fun s => spatialFDeriv (𝕜 := ℝ) F 0 s 1) =
      fun s => LYf (γX s * g) := by
    funext s
    simpa only [LYf, tangentToLeftInvariantDerivation_apply] using
      spatialFDeriv_mulInvariantExp_mul_mulInvariantExp f g X Y s
  have htimeFun : timeFDeriv F 0 =
      fun t => RXf (g * γY t) := by
    funext t
    simpa only [RXf, rightInvariantDerivative_apply] using
      timeFDeriv_mulInvariantExp_mul_mulInvariantExp f g X Y t
  -- Clairaut symmetry equates the derivatives of those two partial-derivative functions.
  have hFmin : ContDiffAt ℝ (minSmoothness ℝ 2) F (0, 0) := by
    simpa using hF.contDiffAt
  have hmixed := deriv_spatialFDeriv_apply (F := F) (x := (0 : ℝ)) (w := (1 : ℝ)) hFmin
  rw [hspaceFun, htimeFun, fderiv_apply_one_eq_deriv] at hmixed
  -- Transport the two one-variable derivatives back to manifold derivatives at `g`.
  have hLY := HasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_mul_zero
    (LYf.contMDiff.mdifferentiable (by simp) g |>.hasMFDerivAt) X
  have hRX := HasMFDerivAt.hasDerivAt_comp_mul_mulInvariantExp_smul_zero
    (RXf.contMDiff.mdifferentiable (by simp) g |>.hasMFDerivAt) Y
  rw [hLY.deriv, hRX.deriv] at hmixed
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact hmixed

end Complete

end TauCeti.Lie
