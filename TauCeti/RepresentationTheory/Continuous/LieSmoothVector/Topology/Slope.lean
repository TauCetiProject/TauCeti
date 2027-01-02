/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Action
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Orbit.SmoothWord

/-!
# Difference quotients in the space of smooth vectors

Let `π` be a continuous representation of a Lie group on a normed space and `X` a finite family
spanning the Lie algebra. For a smooth vector `v` and an element `Y` of the Lie algebra, the
difference quotients `t⁻¹ (π(exp (t Y)) v - v)` converge to `dπ(Y) v` in the topology of
`LieSmoothSpace I π X`, which is given by the norms of all derivatives of `v` along words in `X`.

So for every word `w` the derivative of `t ↦ dπ(X_w) π(exp (t Y)) v` at `0` has to be
`dπ(X_w) dπ(Y) v`. This follows by induction on `w`, since the mixed partial derivatives of
`(t, s) ↦ π(exp (s X_i)) dπ(X_w) π(exp (t Y)) v` at `0` agree.

## Main results

* `ContRepresentation.LieSmoothSpace.tendsto_slope_contRepresentation`: the convergence.
-/

open Filter Topology
open scoped ContDiff Manifold

namespace ContRepresentation.LieSmoothSpace

open TauCeti TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {ι : Type*}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- `(t, s) ↦ π(exp (s Z)) dπ(X_w) π(exp (t Y)) v` is smooth. -/
private theorem contDiff_apply_wordAction_lieSmoothVectorsAction
    (X : ι → LeftInvariantDerivation I G) (Y Z : LeftInvariantDerivation I G) (w : List ι)
    (v : lieSmoothVectors I π) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ π (lieExp (p.2 • Z))
      (wordAction I π X w (lieSmoothVectorsAction I π (lieExp (p.1 • Y)) v) : V) := by
  have hY : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ ↦ lieExp (p.1 • Y) :=
    Y.contMDiff_lieExp_smul.comp contDiff_fst.contMDiff
  have hZ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ ↦ lieExp (p.2 • Z) :=
    Z.contMDiff_lieExp_smul.comp contDiff_snd.contMDiff
  refine contMDiff_iff_contDiff.1 ((contMDiff_apply_comp_wordAction (π := π) (hZ.mul hY)
    (fun j ↦ contMDiff_Ad_apply.comp (hY.inv.prodMk (contMDiff_const (c := X j)))) v w 1).congr
      fun p ↦ ?_)
  rw [coe_wordAction_lieSmoothVectorsAction_apply, ← mul_apply_eq_comp, ← map_mul]
  simp

/-- `dπ(X_w) dπ(Y) v` is the derivative of `t ↦ dπ(X_w) π(exp (t Y)) v` at `0`, for the norm of
`V`. -/
private theorem hasDerivAt_wordAction_lieSmoothVectorsAction
    (X : ι → LeftInvariantDerivation I G) (Y : LeftInvariantDerivation I G) (w : List ι)
    (v : lieSmoothVectors I π) :
    HasDerivAt (fun t : ℝ ↦
        (wordAction I π X w (lieSmoothVectorsAction I π (lieExp (t • Y)) v) : V))
      (wordAction I π X w (lieSmoothVectorsDerivative I π Y v) : V) 0 := by
  have hsmooth (u : lieSmoothVectors I π) := (mem_lieSmoothVectors I π).1 u.property
  induction w with
  | nil => simpa using (hsmooth v).hasDerivAt_lieDerivative Y
  | cons i w ih =>
    have hd : DifferentiableAt ℝ (fun t : ℝ ↦ (wordAction I π X (i :: w)
        (lieSmoothVectorsAction I π (lieExp (t • Y)) v) : V)) 0 :=
      ((contMDiff_wordAction_lieSmoothVectorsAction_apply X v (i :: w)).comp
        Y.contMDiff_lieExp_smul).contDiff.differentiable (by simp) 0
    -- The derivative along `X i` is the derivative in `s` of `π(exp (s X_i))`.
    have hi (u : lieSmoothVectors I π) : deriv (fun s : ℝ ↦ π (lieExp (s • X i))
        (wordAction I π X w u : V)) 0 = (wordAction I π X (i :: w) u : V) := by
      rw [((hsmooth _).hasDerivAt_lieDerivative (X i)).deriv, wordAction_cons, mul_apply_eq_comp,
        coe_lieSmoothVectorsDerivative_apply]
    have ht (s : ℝ) := (((π (lieExp (s • X i))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) ih).deriv
    have h := deriv_deriv_comm
      (contDiff_apply_wordAction_lieSmoothVectorsAction X Y (X i) w v |>.contDiffAt (x := (0, 0))
        |>.of_le (by simp))
    simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] at ht
    simp only [hi, ht] at h
    exact h ▸ hd.hasDerivAt

omit [T2Space G] in
/-- **Smooth vectors are differentiable for the topology of the smooth vectors.** Let `π` be a
continuous representation on a normed space and `X` a family spanning the Lie algebra. For every
smooth vector `v` and every `Y` in the Lie algebra, the difference quotients
`t⁻¹ (π(exp (t Y)) v - v)` converge to `dπ(Y) v` for the word seminorms of `X`, not only in the norm
of `V`. -/
public theorem tendsto_slope_contRepresentation [Fintype ι] {X : ι → LeftInvariantDerivation I G}
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (Y : LeftInvariantDerivation I G)
    (v : LieSmoothSpace I π X) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    Tendsto (fun t : ℝ ↦ t⁻¹ • (contRepresentation I π X hX (lieExp (t • Y)) v - v)) (𝓝[≠] 0)
      (𝓝 (derivative I π X Y (hX ▸ Submodule.mem_top) v)) := by
  intro _
  refine tendsto_nhds_of_forall_tendsto_wordAction fun w ↦ ?_
  rw [toSmooth_derivative]
  refine (hasDerivAt_iff_tendsto_slope_zero.1
    (hasDerivAt_wordAction_lieSmoothVectorsAction X Y w v.toSmooth)).congr fun t ↦ ?_
  simp [LinearMap.map_smul_of_tower]

end ContRepresentation.LieSmoothSpace
