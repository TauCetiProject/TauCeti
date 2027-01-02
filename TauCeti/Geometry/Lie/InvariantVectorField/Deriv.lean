/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.InvariantVectorField.Commutation
public import TauCeti.Geometry.Manifold.VectorField.Frame.Operations
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Invariant derivatives of functions on a Lie group

Let `G` be a Lie group over a nontrivially normed field, with Lie algebra
`𝔤 = GroupLieAlgebra I G`. For `X` in `𝔤`, a smooth function `f : G → F` into a normed space has two
invariant derivatives, written here for a real Lie group:

* the left differentiation `L_X f (g) = d/dt|₀ f (exp(tX) g)`, the derivative along the
  right-invariant vector field of `X`;
* the right differentiation `R_X f (g) = d/dt|₀ f (g exp(tX))`, the derivative along the
  left-invariant vector field of `X`.

They are `TauCeti.frameDeriv I mulRightInvariantVectorField X f` and
`TauCeti.frameDeriv I mulInvariantVectorField X f`, for the families of all invariant vector fields
indexed by `𝔤`. This file studies them and the iterated derivatives `L_w R_v f` along two words
`w`, `v` in `𝔤` (`TauCeti.invariantDeriv`). Up to the sign in `L_X`, these are the derivatives
`L(u) R(u') f` by monomials `u`, `u'` of the enveloping algebra.

Linearity in `X`, translations and operations on `f` are treated over any nontrivially normed
field. So are brackets, for groups and functions smooth enough for second derivatives to be
symmetric (`minSmoothness`; over `ℝ` and `ℂ`, a `C³` group and a `C²` function). The formulas which
reorder iterated derivatives, such as that for inversion, are stated over `ℝ` and `ℂ`
(`IsRCLikeNormedField`), where smooth functions have the required smoothness. They follow from
`TauCeti.frameDeriv_mulRightInvariantVectorField_mulInvariantVectorField_comm`.

## Main definitions

* `TauCeti.invariantDeriv w v f`: the iterated derivative `L_w R_v f`.

## Main results

* `TauCeti.frameDeriv_mulInvariantVectorField_lie`,
  `TauCeti.frameDeriv_mulRightInvariantVectorField_lie`: `X ↦ R_X` and `X ↦ -L_X` respect brackets.
* `TauCeti.frameDeriv_mulInvariantVectorField_eq_sum_basis`,
  `TauCeti.frameDeriv_mulRightInvariantVectorField_eq_sum_basis`: `R_X f` and `L_X f` are linear in
  `X`, and expand in a basis of the Lie algebra.
* `TauCeti.frameDeriv_mulInvariantVectorField_apply_eq_mulRightInvariantVectorField_adjoint`:
  `R_X f (g) = L_{Ad(g) X} f (g)`, and
  `frameDeriv_frameDeriv_mulInvariantVectorField_apply_eq_mulRightInvariantVectorField_adjoint`:
  `R_X (R_Y f) (g) = L_{Ad(g) Y} (L_{Ad(g) X} f) (g)`.
* `TauCeti.frameDeriv_mulInvariantVectorField_comp_inv`,
  `TauCeti.frameDeriv_mulRightInvariantVectorField_comp_inv`: `R_X (f (·⁻¹)) = -(L_X f) (·⁻¹)` and
  `L_X (f (·⁻¹)) = -(R_X f) (·⁻¹)` for differentiable `f`.
* `TauCeti.invariantDeriv_frameDeriv_mulRightInvariantVectorField`,
  `TauCeti.invariantDeriv_frameDeriv_mulInvariantVectorField`: the derivatives `L_w R_v` of `L_X f`
  and `R_X f`.
* `TauCeti.invariantDeriv_eq_frameDerivWord_frameDerivWord`: iterated left and right differentiation
  commute, `L_w (R_v f) = R_v (L_w f)`.
* `TauCeti.invariantDeriv_comp_mul_right`:
  `L_w R_v (f (· y)) = (L_w R_{Ad(y⁻¹) v} f) (· y)`.
* `TauCeti.invariantDeriv_comp_mul_left`:
  `L_w R_v (f (y ·)) = (L_{Ad(y) w} R_v f) (y ·)`.
* `TauCeti.invariantDeriv_comp_inv`: inversion exchanges left and right differentiation,
  `L_w R_v (f (·⁻¹)) = (L_{-v} R_{-w} f) (·⁻¹)`.
-/

public section

open Function
open scoped ContDiff Manifold

namespace TauCeti

open Lie

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-! ### Linearity in the Lie algebra element -/

section Linear

omit [LieGroup I ∞ G]

/-- Right differentiation is additive in the Lie algebra element: `R_{X + Y} f = R_X f + R_Y f`. -/
theorem frameDeriv_mulInvariantVectorField_add (X Y : GroupLieAlgebra I G) (f : G → F) :
    frameDeriv I mulInvariantVectorField (X + Y) f =
      frameDeriv I mulInvariantVectorField X f + frameDeriv I mulInvariantVectorField Y f :=
  funext fun g ↦ by
    simp only [Pi.add_apply, frameDeriv_apply, mulInvariantVectorField_add, map_add]

/-- Right differentiation is homogeneous in the Lie algebra element: `R_{c X} f = c R_X f`. -/
theorem frameDeriv_mulInvariantVectorField_smul (c : 𝕜) (X : GroupLieAlgebra I G) (f : G → F) :
    frameDeriv I mulInvariantVectorField (c • X) f = c • frameDeriv I mulInvariantVectorField X f :=
  funext fun g ↦ by
    simp only [Pi.smul_apply, frameDeriv_apply, mulInvariantVectorField_smul, map_smul]

/-- Left differentiation is additive in the Lie algebra element: `L_{X + Y} f = L_X f + L_Y f`. -/
theorem frameDeriv_mulRightInvariantVectorField_add (X Y : GroupLieAlgebra I G) (f : G → F) :
    frameDeriv I mulRightInvariantVectorField (X + Y) f =
      frameDeriv I mulRightInvariantVectorField X f +
        frameDeriv I mulRightInvariantVectorField Y f :=
  funext fun g ↦ by
    simp only [Pi.add_apply, frameDeriv_apply, mulRightInvariantVectorField_add, map_add]

/-- Left differentiation is homogeneous in the Lie algebra element: `L_{c X} f = c L_X f`. -/
theorem frameDeriv_mulRightInvariantVectorField_smul (c : 𝕜) (X : GroupLieAlgebra I G)
    (f : G → F) :
    frameDeriv I mulRightInvariantVectorField (c • X) f =
      c • frameDeriv I mulRightInvariantVectorField X f :=
  funext fun g ↦ by
    simp only [Pi.smul_apply, frameDeriv_apply, mulRightInvariantVectorField_smul, map_smul]

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 (GroupLieAlgebra I G))

/-- The right derivative `R_X f` expands in a basis of the Lie algebra. -/
theorem frameDeriv_mulInvariantVectorField_eq_sum_basis (X : GroupLieAlgebra I G) (f : G → F) :
    frameDeriv I mulInvariantVectorField X f =
      ∑ i, b.repr X i • frameDeriv I mulInvariantVectorField (b i) f := by
  have h := map_sum (IsLinearMap.mk' (fun X ↦ frameDeriv I mulInvariantVectorField X f)
    ⟨fun X Y ↦ frameDeriv_mulInvariantVectorField_add X Y f,
      fun c X ↦ frameDeriv_mulInvariantVectorField_smul c X f⟩)
    (fun i ↦ b.repr X i • b i) Finset.univ
  simpa only [b.sum_repr, map_smul, IsLinearMap.mk'_apply] using h

/-- The left derivative `L_X f` expands in a basis of the Lie algebra. -/
theorem frameDeriv_mulRightInvariantVectorField_eq_sum_basis (X : GroupLieAlgebra I G)
    (f : G → F) :
    frameDeriv I mulRightInvariantVectorField X f =
      ∑ i, b.repr X i • frameDeriv I mulRightInvariantVectorField (b i) f := by
  have h := map_sum (IsLinearMap.mk' (fun X ↦ frameDeriv I mulRightInvariantVectorField X f)
    ⟨fun X Y ↦ frameDeriv_mulRightInvariantVectorField_add X Y f,
      fun c X ↦ frameDeriv_mulRightInvariantVectorField_smul c X f⟩)
    (fun i ↦ b.repr X i • b i) Finset.univ
  simpa only [b.sum_repr, map_smul, IsLinearMap.mk'_apply] using h

end Linear

/-! ### Exchanging left and right differentiation -/

section Exchange

omit [LieGroup I ∞ G]
variable [LieGroup I 1 G]

/-- **Right differentiation through the adjoint action**: at each point `g`, the right derivative
along `X` is the left derivative along `Ad(g) X`, for every function `f`. -/
theorem frameDeriv_mulInvariantVectorField_apply_eq_mulRightInvariantVectorField_adjoint
    (X : GroupLieAlgebra I G) (f : G → F) (g : G) :
    frameDeriv I mulInvariantVectorField X f g =
      frameDeriv I mulRightInvariantVectorField (adjointContinuousLinearMap (I := I) g X) f g := by
  rw [frameDeriv_apply, frameDeriv_apply,
    mulInvariantVectorField_eq_mulRightInvariantVectorField_adjoint]

/-- **Inversion exchanges right and left differentiation**: `R_X (f (·⁻¹)) = -(L_X f) (·⁻¹)`. -/
theorem frameDeriv_mulInvariantVectorField_comp_inv {f : G → F}
    (hf : MDifferentiable I 𝓘(𝕜, F) f) (X : GroupLieAlgebra I G) :
    frameDeriv I mulInvariantVectorField X (fun x ↦ f x⁻¹) =
      fun x ↦ -frameDeriv I mulRightInvariantVectorField X f x⁻¹ := by
  have h := frameDeriv_comp (V := mulInvariantVectorField) (V' := mulRightInvariantVectorField)
    (j := X) (j' := (-1 : 𝕜) • X) hf ((contMDiff_inv I 1).mdifferentiable one_ne_zero) fun x ↦ by
      rw [GroupLieAlgebra.mfderiv_inv_mulInvariantVectorField, neg_one_smul,
        mulRightInvariantVectorField_neg, Pi.neg_apply]
  rw [frameDeriv_mulRightInvariantVectorField_smul, neg_one_smul] at h
  simpa only [comp_def, Pi.neg_apply] using h

/-- **Inversion exchanges left and right differentiation**: `L_X (f (·⁻¹)) = -(R_X f) (·⁻¹)`. -/
theorem frameDeriv_mulRightInvariantVectorField_comp_inv {f : G → F}
    (hf : MDifferentiable I 𝓘(𝕜, F) f) (X : GroupLieAlgebra I G) :
    frameDeriv I mulRightInvariantVectorField X (fun x ↦ f x⁻¹) =
      fun x ↦ -frameDeriv I mulInvariantVectorField X f x⁻¹ := by
  have h := frameDeriv_comp (V := mulRightInvariantVectorField) (V' := mulInvariantVectorField)
    (j := X) (j' := (-1 : 𝕜) • X) hf ((contMDiff_inv I 1).mdifferentiable one_ne_zero) fun x ↦ by
      rw [GroupLieAlgebra.mfderiv_inv_mulRightInvariantVectorField, neg_one_smul,
        mulInvariantVectorField_neg, Pi.neg_apply]
  rw [frameDeriv_mulInvariantVectorField_smul, neg_one_smul] at h
  simpa only [comp_def, Pi.neg_apply] using h

/-- **Second right derivatives through the adjoint action**: at each point `g`, the right derivative
along `X` of the right derivative along `Y` is the left derivative along `Ad(g) Y` of the left
derivative along `Ad(g) X`. The order is reversed because left and right derivatives commute. -/
theorem frameDeriv_frameDeriv_mulInvariantVectorField_apply_eq_mulRightInvariantVectorField_adjoint
    [LieGroup I (minSmoothness 𝕜 3) G] [CompleteSpace E] {f : G → F}
    (hf : ContMDiff I 𝓘(𝕜, F) (minSmoothness 𝕜 2) f) (X Y : GroupLieAlgebra I G) (g : G) :
    frameDeriv I mulInvariantVectorField X (frameDeriv I mulInvariantVectorField Y f) g =
      frameDeriv I mulRightInvariantVectorField (adjointContinuousLinearMap (I := I) g Y)
        (frameDeriv I mulRightInvariantVectorField
          (adjointContinuousLinearMap (I := I) g X) f) g := by
  rw [frameDeriv_mulInvariantVectorField_apply_eq_mulRightInvariantVectorField_adjoint,
    frameDeriv_mulRightInvariantVectorField_mulInvariantVectorField_comm _ _ hf,
    frameDeriv_mulInvariantVectorField_apply_eq_mulRightInvariantVectorField_adjoint]

end Exchange

/-! ### Brackets -/

section Bracket

omit [LieGroup I ∞ G]

variable [LieGroup I (minSmoothness 𝕜 3) G] [CompleteSpace E]

/-- **Right differentiation is a representation of the Lie algebra**:
`R_⁅X, Y⁆ f = R_X (R_Y f) - R_Y (R_X f)`. -/
theorem frameDeriv_mulInvariantVectorField_lie (X Y : GroupLieAlgebra I G) {f : G → F}
    (hf : ContMDiff I 𝓘(𝕜, F) (minSmoothness 𝕜 2) f) :
    frameDeriv I mulInvariantVectorField ⁅X, Y⁆ f =
      frameDeriv I mulInvariantVectorField X (frameDeriv I mulInvariantVectorField Y f) -
        frameDeriv I mulInvariantVectorField Y (frameDeriv I mulInvariantVectorField X f) := by
  funext g
  rw [Pi.sub_apply, frameDeriv_apply _ ⁅X, Y⁆, frameDeriv_apply _ X, frameDeriv_apply _ Y,
    funext (frameDeriv_apply mulInvariantVectorField X f),
    funext (frameDeriv_apply mulInvariantVectorField Y f), GroupLieAlgebra.bracket_def,
    mulInvariantVectorField_mlieBracket]
  exact mvfderiv_mlieBracket hf.contMDiffAt le_rfl (mdifferentiableAt_mulInvariantVectorField X)
    (mdifferentiableAt_mulInvariantVectorField Y)

/-- **Left differentiation reverses brackets**: `L_⁅X, Y⁆ f = L_Y (L_X f) - L_X (L_Y f)`. So
`X ↦ -L_X` is a representation of the Lie algebra, the derivative of the left regular
representation `f ↦ f (y⁻¹ ·)`. -/
theorem frameDeriv_mulRightInvariantVectorField_lie (X Y : GroupLieAlgebra I G) {f : G → F}
    (hf : ContMDiff I 𝓘(𝕜, F) (minSmoothness 𝕜 2) f) :
    frameDeriv I mulRightInvariantVectorField ⁅X, Y⁆ f =
      frameDeriv I mulRightInvariantVectorField Y (frameDeriv I mulRightInvariantVectorField X f) -
        frameDeriv I mulRightInvariantVectorField X
          (frameDeriv I mulRightInvariantVectorField Y f) := by
  funext g
  have h := congrFun (GroupLieAlgebra.mlieBracket_mulRightInvariantVectorField X Y) g
  rw [Pi.neg_apply, eq_comm, neg_eq_iff_eq_neg] at h
  rw [Pi.sub_apply, frameDeriv_apply _ ⁅X, Y⁆, frameDeriv_apply _ X, frameDeriv_apply _ Y,
    funext (frameDeriv_apply mulRightInvariantVectorField X f),
    funext (frameDeriv_apply mulRightInvariantVectorField Y f), h, map_neg,
    mvfderiv_mlieBracket hf.contMDiffAt le_rfl
      (GroupLieAlgebra.mdifferentiableAt_mulRightInvariantVectorField X)
      (GroupLieAlgebra.mdifferentiableAt_mulRightInvariantVectorField Y),
    neg_sub]

end Bracket

/-! ### Iterated invariant derivatives -/

/-- The **iterated invariant derivative** `L_w R_v f` of a function on a Lie group along two words
`w = [X₁, …, Xₘ]` and `v = [Y₁, …, Yₙ]` in the Lie algebra, `L_{X₁} ⋯ L_{Xₘ} R_{Y₁} ⋯ R_{Yₙ} f`,
where `L_X f (g) = d/dt|₀ f (exp(tX) g)` and `R_Y f (g) = d/dt|₀ f (g exp(tY))`. -/
noncomputable def invariantDeriv (w v : List (GroupLieAlgebra I G)) (f : G → F) : G → F :=
  frameDerivWord I mulRightInvariantVectorField w (frameDerivWord I mulInvariantVectorField v f)

omit [LieGroup I ∞ G] in
theorem invariantDeriv_def (w v : List (GroupLieAlgebra I G)) (f : G → F) :
    invariantDeriv w v f = frameDerivWord I mulRightInvariantVectorField w
      (frameDerivWord I mulInvariantVectorField v f) :=
  (rfl)

omit [LieGroup I ∞ G] in
@[simp]
theorem invariantDeriv_nil_nil (f : G → F) :
    invariantDeriv (I := I) (G := G) [] [] f = f := by
  simp [invariantDeriv_def]

omit [LieGroup I ∞ G] in
/-- Iterated invariant derivatives of the zero function are zero. -/
@[simp]
theorem invariantDeriv_zero (w v : List (GroupLieAlgebra I G)) :
    invariantDeriv w v (0 : G → F) = 0 := by
  rw [invariantDeriv_def, frameDerivWord_zero, frameDerivWord_zero]

omit [LieGroup I ∞ G] in
theorem invariantDeriv_cons_left (X : GroupLieAlgebra I G) (w v : List (GroupLieAlgebra I G))
    (f : G → F) :
    invariantDeriv (X :: w) v f =
      frameDeriv I mulRightInvariantVectorField X (invariantDeriv w v f) := by
  simp [invariantDeriv_def]

omit [LieGroup I ∞ G] in
/-- With no left derivatives, `R_{Y :: v} f = R_Y (R_v f)` for every function `f`; compare
`TauCeti.invariantDeriv_cons_right`, which allows left derivatives but needs `f` smooth. -/
theorem invariantDeriv_nil_cons (Y : GroupLieAlgebra I G) (v : List (GroupLieAlgebra I G))
    (f : G → F) :
    invariantDeriv [] (Y :: v) f =
      frameDeriv I mulInvariantVectorField Y (invariantDeriv [] v f) := by
  simp [invariantDeriv_def]

omit [LieGroup I ∞ G] in
/-- The derivative `L_w R_v` of a right derivative `R_X f`. -/
theorem invariantDeriv_frameDeriv_mulInvariantVectorField (w v : List (GroupLieAlgebra I G))
    (X : GroupLieAlgebra I G) (f : G → F) :
    invariantDeriv w v (frameDeriv I mulInvariantVectorField X f) =
      invariantDeriv w (v ++ [X]) f := by
  simp [invariantDeriv_def, frameDerivWord_append]

omit [LieGroup I ∞ G] in
/-- Iterated invariant derivatives do not enlarge the topological support. -/
theorem tsupport_invariantDeriv_subset (w v : List (GroupLieAlgebra I G)) (f : G → F) :
    tsupport (invariantDeriv w v f) ⊆ tsupport f :=
  (tsupport_frameDerivWord_subset _ w _).trans (tsupport_frameDerivWord_subset _ v f)

section Smooth

variable {f : G → F} (hf : ContMDiff I 𝓘(𝕜, F) ∞ f) (w v : List (GroupLieAlgebra I G))
include hf

/-- Iterated invariant derivatives of a smooth function are smooth. -/
theorem _root_.ContMDiff.invariantDeriv : ContMDiff I 𝓘(𝕜, F) ∞ (invariantDeriv w v f) :=
  (hf.frameDerivWord contMDiff_mulInvariantVectorField_infty v).frameDerivWord
    contMDiff_mulRightInvariantVectorField_infty w

theorem invariantDeriv_add {f' : G → F} (hf' : ContMDiff I 𝓘(𝕜, F) ∞ f') :
    invariantDeriv w v (f + f') = invariantDeriv w v f + invariantDeriv w v f' := by
  have hL := contMDiff_mulInvariantVectorField_infty (I := I) (G := G)
  simp only [invariantDeriv_def]
  rw [frameDerivWord_add hL v hf hf',
    frameDerivWord_add contMDiff_mulRightInvariantVectorField_infty w (hf.frameDerivWord hL v)
      (hf'.frameDerivWord hL v)]

theorem invariantDeriv_sub {f' : G → F} (hf' : ContMDiff I 𝓘(𝕜, F) ∞ f') :
    invariantDeriv w v (f - f') = invariantDeriv w v f - invariantDeriv w v f' := by
  have hL := contMDiff_mulInvariantVectorField_infty (I := I) (G := G)
  simp only [invariantDeriv_def]
  rw [frameDerivWord_sub hL v hf hf',
    frameDerivWord_sub contMDiff_mulRightInvariantVectorField_infty w (hf.frameDerivWord hL v)
      (hf'.frameDerivWord hL v)]

/-- Iterated invariant derivatives commute with postcomposition with a continuous linear map. -/
theorem invariantDeriv_clm_comp (L : F →L[𝕜] F') :
    invariantDeriv w v (L ∘ f) = L ∘ invariantDeriv w v f := by
  have hL := contMDiff_mulInvariantVectorField_infty (I := I) (G := G)
  rw [invariantDeriv_def, frameDerivWord_clm_comp hL v L hf,
    frameDerivWord_clm_comp contMDiff_mulRightInvariantVectorField_infty w L
      (hf.frameDerivWord hL v), invariantDeriv_def]

/-- Iterated invariant derivatives commute with multiplication by a constant. -/
theorem invariantDeriv_const_smul {R : Type*} [Monoid R] [DistribMulAction R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] (c : R) :
    invariantDeriv w v (c • f) = c • invariantDeriv w v f := by
  have hL := contMDiff_mulInvariantVectorField_infty (I := I) (G := G)
  rw [invariantDeriv_def, frameDerivWord_const_smul hL v c hf,
    frameDerivWord_const_smul contMDiff_mulRightInvariantVectorField_infty w c
      (hf.frameDerivWord hL v), invariantDeriv_def]

/-! ### Translations -/

/-- **Invariant derivatives of a right translate**:
`L_w R_v (f (· y)) = (L_w R_{Ad(y⁻¹) v} f) (· y)`. -/
theorem invariantDeriv_comp_mul_right (y : G) :
    invariantDeriv w v (fun x ↦ f (x * y)) = fun x ↦
      invariantDeriv w (v.map (adjointContinuousLinearMap (I := I) y⁻¹)) f (x * y) := by
  have h := frameDerivWord_frameDerivWord_comp contMDiff_mulRightInvariantVectorField_infty
    contMDiff_mulInvariantVectorField_infty id (adjointContinuousLinearMap (I := I) y⁻¹) hf
    (fun x ↦ mdifferentiableAt_mul_right (a := y))
    (fun X x ↦ mfderiv_mul_right_mulRightInvariantVectorField X x y)
    (fun X x ↦ mfderiv_mul_right_mulInvariantVectorField y x X) w v
  simpa only [List.map_id, comp_def, ← invariantDeriv_def] using h

/-- **Invariant derivatives of a left translate**:
`L_w R_v (f (y ·)) = (L_{Ad(y) w} R_v f) (y ·)`. -/
theorem invariantDeriv_comp_mul_left (y : G) :
    invariantDeriv w v (fun x ↦ f (y * x)) = fun x ↦
      invariantDeriv (w.map (adjointContinuousLinearMap (I := I) y)) v f (y * x) := by
  have h := frameDerivWord_frameDerivWord_comp contMDiff_mulRightInvariantVectorField_infty
    contMDiff_mulInvariantVectorField_infty (adjointContinuousLinearMap (I := I) y) id hf
    (fun x ↦ mdifferentiableAt_mul_left (a := y))
    (fun X x ↦ mfderiv_mul_left_mulRightInvariantVectorField y x X)
    (fun X x ↦ mfderiv_mul_left_mulInvariantVectorField y x X) w v
  simpa only [List.map_id, comp_def, ← invariantDeriv_def] using h

end Smooth

/-! ### Iterated left and right differentiation commute -/

section Commute

variable [IsRCLikeNormedField 𝕜] [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {f : G → F} (hf : ContMDiff I 𝓘(𝕜, F) ∞ f) (w v : List (GroupLieAlgebra I G))
include hf

/-- Iterated left differentiation commutes with right differentiation:
`L_w (R_Y f) = R_Y (L_w f)`. -/
theorem frameDerivWord_mulRightInvariantVectorField_frameDeriv
    (Y : GroupLieAlgebra I G) :
    frameDerivWord I mulRightInvariantVectorField w (frameDeriv I mulInvariantVectorField Y f) =
      frameDeriv I mulInvariantVectorField Y
        (frameDerivWord I mulRightInvariantVectorField w f) := by
  induction w with
  | nil => simp
  | cons X w ih =>
    rw [frameDerivWord_cons, ih, frameDerivWord_cons,
      frameDeriv_mulRightInvariantVectorField_mulInvariantVectorField_comm X Y
        ((hf.frameDerivWord contMDiff_mulRightInvariantVectorField_infty w).of_le
          (by simp [minSmoothness_of_isRCLikeNormedField]))]

/-- **Iterated left and right differentiation commute**: `L_w (R_v f) = R_v (L_w f)`. -/
theorem invariantDeriv_eq_frameDerivWord_frameDerivWord :
    invariantDeriv w v f = frameDerivWord I mulInvariantVectorField v
      (frameDerivWord I mulRightInvariantVectorField w f) := by
  rw [invariantDeriv_def]
  induction v with
  | nil => simp
  | cons Y v ih =>
    rw [frameDerivWord_cons, frameDerivWord_cons, ← ih,
      frameDerivWord_mulRightInvariantVectorField_frameDeriv
        (hf.frameDerivWord contMDiff_mulInvariantVectorField_infty v)]

theorem invariantDeriv_cons_right (Y : GroupLieAlgebra I G) :
    invariantDeriv w (Y :: v) f =
      frameDeriv I mulInvariantVectorField Y (invariantDeriv w v f) := by
  rw [invariantDeriv_eq_frameDerivWord_frameDerivWord hf, frameDerivWord_cons,
    invariantDeriv_eq_frameDerivWord_frameDerivWord hf]

/-- The derivative `L_w R_v` of a left derivative `L_X f`. -/
theorem invariantDeriv_frameDeriv_mulRightInvariantVectorField
    (X : GroupLieAlgebra I G) :
    invariantDeriv w v (frameDeriv I mulRightInvariantVectorField X f) =
      invariantDeriv (w ++ [X]) v f := by
  rw [invariantDeriv_eq_frameDerivWord_frameDerivWord
      (hf.frameDeriv contMDiff_mulRightInvariantVectorField_infty X),
    invariantDeriv_eq_frameDerivWord_frameDerivWord hf, frameDerivWord_append,
    frameDerivWord_cons, frameDerivWord_nil]

/-! ### Inversion -/

/-- **Inversion exchanges left and right differentiation**:
`L_w R_v (f (·⁻¹)) = (L_{-v} R_{-w} f) (·⁻¹)`, where `-w` is the word of the negatives of the
letters of `w`. -/
theorem invariantDeriv_comp_inv :
    invariantDeriv w v (fun x ↦ f x⁻¹) =
      fun x ↦ invariantDeriv (v.map (-·)) (w.map (-·)) f x⁻¹ := by
  have h := frameDerivWord_frameDerivWord_comp (V := mulRightInvariantVectorField)
    (W := mulInvariantVectorField) contMDiff_mulInvariantVectorField_infty
    contMDiff_mulRightInvariantVectorField_infty (-·) (-·) hf
    ((contMDiff_inv I ∞).mdifferentiable (by simp))
    (fun X x ↦ by simp [GroupLieAlgebra.mfderiv_inv_mulRightInvariantVectorField,
      mulInvariantVectorField_neg])
    (fun X x ↦ by simp [GroupLieAlgebra.mfderiv_inv_mulInvariantVectorField,
      mulRightInvariantVectorField_neg]) w v
  simpa only [comp_def, ← invariantDeriv_def,
    ← invariantDeriv_eq_frameDerivWord_frameDerivWord hf] using h

end Commute

end General

end TauCeti
