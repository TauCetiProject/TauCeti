/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.InvariantVectorField.Commutation
public import TauCeti.Geometry.Manifold.VectorField.Frame.Operations
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Invariant derivatives of functions on a Lie group

Let `G` be a real Lie group with Lie algebra `𝔤 = GroupLieAlgebra I G`. For `X` in `𝔤`, a smooth
function `f : G → F` into a normed space has two invariant derivatives:

* the left differentiation `L_X f (g) = d/dt|₀ f (exp(tX) g)`, the derivative along the
  right-invariant vector field of `X`;
* the right differentiation `R_X f (g) = d/dt|₀ f (g exp(tX))`, the derivative along the
  left-invariant vector field of `X`.

They are `TauCeti.frameDeriv I mulRightInvariantVectorField X f` and
`TauCeti.frameDeriv I mulInvariantVectorField X f`, for the families of all invariant vector fields
indexed by `𝔤`. This file proves that they commute, and studies the iterated derivatives
`L_w R_v f` along two words `w`, `v` in `𝔤` (`TauCeti.invariantDeriv`). Up to the sign in `L_X`,
these are the derivatives `L(u) R(u') f` by monomials `u`, `u'` of the enveloping algebra.

## Main definitions

* `TauCeti.invariantDeriv w v f`: the iterated derivative `L_w R_v f`.

## Main results

* `TauCeti.frameDeriv_mulRightInvariantVectorField_mulInvariantVectorField_comm`: left and right
  differentiation of a smooth function commute, `L_X (R_Y f) = R_Y (L_X f)`.
* `TauCeti.frameDeriv_mulInvariantVectorField_lie`,
  `TauCeti.frameDeriv_mulRightInvariantVectorField_lie`: `X ↦ R_X` and `X ↦ -L_X` respect brackets.
* `TauCeti.frameDeriv_mulInvariantVectorField_eq_sum_basis`,
  `TauCeti.frameDeriv_mulRightInvariantVectorField_eq_sum_basis`: `R_X f` and `L_X f` are linear in
  `X`, and expand in a basis of the Lie algebra.
* `TauCeti.invariantDeriv_frameDeriv_mulRightInvariantVectorField`,
  `TauCeti.invariantDeriv_frameDeriv_mulInvariantVectorField`: the derivatives `L_w R_v` of `L_X f`
  and `R_X f`.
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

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
theorem frameDeriv_mulInvariantVectorField_smul (c : ℝ) (X : GroupLieAlgebra I G) (f : G → F) :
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
theorem frameDeriv_mulRightInvariantVectorField_smul (c : ℝ) (X : GroupLieAlgebra I G)
    (f : G → F) :
    frameDeriv I mulRightInvariantVectorField (c • X) f =
      c • frameDeriv I mulRightInvariantVectorField X f :=
  funext fun g ↦ by
    simp only [Pi.smul_apply, frameDeriv_apply, mulRightInvariantVectorField_smul, map_smul]

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (GroupLieAlgebra I G))

/-- A linear family of functions on `G` indexed by the Lie algebra expands in a basis. -/
private theorem eq_sum_basis_of_linear {D : GroupLieAlgebra I G → G → F}
    (hadd : ∀ X Y, D (X + Y) = D X + D Y) (hsmul : ∀ (c : ℝ) X, D (c • X) = c • D X)
    (X : GroupLieAlgebra I G) : D X = ∑ i, b.repr X i • D (b i) := by
  let L : GroupLieAlgebra I G →ₗ[ℝ] G → F := { toFun := D, map_add' := hadd, map_smul' := hsmul }
  have h := map_sum L (fun i ↦ b.repr X i • b i) Finset.univ
  simp only [b.sum_repr, map_smul] at h
  exact h

/-- The right derivative `R_X f` expands in a basis of the Lie algebra. -/
theorem frameDeriv_mulInvariantVectorField_eq_sum_basis (X : GroupLieAlgebra I G) (f : G → F) :
    frameDeriv I mulInvariantVectorField X f =
      ∑ i, b.repr X i • frameDeriv I mulInvariantVectorField (b i) f :=
  eq_sum_basis_of_linear b (D := fun X ↦ frameDeriv I mulInvariantVectorField X f)
    (fun X Y ↦ frameDeriv_mulInvariantVectorField_add X Y f)
    (fun c X ↦ frameDeriv_mulInvariantVectorField_smul c X f) X

/-- The left derivative `L_X f` expands in a basis of the Lie algebra. -/
theorem frameDeriv_mulRightInvariantVectorField_eq_sum_basis (X : GroupLieAlgebra I G)
    (f : G → F) :
    frameDeriv I mulRightInvariantVectorField X f =
      ∑ i, b.repr X i • frameDeriv I mulRightInvariantVectorField (b i) f :=
  eq_sum_basis_of_linear b (D := fun X ↦ frameDeriv I mulRightInvariantVectorField X f)
    (fun X Y ↦ frameDeriv_mulRightInvariantVectorField_add X Y f)
    (fun c X ↦ frameDeriv_mulRightInvariantVectorField_smul c X f) X

end Linear

/-! ### Left and right differentiation commute -/

/-- **Left and right differentiation of a smooth function commute**: `L_X (R_Y f) = R_Y (L_X f)`.
This is `TauCeti.Lie.mvfderiv_mulRightInvariantVectorField_mulInvariantVectorField_commute` for
functions with values in a normed space. -/
theorem frameDeriv_mulRightInvariantVectorField_mulInvariantVectorField_comm [CompleteSpace E]
    (X Y : GroupLieAlgebra I G) {f : G → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    frameDeriv I mulRightInvariantVectorField X (frameDeriv I mulInvariantVectorField Y f) =
      frameDeriv I mulInvariantVectorField Y (frameDeriv I mulRightInvariantVectorField X f) := by
  have hR := hf.frameDeriv (I := I) (M := G)
    (V := mulRightInvariantVectorField) contMDiff_mulRightInvariantVectorField_infty X
  have hL := hf.frameDeriv (I := I) (M := G)
    (V := mulInvariantVectorField) contMDiff_mulInvariantVectorField_infty Y
  funext g
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun L ↦ ?_
  -- After a real linear functional `L` this is the statement for the real function `L ∘ f`.
  let φ : C^∞⟮I, G; ℝ⟯ := ⟨L ∘ f, L.contMDiff.comp hf⟩
  have h := Lie.mvfderiv_mulRightInvariantVectorField_mulInvariantVectorField_commute φ g X Y
  have h₁ : ⇑(tangentToLeftInvariantDerivation Y φ) =
      L ∘ frameDeriv I mulInvariantVectorField Y f := funext fun x ↦ by
    rw [tangentToLeftInvariantDerivation_apply, ← frameDeriv_apply mulInvariantVectorField Y]
    exact congrFun (frameDeriv_clm_comp _ Y L (hf.mdifferentiable (by simp))) x
  have h₂ : ⇑(rightInvariantDerivative X φ) =
      L ∘ frameDeriv I mulRightInvariantVectorField X f := funext fun x ↦ by
    rw [rightInvariantDerivative_apply, ← frameDeriv_apply mulRightInvariantVectorField X]
    exact congrFun (frameDeriv_clm_comp _ X L (hf.mdifferentiable (by simp))) x
  rw [h₁, h₂, ← frameDeriv_apply mulRightInvariantVectorField X,
    ← frameDeriv_apply mulInvariantVectorField Y] at h
  exact (congrFun (frameDeriv_clm_comp _ X L (hL.mdifferentiable (by simp))) g).symm.trans
    (h.trans (congrFun (frameDeriv_clm_comp _ Y L (hR.mdifferentiable (by simp))) g))

/-! ### Brackets -/

section Bracket

variable [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Right differentiation is a representation of the Lie algebra**:
`R_⁅X, Y⁆ f = R_X (R_Y f) - R_Y (R_X f)`. -/
theorem frameDeriv_mulInvariantVectorField_lie (X Y : GroupLieAlgebra I G) {f : G → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    frameDeriv I mulInvariantVectorField ⁅X, Y⁆ f =
      frameDeriv I mulInvariantVectorField X (frameDeriv I mulInvariantVectorField Y f) -
        frameDeriv I mulInvariantVectorField Y (frameDeriv I mulInvariantVectorField X f) := by
  funext g
  rw [Pi.sub_apply, frameDeriv_apply _ ⁅X, Y⁆, frameDeriv_apply _ X, frameDeriv_apply _ Y,
    funext (frameDeriv_apply mulInvariantVectorField X f),
    funext (frameDeriv_apply mulInvariantVectorField Y f), GroupLieAlgebra.bracket_def,
    mulInvariantVectorField_mlieBracket]
  exact mvfderiv_mlieBracket hf.contMDiffAt (by simp)
    ((contMDiff_mulInvariantVectorField_infty X).mdifferentiable (by simp)).mdifferentiableAt
    ((contMDiff_mulInvariantVectorField_infty Y).mdifferentiable (by simp)).mdifferentiableAt

/-- **Left differentiation reverses brackets**: `L_⁅X, Y⁆ f = L_Y (L_X f) - L_X (L_Y f)`. So
`X ↦ -L_X` is a representation of the Lie algebra, the derivative of the left regular
representation `f ↦ f (y⁻¹ ·)`. -/
theorem frameDeriv_mulRightInvariantVectorField_lie (X Y : GroupLieAlgebra I G) {f : G → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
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
    mvfderiv_mlieBracket hf.contMDiffAt (by simp)
    ((contMDiff_mulRightInvariantVectorField_infty X).mdifferentiable (by simp)).mdifferentiableAt
    ((contMDiff_mulRightInvariantVectorField_infty Y).mdifferentiable (by simp)).mdifferentiableAt,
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
theorem invariantDeriv_cons_left (X : GroupLieAlgebra I G) (w v : List (GroupLieAlgebra I G))
    (f : G → F) :
    invariantDeriv (X :: w) v f =
      frameDeriv I mulRightInvariantVectorField X (invariantDeriv w v f) := by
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

variable {f : G → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (w v : List (GroupLieAlgebra I G))
include hf

/-- Iterated invariant derivatives of a smooth function are smooth. -/
theorem _root_.ContMDiff.invariantDeriv : ContMDiff I 𝓘(ℝ, F) ∞ (invariantDeriv w v f) :=
  (hf.frameDerivWord contMDiff_mulInvariantVectorField_infty v).frameDerivWord
    contMDiff_mulRightInvariantVectorField_infty w

theorem invariantDeriv_add {f' : G → F} (hf' : ContMDiff I 𝓘(ℝ, F) ∞ f') :
    invariantDeriv w v (f + f') = invariantDeriv w v f + invariantDeriv w v f' := by
  have hL := contMDiff_mulInvariantVectorField_infty (I := I) (G := G)
  simp only [invariantDeriv_def]
  rw [frameDerivWord_add hL v hf hf',
    frameDerivWord_add contMDiff_mulRightInvariantVectorField_infty w (hf.frameDerivWord hL v)
      (hf'.frameDerivWord hL v)]

theorem invariantDeriv_sub {f' : G → F} (hf' : ContMDiff I 𝓘(ℝ, F) ∞ f') :
    invariantDeriv w v (f - f') = invariantDeriv w v f - invariantDeriv w v f' := by
  have hL := contMDiff_mulInvariantVectorField_infty (I := I) (G := G)
  simp only [invariantDeriv_def]
  rw [frameDerivWord_sub hL v hf hf',
    frameDerivWord_sub contMDiff_mulRightInvariantVectorField_infty w (hf.frameDerivWord hL v)
      (hf'.frameDerivWord hL v)]

/-- Iterated invariant derivatives commute with postcomposition with a continuous linear map. -/
theorem invariantDeriv_clm_comp (L : F →L[ℝ] F') :
    invariantDeriv w v (L ∘ f) = L ∘ invariantDeriv w v f := by
  have hL := contMDiff_mulInvariantVectorField_infty (I := I) (G := G)
  rw [invariantDeriv_def, frameDerivWord_clm_comp hL v L hf,
    frameDerivWord_clm_comp contMDiff_mulRightInvariantVectorField_infty w L
      (hf.frameDerivWord hL v), invariantDeriv_def]

/-- Iterated invariant derivatives commute with multiplication by a constant. -/
theorem invariantDeriv_const_smul {R : Type*} [Monoid R] [DistribMulAction R F]
    [SMulCommClass ℝ R F] [ContinuousConstSMul R F] (c : R) :
    invariantDeriv w v (c • f) = c • invariantDeriv w v f :=
  invariantDeriv_clm_comp hf w v (c • ContinuousLinearMap.id ℝ F)

/-- Iterated left differentiation commutes with right differentiation:
`L_w (R_Y f) = R_Y (L_w f)`. -/
theorem frameDerivWord_mulRightInvariantVectorField_frameDeriv [CompleteSpace E]
    (Y : GroupLieAlgebra I G) :
    frameDerivWord I mulRightInvariantVectorField w (frameDeriv I mulInvariantVectorField Y f) =
      frameDeriv I mulInvariantVectorField Y
        (frameDerivWord I mulRightInvariantVectorField w f) := by
  induction w with
  | nil => simp
  | cons X w ih =>
    rw [frameDerivWord_cons, ih, frameDerivWord_cons,
      frameDeriv_mulRightInvariantVectorField_mulInvariantVectorField_comm X Y
        (hf.frameDerivWord contMDiff_mulRightInvariantVectorField_infty w)]

/-- **Iterated left and right differentiation commute**: `L_w (R_v f) = R_v (L_w f)`. -/
theorem invariantDeriv_eq_frameDerivWord_frameDerivWord [CompleteSpace E] :
    invariantDeriv w v f = frameDerivWord I mulInvariantVectorField v
      (frameDerivWord I mulRightInvariantVectorField w f) := by
  rw [invariantDeriv_def]
  induction v with
  | nil => simp
  | cons Y v ih =>
    rw [frameDerivWord_cons, frameDerivWord_cons, ← ih,
      frameDerivWord_mulRightInvariantVectorField_frameDeriv
        (hf.frameDerivWord contMDiff_mulInvariantVectorField_infty v)]

theorem invariantDeriv_cons_right [CompleteSpace E] (Y : GroupLieAlgebra I G) :
    invariantDeriv w (Y :: v) f =
      frameDeriv I mulInvariantVectorField Y (invariantDeriv w v f) := by
  rw [invariantDeriv_eq_frameDerivWord_frameDerivWord hf, frameDerivWord_cons,
    invariantDeriv_eq_frameDerivWord_frameDerivWord hf]

/-- The derivative `L_w R_v` of a left derivative `L_X f`. -/
theorem invariantDeriv_frameDeriv_mulRightInvariantVectorField [CompleteSpace E]
    (X : GroupLieAlgebra I G) :
    invariantDeriv w v (frameDeriv I mulRightInvariantVectorField X f) =
      invariantDeriv (w ++ [X]) v f := by
  rw [invariantDeriv_eq_frameDerivWord_frameDerivWord
      (hf.frameDeriv contMDiff_mulRightInvariantVectorField_infty X),
    invariantDeriv_eq_frameDerivWord_frameDerivWord hf, frameDerivWord_append,
    frameDerivWord_cons, frameDerivWord_nil]

/-! ### Translations and inversion -/

/-- **Invariant derivatives of a right translate**:
`L_w R_v (f (· y)) = (L_w R_{Ad(y⁻¹) v} f) (· y)`. -/
theorem invariantDeriv_comp_mul_right (y : G) :
    invariantDeriv w v (fun x ↦ f (x * y)) = fun x ↦
      invariantDeriv w (v.map (adjointContinuousLinearMap (I := I) y⁻¹)) f (x * y) := by
  have hL := contMDiff_mulInvariantVectorField_infty (I := I) (G := G)
  have hy : MDifferentiable I I (· * y) := fun x ↦ mdifferentiableAt_mul_right
  have h₁ := frameDerivWord_comp hL (adjointContinuousLinearMap (I := I) y⁻¹) hf hy
    (fun X x ↦ mfderiv_mul_right_mulInvariantVectorField y x X) v
  have h₂ := frameDerivWord_comp contMDiff_mulRightInvariantVectorField_infty id
    (hf.frameDerivWord hL (v.map (adjointContinuousLinearMap (I := I) y⁻¹))) hy
    (fun X x ↦ mfderiv_mul_right_mulRightInvariantVectorField X x y) w
  rw [List.map_id] at h₂
  exact (congrArg _ h₁).trans h₂

/-- **Invariant derivatives of a left translate**:
`L_w R_v (f (y ·)) = (L_{Ad(y) w} R_v f) (y ·)`. -/
theorem invariantDeriv_comp_mul_left (y : G) :
    invariantDeriv w v (fun x ↦ f (y * x)) = fun x ↦
      invariantDeriv (w.map (adjointContinuousLinearMap (I := I) y)) v f (y * x) := by
  have hL := contMDiff_mulInvariantVectorField_infty (I := I) (G := G)
  have hy : MDifferentiable I I (y * ·) := fun x ↦ mdifferentiableAt_mul_left
  have h₁ := frameDerivWord_comp hL id hf hy
    (fun X x ↦ mfderiv_mul_left_mulInvariantVectorField y x X) v
  rw [List.map_id] at h₁
  have : ContMDiffSMul I I 1 G G := ⟨contMDiff_mul I 1⟩
  have h₂ := frameDerivWord_comp contMDiff_mulRightInvariantVectorField_infty
    (adjointContinuousLinearMap (I := I) y) (hf.frameDerivWord hL v) hy
    (fun X x ↦ by
      -- For `G` acting on itself by left multiplication, right-invariant fields are fundamental
      -- vector fields, which left multiplication by `y` transports through `Ad(y)`.
      have h := mfderiv_smul_fundamentalVectorField (M := G) (I' := I) y X x
      rwa [fundamentalVectorField_eq_mulRightInvariantVectorField,
        fundamentalVectorField_eq_mulRightInvariantVectorField] at h) w
  exact (congrArg _ h₁).trans h₂

/-- **Inversion exchanges left and right differentiation**:
`L_w R_v (f (·⁻¹)) = (L_{-v} R_{-w} f) (·⁻¹)`, where `-w` is the word of the negatives of the
letters of `w`. -/
theorem invariantDeriv_comp_inv [CompleteSpace E] :
    invariantDeriv w v (fun x ↦ f x⁻¹) =
      fun x ↦ invariantDeriv (v.map (-·)) (w.map (-·)) f x⁻¹ := by
  have hR := contMDiff_mulRightInvariantVectorField_infty (I := I) (G := G)
  have hi : MDifferentiable I I (fun x : G ↦ x⁻¹) :=
    (contMDiff_inv I ∞).mdifferentiable (by simp)
  have hneg (X : GroupLieAlgebra I G) (x : G) :
      mfderiv I I (fun x : G ↦ x⁻¹) x (mulInvariantVectorField X x) =
        mulRightInvariantVectorField (-X) x⁻¹ := by
    rw [GroupLieAlgebra.mfderiv_inv_mulInvariantVectorField, mulRightInvariantVectorField_apply,
      mulRightInvariantVectorField_apply, map_neg]
    rfl
  have hneg' (X : GroupLieAlgebra I G) (x : G) :
      mfderiv I I (fun x : G ↦ x⁻¹) x (mulRightInvariantVectorField X x) =
        mulInvariantVectorField (-X) x⁻¹ := by
    -- Apply the derivative of inversion at `x` to `hneg (-X) x⁻¹`: inversion is an involution.
    have h := hneg (-X) x⁻¹
    rw [neg_neg, inv_inv] at h
    have hid : (fun x : G ↦ x⁻¹) ∘ (fun x : G ↦ x⁻¹) = id := funext inv_inv
    have hc := mfderiv_comp_apply_of_eq x⁻¹ (hi x) (hi x⁻¹) (inv_inv x)
      (mulInvariantVectorField (-X) x⁻¹)
    rw [hid, mfderiv_id] at hc
    exact (congrArg _ h.symm).trans hc.symm
  have h₁ := frameDerivWord_comp hR (-·) hf hi hneg v
  have h₂ := frameDerivWord_comp contMDiff_mulInvariantVectorField_infty (-·)
    (hf.frameDerivWord hR (v.map (-·))) hi hneg' w
  refine (congrArg _ h₁).trans (h₂.trans ?_)
  rw [← invariantDeriv_eq_frameDerivWord_frameDerivWord hf]
  rfl

end Smooth

end TauCeti
