/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Smoothness
public import TauCeti.Geometry.Lie.MaurerCartan
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# The Maurer–Cartan form along exponentials of a Lie algebra-valued function

Let `G` be a finite-dimensional Lie group with Lie algebra `𝔤` and left Maurer–Cartan form
`θ_g (v) = d(L_{g⁻¹})_g v` (`TauCeti.leftMaurerCartanForm`), and let `f : M → 𝔤` be a smooth map
on a manifold `M`. The maps `u_t = exp(t f) : M → G`, `x ↦ exp(t f(x))`, are smooth
(`ContMDiff.mulInvariantExp`), and `u_0` is the constant map `1`. This file computes
the first-order variation of the pulled back Maurer–Cartan forms `u_t^* θ = u_t⁻¹ du_t`: it is the
differential of `f`,

`d/dt|_(t=0) (u_t^* θ)(v) = df(v)`

(`TauCeti.hasDerivAt_mpullback_mulInvariantExp_smul_leftMaurerCartanForm`).

Write `Θ = exp^* θ` for the pullback of `θ` along the exponential map `𝔤 → G`, a smooth
`𝔤`-valued one-form on the vector space `𝔤`. Since `u_t = exp ∘ (t f)`, the chain rule gives
`(u_t^* θ)(v) = Θ_(t f(x))(t df(v)) = t Θ_(t f(x))(df(v))`. The coefficient
`t ↦ Θ_(t f(x))(df(v))` is continuous, because `Θ` is a smooth function on `𝔤`, and at `t = 0` it
is `θ_1(d exp_0(df(v))) = df(v)`, since the exponential has derivative the identity at `0` and
`θ_1` is the identity of `𝔤`. So the derivative of `t ↦ t Θ_(t f(x))(df(v))` at `0` is `df(v)`.
This avoids the closed formula `(1 - e^(-ad X)) / ad X` for the derivative of the exponential.

In gauge theory `f` is an infinitesimal gauge transformation and `u_t` the gauge transformations
it generates; the Maurer–Cartan term `u_t^* θ` of the gauge action on connections then moves with
velocity `df` (`TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul`).

## Main results

* `TauCeti.mpullback_mulInvariantExp_smul_leftMaurerCartanForm_apply`:
  `(u_t^* θ)(v) = t Θ_(t f(x))(df(v))`.
* `TauCeti.hasDerivAt_mpullback_mulInvariantExp_smul_leftMaurerCartanForm`:
  `d/dt|_(t=0) (u_t^* θ)(v) = df(v)`.
-/

public section

noncomputable section

open Function Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]
  {f : M → E}

/-- **The Maurer–Cartan form along `exp(t f)`.** Writing `Θ = exp^* θ` for the pullback of the left
Maurer–Cartan form along the exponential map `𝔤 → G`, the pullback of `θ` along
`u_t = exp(t f)` is `(u_t^* θ)(v) = t Θ_(t f(x))(df(v))`. -/
theorem mpullback_mulInvariantExp_smul_leftMaurerCartanForm_apply
    (hf : ContMDiff IM 𝓘(ℝ, E) ∞ f) (t : ℝ) (x : M) (v : TangentSpace IM x) :
    (SmoothForm.mpullback _
        (ContMDiff.mulInvariantExp (G := G) (f := fun y ↦ (t • f y : GroupLieAlgebra I G))
          ((contMDiff_const : ContMDiff IM 𝓘(ℝ) ∞ fun _ ↦ t).smul hf))
        (leftMaurerCartanForm I G)).val x ![v] =
      t • (SmoothForm.mpullback _ (contMDiff_mulInvariantExp (I := I) (G := G))
        (leftMaurerCartanForm I G)).val (t • f x)
          ![(mfderiv IM 𝓘(ℝ, E) f x v : TangentSpace 𝓘(ℝ, E) (t • f x))] := by
  set e : E → G := fun X ↦ mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G)
  have he : ContMDiff 𝓘(ℝ, E) I ∞ e := contMDiff_mulInvariantExp
  set w : E := mfderiv IM 𝓘(ℝ, E) f x v
  have htf : MDifferentiableAt IM 𝓘(ℝ, E) (fun y ↦ t • f y) x :=
    (((contMDiff_const : ContMDiff IM 𝓘(ℝ) ∞ fun _ ↦ t).smul hf) x).mdifferentiableAt (by simp)
  -- The chain rule for `u_t = exp ∘ (t f)`, whose inner map has differential `t df`. The two
  -- `show … from rfl` steps only refold the lambdas into the composite and the scalar multiple
  -- `t • f` that `mfderiv_comp_apply` and `const_smul_mfderiv` match on syntactically.
  have hchain : mfderiv IM I (fun y ↦ mulInvariantExp (I := I) (G := G)
      (t • f y : GroupLieAlgebra I G)) x v = mfderiv 𝓘(ℝ, E) I e (t • f x) (t • w) := by
    rw [show (fun y ↦ mulInvariantExp (I := I) (G := G) (t • f y : GroupLieAlgebra I G)) =
        e ∘ fun y ↦ t • f y from rfl,
      mfderiv_comp_apply x ((he _).mdifferentiableAt (by simp)) htf]
    congr 1
    rw [show (fun y ↦ t • f y) = t • f from rfl,
      const_smul_mfderiv ((hf x).mdifferentiableAt (by simp))]
    -- `(t • df) v = t • df v`, read in the tangent space of the model space `E`.
    rfl
  rw [SmoothForm.mpullback_apply_one,
    (SmoothForm.mpullback_apply_one (F := E) e he _ (t • f x) w :),
    leftMaurerCartanForm_apply, leftMaurerCartanForm_apply, hchain]
  exact (congrArg (mfderiv I I (fun y ↦ (e (t • f x))⁻¹ * y) (e (t • f x)))
    ((mfderiv 𝓘(ℝ, E) I e (t • f x)).map_smul t w)).trans (ContinuousLinearMap.map_smul _ t _)

/-- The exponential map `𝔤 → G` pulls the left Maurer–Cartan form back to a form which is the
identity of `𝔤` at the origin, since `exp` has derivative the identity there and `θ_1` is the
identity. -/
theorem mpullback_mulInvariantExp_leftMaurerCartanForm_apply_zero (w : E) :
    (SmoothForm.mpullback _ (contMDiff_mulInvariantExp (I := I) (G := G))
      (leftMaurerCartanForm I G)).val 0 ![(w : TangentSpace 𝓘(ℝ, E) (0 : E))] = w := by
  set e : E → G := fun X ↦ mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G)
  rw [(SmoothForm.mpullback_apply_one (F := E) e contMDiff_mulInvariantExp _ 0 w :),
    hasMFDerivAt_mulInvariantExp_zero.mfderiv]
  -- `θ` is evaluated at `exp 0`, which is `1` only propositionally; generalize the point so that
  -- `leftMaurerCartanForm_apply_one` applies after substituting `mulInvariantExp_zero`.
  have key : ∀ g : G, g = 1 → ∀ z : E, (leftMaurerCartanForm I G).val g ![z] = z := by
    rintro g rfl z
    exact leftMaurerCartanForm_apply_one z
  exact key _ mulInvariantExp_zero w

/-- **The Maurer–Cartan form along exponentials varies by the differential of the generator.** For
a smooth map `f : M → 𝔤`, the pullbacks of the left Maurer–Cartan form along `u_t = exp(t f)`
satisfy `d/dt|_(t=0) (u_t^* θ)(v) = df(v)`. -/
theorem hasDerivAt_mpullback_mulInvariantExp_smul_leftMaurerCartanForm
    (hf : ContMDiff IM 𝓘(ℝ, E) ∞ f) (x : M) (v : TangentSpace IM x) :
    HasDerivAt (fun t : ℝ ↦ (SmoothForm.mpullback _
        (ContMDiff.mulInvariantExp (G := G) (f := fun y ↦ (t • f y : GroupLieAlgebra I G))
          ((contMDiff_const : ContMDiff IM 𝓘(ℝ) ∞ fun _ ↦ t).smul hf))
        (leftMaurerCartanForm I G)).val x ![v]) (mfderiv IM 𝓘(ℝ, E) f x v) 0 := by
  set Θ := SmoothForm.mpullback _ (contMDiff_mulInvariantExp (I := I) (G := G))
    (leftMaurerCartanForm I G)
  set w : E := mfderiv IM 𝓘(ℝ, E) f x v
  set g : ℝ → E := fun t ↦ Θ.val (t • f x) ![(w : TangentSpace 𝓘(ℝ, E) (t • f x))]
  -- `Θ` is a smooth function on `𝔤`, so its coefficient `g` along the line `t f(x)` is continuous.
  have hΘ := (isSmoothForm_modelSpace_iff.1 Θ.isSmoothForm).continuous
  have hg : ContinuousAt g 0 :=
    ((continuous_eval_const ![w]).comp (hΘ.comp (continuous_id.smul continuous_const))).continuousAt
  have hg₀ : g 0 = w := by
    -- `g 0` evaluates `Θ` at `0 • f x`, which is `0` only propositionally, and the tangent vector's
    -- type depends on the point; generalize the point before substituting `zero_smul`.
    have key : ∀ p : E, p = 0 → Θ.val p ![(w : TangentSpace 𝓘(ℝ, E) p)] = w := by
      rintro p rfl
      exact mpullback_mulInvariantExp_leftMaurerCartanForm_apply_zero (I := I) (G := G) w
    exact key _ (zero_smul ℝ (f x))
  simp_rw [mpullback_mulInvariantExp_smul_leftMaurerCartanForm_apply hf]
  -- The function is `t ↦ t g(t)`, whose derivative at `0` is `g(0)` since `g` is continuous there.
  -- `simp_rw` does not refold the `set` abbreviation `g`, so close the goal by `exact`, which
  -- unfolds it.
  have h := (hasDerivAt_id (0 : ℝ)).smul_of_eq_zero hg rfl
  rw [one_smul, hg₀] at h
  exact h

end TauCeti
