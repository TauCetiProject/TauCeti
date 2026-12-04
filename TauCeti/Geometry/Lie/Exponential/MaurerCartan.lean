/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Smoothness
public import TauCeti.Geometry.Lie.MaurerCartan
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# The Maurer–Cartan form along exponentials of a Lie algebra-valued function

Let `G` be a finite-dimensional Lie group with Lie algebra `𝔤` and left Maurer–Cartan form
`θ_g (v) = d(L_{g⁻¹})_g v` (`TauCeti.leftMaurerCartanForm`), and let `f : M → 𝔤` be a smooth map
on a manifold `M`. The maps `u_t = exp(t f) : M → G`, `x ↦ exp(t f(x))`, are smooth
(`ContMDiff.mulInvariantExp_const_smul`), and `u_0` is the constant map `1`. This file computes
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

* `ContMDiff.mulInvariantExp_const_smul`: the maps `x ↦ exp(t f(x))` are smooth.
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

omit [IsManifold IM 1 M] in
/-- For a smooth map `f : M → 𝔤` into the Lie algebra, the maps `x ↦ exp(t f(x))` are smooth. -/
theorem _root_.ContMDiff.mulInvariantExp_const_smul (hf : ContMDiff IM 𝓘(ℝ, E) ∞ f) (t : ℝ) :
    ContMDiff IM I ∞ fun x ↦ mulInvariantExp (I := I) (G := G) (t • f x : GroupLieAlgebra I G) :=
  contMDiff_mulInvariantExp.comp
    ((contMDiff_const : ContMDiff IM 𝓘(ℝ) ∞ fun _ ↦ t).smul hf)

/-- **The Maurer–Cartan form along `exp(t f)`.** Writing `Θ = exp^* θ` for the pullback of the left
Maurer–Cartan form along the exponential map `𝔤 → G`, the pullback of `θ` along
`u_t = exp(t f)` is `(u_t^* θ)(v) = t Θ_(t f(x))(df(v))`. -/
theorem mpullback_mulInvariantExp_smul_leftMaurerCartanForm_apply
    (hf : ContMDiff IM 𝓘(ℝ, E) ∞ f) (t : ℝ) (x : M) (v : TangentSpace IM x) :
    (SmoothForm.mpullback _ (hf.mulInvariantExp_const_smul (G := G) t)
        (leftMaurerCartanForm I G)).val x ![v] =
      t • (SmoothForm.mpullback _ (contMDiff_mulInvariantExp (I := I) (G := G))
        (leftMaurerCartanForm I G)).val (t • f x)
          ![(mfderiv IM 𝓘(ℝ, E) f x v : TangentSpace 𝓘(ℝ, E) (t • f x))] := by
  set e : E → G := fun X ↦ mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G)
  have he : ContMDiff 𝓘(ℝ, E) I ∞ e := contMDiff_mulInvariantExp
  set w : E := mfderiv IM 𝓘(ℝ, E) f x v
  have htf : MDifferentiableAt IM 𝓘(ℝ, E) (fun y ↦ t • f y) x :=
    (((contMDiff_const : ContMDiff IM 𝓘(ℝ) ∞ fun _ ↦ t).smul hf) x).mdifferentiableAt (by simp)
  -- The chain rule for `u_t = exp ∘ (t f)`, whose inner map has differential `t df`.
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
  have he : ContMDiff 𝓘(ℝ, E) I ∞ e := contMDiff_mulInvariantExp
  -- The exponential has derivative the identity at `0`: compare the line `t ↦ exp(t w)` with the
  -- composite of `exp` and `t ↦ t w`.
  have hde : mfderiv 𝓘(ℝ, E) I e 0 w = w := by
    have h₁ := hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) w
    have he₀ : HasMFDerivAt 𝓘(ℝ, E) I e ((0 : ℝ) • w) (mfderiv 𝓘(ℝ, E) I e 0) := by
      rw [zero_smul]
      exact ((he 0).mdifferentiableAt (by simp)).hasMFDerivAt
    have hl : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ t • w) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).smul_const w)
    have h₂ := DFunLike.congr_fun (h₁.mfderiv.symm.trans (he₀.comp (0 : ℝ) hl).mfderiv) 1
    have h₃ : ((1 : ℝ →L[ℝ] ℝ).smulRight w) (1 : ℝ) = w := by simp
    exact (congrArg (mfderiv 𝓘(ℝ, E) I e 0) h₃.symm).trans (h₂.symm.trans h₃)
  -- The Maurer–Cartan form is the identity at the identity element.
  have hθ : ∀ g : G, g = 1 → ∀ z : E, (leftMaurerCartanForm I G).val g ![z] = z := by
    rintro g rfl z
    refine (leftMaurerCartanForm_apply (I := I) (G := G) 1 z).trans ?_
    rw [show (fun y : G ↦ (1 : G)⁻¹ * y) = id from funext fun y ↦ by simp, mfderiv_id]
    rfl
  rw [(SmoothForm.mpullback_apply_one (F := E) e he _ 0 w :)]
  exact (hθ (e 0) mulInvariantExp_zero _).trans hde

/-- **The Maurer–Cartan form along exponentials varies by the differential of the generator.** For
a smooth map `f : M → 𝔤`, the pullbacks of the left Maurer–Cartan form along `u_t = exp(t f)`
satisfy `d/dt|_(t=0) (u_t^* θ)(v) = df(v)`. -/
theorem hasDerivAt_mpullback_mulInvariantExp_smul_leftMaurerCartanForm
    (hf : ContMDiff IM 𝓘(ℝ, E) ∞ f) (x : M) (v : TangentSpace IM x) :
    HasDerivAt (fun t : ℝ ↦ (SmoothForm.mpullback _ (hf.mulInvariantExp_const_smul (G := G) t)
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
    have key : ∀ p : E, p = 0 → Θ.val p ![(w : TangentSpace 𝓘(ℝ, E) p)] = w := by
      rintro p rfl
      exact mpullback_mulInvariantExp_leftMaurerCartanForm_apply_zero (I := I) (G := G) w
    exact key _ (zero_smul ℝ (f x))
  simp_rw [mpullback_mulInvariantExp_smul_leftMaurerCartanForm_apply hf]
  -- The function is `t ↦ t g(t)`, whose derivative at `0` is `g(0)` since `g` is continuous there.
  change HasDerivAt (fun t : ℝ ↦ t • g t) w 0
  rw [← hg₀, hasDerivAt_iff_isLittleO_nhds_zero]
  have h₁ : (fun h : ℝ ↦ g h - g 0) =o[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hg)
  refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).smul_isLittleO h₁).congr
    (fun h ↦ ?_) fun h ↦ ?_
  · simp only [zero_add, zero_smul, sub_zero, smul_sub]
  · simp only [smul_eq_mul, mul_one]

end TauCeti
