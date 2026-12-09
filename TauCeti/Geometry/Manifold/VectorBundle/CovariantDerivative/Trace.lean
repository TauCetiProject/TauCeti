/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Covariant differentiation commutes with the metric trace

Let `∇` be a connection on the tangent bundle of a Riemannian manifold which is compatible with
the metric, and let `b` be a field of bilinear forms on the tangent spaces. The metric trace
`tr_g b` is then a function on the manifold whose derivative is the metric trace of the covariant
derivative of `b`:

`d (tr_g b)(v) = ∑ᵢ (∇_v b)(eᵢ, eᵢ)`

for every orthonormal basis `eᵢ` of the tangent space at the point. Since the metric is parallel,
the contraction against it commutes with covariant differentiation. This is the identity that
turns the contracted second Bianchi identity into `2 div Ric = d Scal`, and more generally
computes the derivative of any metric trace of a covariant two-tensor.

The proof works in the chart-local frame `Fᵢ` and its metric-dual frame
`Dᵢ = ∑ⱼ (G⁻¹)ᵢⱼ Fⱼ`, where `G` is the Gram matrix of `Fᵢ`. Near the point,
`tr_g b = ∑ᵢ b(Fᵢ, Dᵢ)`. Differentiating `⟪Dᵢ, Fⱼ⟫ = δᵢⱼ` with the metric shows that the terms of
`d (∑ᵢ b(Fᵢ, Dᵢ))` involving `∇Fᵢ` and `∇Dᵢ` cancel, which leaves `∑ᵢ (∇_v b)(Fᵢ, Dᵢ)`.

The same argument applies to a field `B` of bilinear maps on the tangent spaces with values in a
vector bundle `V` with a connection `∇`: if `B` is differentiable as a section of
`Hom(TM, Hom(TM, V))`, then `∇_v (tr_g B) = tr_g (∇_v B)` for the connection on
`Hom(TM, Hom(TM, V))` induced by the metric connection and `∇`.

## Main results

* `CovariantDerivative.IsMetricCompatible.mvfderiv_metricTrace`: the derivative of the metric
  trace of a field of bilinear forms is the metric trace of its covariant derivative.
* `CovariantDerivative.IsMetricCompatible.covariantDerivative_metricTrace`: the covariant
  derivative of the metric trace of a differentiable field of bundle-valued bilinear maps is the
  metric trace of its covariant derivative; `MDifferentiableAt.metricTrace` and
  `ContMDiffAt.metricTrace` record that this metric trace is differentiable, respectively `C^n`.
* `CovariantDerivative.IsMetricCompatible.mvfderiv_metricTrace_apply_eq_sum`: the same identity
  along a tangent vector, in an orthonormal basis.
* `CovariantDerivative.IsMetricCompatible.covariantDerivative_metricTrace_of_apply` and
  `TauCeti.mdifferentiableAt_metricTrace_of_apply`: the same statements for a field of
  bundle-valued bilinear maps known only through its values on vector fields, with the Leibniz rule
  `∇_v (b(σ, τ)) = D(σ, τ) + b(∇_v σ, τ) + b(σ, ∇_v τ)` in place of differentiability of `b` as a
  section.
* `CovariantDerivative.IsMetricCompatible.sum_apply_chartDualFrame_cancel`: for a metric
  connection, the derivatives of the chart-local frame and of its metric-dual frame cancel in a
  trace `∑ᵢ b(Fᵢ, Dᵢ)` of a vector-valued bilinear map `b`.
* `MDifferentiableAt.metricTrace_compl₂` and `MDifferentiableAt.metricTrace_compl₂_flip`: for a
  field `A` of `End V`-valued one-forms, the differentiability of the traces `∑ᵢ A(eᵢ)(S eᵢ)` and
  `∑ᵢ A(eᵢ)(A(eᵢ) s)`.
* In the namespace `CovariantDerivative`,
  `IsMetricCompatible.norm_covariantDerivative_metricTrace_compl₂_le` and
  `IsMetricCompatible.norm_covariantDerivative_metricTrace_compl₂_flip_le`: bounds on the
  covariant derivatives of these traces, obtained by differentiating the bilinear maps
  `(u, w) ↦ A(u)(S w)` and `(u, w) ↦ A(u)(A(w) s)` by the Leibniz rule.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Ch. 4:
  covariant derivatives of tensor fields commute with contractions, and the metric is parallel.
-/

public section

open Bundle FiberBundle Riemannian.Tensor
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- For a metric connection, the terms of `∑ᵢ b(Fᵢ, Dᵢ)` involving `∇Fᵢ` and `∇Dᵢ` cancel at `x`,
where `Fᵢ` is the chart-local frame at `x` and `Dᵢ` its metric-dual frame:
`∑ᵢ b(Fᵢ, ∇_v Dᵢ) = -∑ᵢ b(∇_v Fᵢ, Dᵢ)`. The bilinear map `b` takes values in any real vector
space, such as `ℝ` or a fibre of a vector bundle. -/
theorem IsMetricCompatible.sum_apply_chartDualFrame_cancel {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (b : LinearMap.BilinMap ℝ (TangentSpace I x) W) (v : TangentSpace I x) :
    ∑ i, b (chartLocalFrame (I := I) x i x) (cov (chartDualFrame (I := I) x i) x v) =
      -∑ i, b (cov (chartLocalFrame (I := I) x i) x v) (chartDualFrame (I := I) x i x) := by
  -- Differentiating `⟪Dᵢ, Fⱼ⟫ = δᵢⱼ` near `x` relates `∇Dᵢ` to `∇Fⱼ`.
  set F := chartLocalFrame (I := I) x with hFdef
  set D := chartDualFrame (I := I) x with hDdef
  have hxc : x ∈ (chartAt H x).source := mem_chart_source H x
  have hxb : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E _ x
  have hU := (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hxb
  have hdual (i j : Fin (Module.finrank ℝ E)) :
      inner ℝ (F j x) (cov (D i) x v) = -inner ℝ (D i x) (cov (F j) x v) := by
    have hconst : (fun y ↦ inner ℝ (D i y) (F j y)) =ᶠ[𝓝 x]
        fun _ ↦ if i = j then (1 : ℝ) else 0 := by
      filter_upwards [hU] with y hy
      exact inner_chartDualFrame x
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hy) i j
    have h := hcov.inner_apply_add_inner_apply_eq_zero_of_eventuallyEq_const
      (mdifferentiableAt_chartDualFrame x hxb i) (mdifferentiableAt_chartLocalFrame x hxb j)
      hconst v
    rw [real_inner_comm]
    linarith
  have hexp (i : Fin (Module.finrank ℝ E)) : b (F i x) (cov (D i) x v) =
      -∑ j, inner ℝ (D i x) (cov (F j) x v) • b (F i x) (D j x) := by
    conv_lhs => rw [← (sum_inner_chartDualFrame_smul x hxc (cov (D i) x v)).2]
    simp only [← hFdef, ← hDdef, hdual, neg_smul, Finset.sum_neg_distrib, map_neg, map_sum,
      map_smul]
  simp only [hexp, Finset.sum_neg_distrib, neg_inj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [← (sum_inner_chartDualFrame_smul x hxc (cov (F j) x v)).1]
  simp only [← hFdef, ← hDdef, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- Near `x`, the metric trace of a field of continuous bilinear maps equals the finite sum of
sections obtained by pairing it with the chart-local frame and its metric-dual frame. -/
private theorem eventually_metricTrace_toLinearMap₁₂_eq_sum_chartDualFrame
    {N : M → Type*} [∀ y, AddCommGroup (N y)] [∀ y, Module ℝ (N y)]
    [∀ y, TopologicalSpace (N y)] [∀ y, IsTopologicalAddGroup (N y)]
    [∀ y, ContinuousSMul ℝ (N y)]
    (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] N y) (x : M) :
    ∀ᶠ y in 𝓝 x,
      LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (B y)) =
        (∑ i, fun y ↦ B y (chartLocalFrame (I := I) x i y) (chartDualFrame (I := I) x i y)) y :=
  (eventually_metricTrace_eq_sum_chartDualFrame x (mem_chart_source H x)
    (fun y ↦ ContinuousLinearMap.toLinearMap₁₂ (B y))).mono fun y hy ↦ by
      simp only [hy, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, Finset.sum_apply]

/-- **Covariant differentiation commutes with the metric trace.** For a connection compatible
with the metric and a field of bilinear forms `b` pairing sections differentiable at `x` to
functions differentiable at `x`, the derivative at `x` of the metric trace of `b` is the metric
trace of `∇b`, a covector-valued bilinear form on the tangent space at `x`. For fields of bilinear
maps with values in a vector bundle, see
`CovariantDerivative.IsMetricCompatible.covariantDerivative_metricTrace`. -/
theorem IsMetricCompatible.mvfderiv_metricTrace
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hb : ∀ ⦃σ τ : Π x : M, TangentSpace I x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x) :
    mvfderiv I
        (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (b y))) x =
      LinearMap.BilinMap.metricTrace
        (ContinuousLinearMap.toLinearMap₁₂ (cov.derivBilinearTensor b x)) := by
  have hxb : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E _ x
  have hF := mdifferentiableAt_chartLocalFrame (I := I) x hxb
  have hD := mdifferentiableAt_chartDualFrame (I := I) x hxb
  ext v
  -- Near `x`, the metric trace of `b` is `∑ᵢ b(Fᵢ, Dᵢ)`; differentiate it by the Leibniz rule.
  -- The terms involving `∇Fᵢ` and `∇Dᵢ` cancel.
  have hcancel :=
    hcov.sum_apply_chartDualFrame_cancel x (ContinuousLinearMap.toLinearMap₁₂ (b x)) v
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] at hcancel
  have hterm (i : Fin (Module.finrank ℝ E)) := cov.derivBilinearTensor_apply hb (hF i) (hD i) v
  -- At `x`, the metric trace of `∇b` is `∑ᵢ (∇b)(Fᵢ, Dᵢ)`.
  have htr : (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (b y)))
      =ᶠ[𝓝 x] fun y ↦ ∑ i, b y (chartLocalFrame (I := I) x i y) (chartDualFrame (I := I) x i y) :=
    (eventually_metricTrace_toLinearMap₁₂_eq_sum_chartDualFrame b x).mono fun y hy ↦ by
      simpa only [Finset.sum_apply] using hy
  rw [htr.mvfderiv_eq,
    TauCeti.mvfderiv_fun_sum fun i _ ↦ hb (hF i) (hD i), sum_apply,
    metricTrace_eq_sum_chartDualFrame x (mem_chart_source H x), sum_apply]
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, hterm, Finset.sum_sub_distrib,
    hcancel]
  ring

/-- **Covariant differentiation commutes with the metric trace**, in an orthonormal basis: the
derivative of the metric trace of `b` along `v` is `∑ᵢ (∇_v b)(eᵢ, eᵢ)` for every orthonormal basis
`eᵢ` of the tangent space at `x`. -/
theorem IsMetricCompatible.mvfderiv_metricTrace_apply_eq_sum
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hb : ∀ ⦃σ τ : Π x : M, TangentSpace I x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : TangentSpace I x) :
    mvfderiv I
        (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (b y))) x v =
      ∑ i, cov.derivBilinearTensor b x (e i) (e i) v := by
  rw [hcov.mvfderiv_metricTrace hb, LinearMap.BilinMap.metricTrace_eq_sum _ e, sum_apply]
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-! ### Fields of bilinear maps with values in a vector bundle -/

section BundleValued

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] V y} {x : M}

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] in
/-- Near `x`, the metric trace of a field `b` of `V`-valued bilinear maps on the tangent spaces is
the sum `∑ᵢ b(Fᵢ, Dᵢ)` over the chart frame at `x` and its metric-dual frame. -/
private theorem metricTrace_eventuallyEq_sum_chartDualFrame
    (b : Π y : M, LinearMap.BilinMap ℝ (TangentSpace I y) (V y)) (x : M) :
    ∀ᶠ y in 𝓝 x, LinearMap.BilinMap.metricTrace (b y) =
      (∑ i, fun y ↦ b y (chartLocalFrame (I := I) x i y) (chartDualFrame (I := I) x i y) :
        Π y : M, V y) y :=
  (eventually_metricTrace_eq_sum_chartDualFrame x (mem_chart_source H x) b).mono
    fun y hy ↦ by simp only [hy, Finset.sum_apply]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- If a field `b` of `V`-valued bilinear maps on the tangent spaces pairs vector fields
differentiable at `x` to sections differentiable at `x`, then the sum `∑ᵢ b(Fᵢ, Dᵢ)` over the
chart frame at `x` and its metric-dual frame is differentiable at `x`. -/
private theorem mdifferentiableAt_sum_chartDualFrame
    {b : Π y : M, LinearMap.BilinMap ℝ (TangentSpace I y) (V y)} {x : M}
    (hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (T% fun y ↦ b y (σ y) (τ y)) x) :
    MDiffAt (T% (∑ i, fun y ↦
      b y (chartLocalFrame (I := I) x i y) (chartDualFrame (I := I) x i y))) x := by
  have hxb : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E _ x
  simpa [Finset.sum_apply] using MDifferentiableAt.sum_section (s := Finset.univ)
    (t := fun i (y : M) ↦ b y (chartLocalFrame (I := I) x i y) (chartDualFrame (I := I) x i y))
    fun i _ ↦ hb (mdifferentiableAt_chartLocalFrame x hxb i)
      (mdifferentiableAt_chartDualFrame x hxb i)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- The metric trace of a field `b` of `V`-valued bilinear maps on the tangent spaces is a section
of `V` differentiable at `x` as soon as `b` pairs vector fields differentiable at `x` to sections
differentiable at `x`. No differentiability of `b` itself, as a section of a bundle of bilinear
maps, is needed. -/
theorem _root_.TauCeti.mdifferentiableAt_metricTrace_of_apply
    {b : Π y : M, LinearMap.BilinMap ℝ (TangentSpace I y) (V y)} {x : M}
    (hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (T% fun y ↦ b y (σ y) (τ y)) x) :
    MDiffAt (T% fun y ↦ LinearMap.BilinMap.metricTrace (b y)) x :=
  (mdifferentiableAt_sum_chartDualFrame hb).congr_of_eventuallyEq
    ((metricTrace_eventuallyEq_sum_chartDualFrame b x).mono fun y hy ↦ by simp only [hy])

/-- **Covariant differentiation commutes with the metric trace**, for a field `b` of `V`-valued
bilinear maps on the tangent spaces known through its values on vector fields. Suppose that `b`
pairs vector fields `σ`, `τ` differentiable at `x` to sections differentiable at `x`, and that
`D` is a bilinear map on the tangent space at `x` with the Leibniz rule
`∇_v (b(σ, τ)) = D(σ x, τ x) + b(∇ᵀ_v σ, τ x) + b(σ x, ∇ᵀ_v τ)`. If `∇ᵀ` is compatible with the
metric, then `∇_v (tr_g b) = tr_g D`. When `b` is differentiable as a section of
`Hom(TM, Hom(TM, V))`, `D` is its covariant derivative `∇_v b`
(`CovariantDerivative.IsMetricCompatible.covariantDerivative_metricTrace`). -/
theorem IsMetricCompatible.covariantDerivative_metricTrace_of_apply
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (covV : CovariantDerivative I F V)
    {b : Π y : M, LinearMap.BilinMap ℝ (TangentSpace I y) (V y)} {x : M}
    (hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (T% fun y ↦ b y (σ y) (τ y)) x)
    (v : TangentSpace I x) (D : LinearMap.BilinMap ℝ (TangentSpace I x) (V x))
    (hD : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      covV (fun y ↦ b y (σ y) (τ y)) x v =
        D (σ x) (τ x) + b x (cov σ x v) (τ x) + b x (σ x) (cov τ x v)) :
    covV (fun y ↦ LinearMap.BilinMap.metricTrace (b y)) x v =
      LinearMap.BilinMap.metricTrace D := by
  have hxb : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E _ x
  have hF := mdifferentiableAt_chartLocalFrame (I := I) x hxb
  have hDf := mdifferentiableAt_chartDualFrame (I := I) x hxb
  -- Near `x`, `tr_g b = ∑ᵢ b(Fᵢ, Dᵢ)`; differentiate it term by term.
  rw [covV.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (TauCeti.mdifferentiableAt_metricTrace_of_apply hb) (mdifferentiableAt_sum_chartDualFrame hb)
      Filter.univ_mem (metricTrace_eventuallyEq_sum_chartDualFrame b x),
    covV.isCovariantDerivativeOnUniv.sum fun i _ ↦ hb (hF i) (hDf i), sum_apply,
    metricTrace_eq_sum_chartDualFrame x (mem_chart_source H x)]
  -- The terms with `∇Fᵢ` and `∇Dᵢ` cancel.
  have hcancel := hcov.sum_apply_chartDualFrame_cancel x (b x) v
  simp only [fun i ↦ hD (hF i) (hDf i), Finset.sum_add_distrib, hcancel, add_neg_cancel_right]

/-- The metric trace of a field `B` of `V`-valued bilinear maps on the tangent spaces is a section
of `V` which is differentiable wherever `B` is differentiable as a section of the bundle
`Hom(TM, Hom(TM, V))` of bilinear maps. -/
theorem _root_.MDifferentiableAt.metricTrace
    (hB : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] V z) y (B y)) x) :
    MDiffAt (T% fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (B y)))
      x :=
  TauCeti.mdifferentiableAt_metricTrace_of_apply fun _ _ hσ hτ ↦ by
    simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using
      (hB.clm_bundle_apply hσ).clm_bundle_apply hτ

omit [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The metric trace of a field `B` of `V`-valued bilinear maps on the tangent spaces, for a `C^n`
metric, is a section of `V` which is `C^n` wherever `B` is `C^n` as a section of the bundle
`Hom(TM, Hom(TM, V))` of bilinear maps. -/
theorem _root_.ContMDiffAt.metricTrace {n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (hB : CMDiffAt n (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] V z) y (B y)) x) :
    CMDiffAt n (T% fun y ↦
      LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (B y))) x := by
  refine (ContMDiffAt.sum_section (s := Finset.univ)
    (t := fun i (y : M) ↦ B y (chartLocalFrame (I := I) x i y) (chartDualFrame (I := I) x i y))
    fun i _ ↦ (hB.clm_bundle_apply (contMDiffAt_chartLocalFrame x i)).clm_bundle_apply
      (contMDiffAt_chartDualFrame x (mem_baseSet_trivializationAt E _ x)
        i)).congr_of_eventuallyEq ?_
  refine (eventually_metricTrace_eq_sum_chartDualFrame x (mem_chart_source H x)
    (fun y ↦ ContinuousLinearMap.toLinearMap₁₂ (B y))).mono fun y hy ↦ ?_
  simp only [hy, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-- **Covariant differentiation commutes with the metric trace**, for a field `B` of bilinear maps
on the tangent spaces with values in a vector bundle `V`. If the connection `∇ᵀ` on the tangent
bundle is compatible with the metric and `B` is differentiable at `x` as a section of
`Hom(TM, Hom(TM, V))`, then for every connection `∇` on `V`, the covariant derivative at `x` of the
section `tr_g B` along `v` is the metric trace of `∇_v B`, the covariant derivative of `B` for the
connection induced by `∇ᵀ` and `∇`. -/
theorem IsMetricCompatible.covariantDerivative_metricTrace
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (covV : CovariantDerivative I F V)
    (hB : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] V z) y (B y)) x)
    (v : TangentSpace I x) :
    covV (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (B y))) x v =
      LinearMap.BilinMap.metricTrace
        (ContinuousLinearMap.toLinearMap₁₂ (cov.hom (cov.hom covV) B x v)) := by
  refine hcov.covariantDerivative_metricTrace_of_apply covV (fun _ _ hσ hτ ↦ ?_) v _
    fun _ _ hσ hτ ↦ ?_
  · simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using
      (hB.clm_bundle_apply hσ).clm_bundle_apply hτ
  · simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      hom_hom_apply cov cov covV hB hσ hτ]
    abel

end BundleValued

section Norm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  {covV : CovariantDerivative I F V} {A : Π y : M, TangentSpace I y →L[ℝ] V y →L[ℝ] V y} {x : M}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle 1 F V I] in
/-- The pairing `(σ, τ) ↦ A(σ)(S τ)` of a field `A` of `End V`-valued one-forms and a field `S`
of `V`-valued one-forms, both differentiable at `x`, sends vector fields differentiable at `x` to
sections of `V` differentiable at `x`. -/
private theorem mdifferentiableAt_compl₂_apply {S : Π y : M, TangentSpace I y →L[ℝ] V y}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z →L[ℝ] V z) y (A y)) x)
    (hS : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (S y)) x)
    ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (T% fun y ↦ (ContinuousLinearMap.toLinearMap₁₂ (A y)).compl₂
      (S y : TangentSpace I y →ₗ[ℝ] V y) (σ y) (τ y)) x := by
  simpa only [LinearMap.compl₂_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ContinuousLinearMap.coe_coe] using
    (hA.clm_bundle_apply hσ).clm_bundle_apply (hS.clm_bundle_apply hτ)

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I] in
/-- The trace `∑ᵢ A(eᵢ)(S eᵢ)` of a field `A` of `End V`-valued one-forms against a field `S` of
`V`-valued one-forms, both differentiable at `x`, is a section of `V` differentiable at `x`. -/
theorem _root_.MDifferentiableAt.metricTrace_compl₂ {S : Π y : M, TangentSpace I y →L[ℝ] V y}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z →L[ℝ] V z) y (A y)) x)
    (hS : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (S y)) x) :
    MDiffAt (T% fun y ↦ LinearMap.BilinMap.metricTrace
        ((ContinuousLinearMap.toLinearMap₁₂ (A y)).compl₂ (S y : TangentSpace I y →ₗ[ℝ] V y))) x :=
  TauCeti.mdifferentiableAt_metricTrace_of_apply (mdifferentiableAt_compl₂_apply hA hS)

/-- **The derivative of the trace `∑ᵢ A(eᵢ)(S eᵢ)`.** Let `A` be a field of `End V`-valued
one-forms and `S` a field of `V`-valued one-forms, both differentiable at `x`, and let `∇ᵀ` be a
metric connection on the tangent bundle. If `‖(∇_u A)(w)‖ ≤ c ‖u‖ ‖w‖`, and `‖S eᵢ‖ ≤ a` and
`‖(∇_v S) eᵢ‖ ≤ b` on an orthonormal basis `eᵢ`, then the covariant derivative of
`tr_g (A ∘ S)` along `v` is at most `n (c ‖v‖ a + ‖A‖ b)`, with `n` the dimension of the
manifold. -/
theorem IsMetricCompatible.norm_covariantDerivative_metricTrace_compl₂_le
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {S : Π y : M, TangentSpace I y →L[ℝ] V y}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z →L[ℝ] V z) y (A y)) x)
    (hS : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (S y)) x)
    {c : ℝ} (hdA : ∀ u w, ‖cov.hom (covV.hom covV) A x u w‖ ≤ c * ‖u‖ * ‖w‖)
    (v : TangentSpace I x) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    {a b : ℝ} (ha : ∀ i, ‖S x (e i)‖ ≤ a) (hb : ∀ i, ‖cov.hom covV S x v (e i)‖ ≤ b) :
    ‖covV (fun y ↦ LinearMap.BilinMap.metricTrace
        ((ContinuousLinearMap.toLinearMap₁₂ (A y)).compl₂
          (S y : TangentSpace I y →ₗ[ℝ] V y))) x v‖ ≤
      Module.finrank ℝ E * (c * ‖v‖ * a + ‖A x‖ * b) := by
  set dA := cov.hom (covV.hom covV) A x
  -- The Leibniz rule on vector fields gives the derivative of the bilinear field.
  rw [hcov.covariantDerivative_metricTrace_of_apply covV (mdifferentiableAt_compl₂_apply hA hS) v
    ((ContinuousLinearMap.toLinearMap₁₂ (dA v)).compl₂ (S x : TangentSpace I x →ₗ[ℝ] V x) +
      (ContinuousLinearMap.toLinearMap₁₂ (A x)).compl₂
        (cov.hom covV S x v : TangentSpace I x →ₗ[ℝ] V x)) fun σ τ hσ hτ ↦ by
    simp only [LinearMap.add_apply, LinearMap.compl₂_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ContinuousLinearMap.coe_coe]
    rw [covariantDerivative_clm_apply covV covV (hA.clm_bundle_apply hσ)
        (hS.clm_bundle_apply hτ) v, covariantDerivative_clm_apply cov (covV.hom covV) hA hσ v,
      covariantDerivative_clm_apply cov covV hS hτ v]
    simp only [add_apply, map_add]
    abel]
  refine LinearMap.BilinMap.norm_metricTrace_le _ e fun i ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.compl₂_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ContinuousLinearMap.coe_coe]
  have hdAe : ‖dA v (e i)‖ ≤ c * ‖v‖ := by
    simpa only [e.orthonormal.1 i, mul_one] using hdA v (e i)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((dA v (e i)).le_opNorm _).trans
      (mul_le_mul hdAe (ha i) (norm_nonneg _) ((norm_nonneg _).trans hdAe))
  · exact ((A x).norm_apply_orthonormalBasis_apply_le e i _).trans
      (mul_le_mul_of_nonneg_left (hb i) (A x).opNorm_nonneg)

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I] in
/-- The pairing `(σ, τ) ↦ A(σ)(A(τ) s)` of a field `A` of `End V`-valued one-forms and a section
`s`, both differentiable at `x`, sends vector fields differentiable at `x` to sections of `V`
differentiable at `x`. -/
private theorem mdifferentiableAt_compl₂_flip_apply {s : Π y : M, V y}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z →L[ℝ] V z) y (A y)) x)
    (hs : MDiffAt (T% s) x)
    ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (T% fun y ↦ (ContinuousLinearMap.toLinearMap₁₂ (A y)).compl₂
      ((A y).flip (s y) : TangentSpace I y →ₗ[ℝ] V y) (σ y) (τ y)) x := by
  simpa only [LinearMap.compl₂_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply] using
    (hA.clm_bundle_apply hσ).clm_bundle_apply ((hA.clm_bundle_apply hτ).clm_bundle_apply hs)

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I] in
/-- The trace `∑ᵢ A(eᵢ)(A(eᵢ) s)` of a field `A` of `End V`-valued one-forms applied to a section
`s`, both differentiable at `x`, is a section of `V` differentiable at `x`. -/
theorem _root_.MDifferentiableAt.metricTrace_compl₂_flip {s : Π y : M, V y}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z →L[ℝ] V z) y (A y)) x)
    (hs : MDiffAt (T% s) x) :
    MDiffAt (T% fun y ↦ LinearMap.BilinMap.metricTrace
        ((ContinuousLinearMap.toLinearMap₁₂ (A y)).compl₂
          ((A y).flip (s y) : TangentSpace I y →ₗ[ℝ] V y))) x :=
  TauCeti.mdifferentiableAt_metricTrace_of_apply (mdifferentiableAt_compl₂_flip_apply hA hs)

/-- **The derivative of the trace `∑ᵢ A(eᵢ)(A(eᵢ) s)`.** Let `A` be a field of `End V`-valued
one-forms and `s` a section, both differentiable at `x`, and let `∇ᵀ` be a metric connection on
the tangent bundle. If `‖(∇_u A)(w)‖ ≤ c ‖u‖ ‖w‖`, then the covariant derivative of
`tr_g (A ∘ A) s` along `v` is at most `n (2 c ‖A‖ ‖v‖ ‖s‖ + ‖A‖² ‖∇_v s‖)`, with `n` the
dimension of the manifold. -/
theorem IsMetricCompatible.norm_covariantDerivative_metricTrace_compl₂_flip_le
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {s : Π y : M, V y}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z →L[ℝ] V z) y (A y)) x)
    (hs : MDiffAt (T% s) x) {c : ℝ}
    (hdA : ∀ u w, ‖cov.hom (covV.hom covV) A x u w‖ ≤ c * ‖u‖ * ‖w‖) (v : TangentSpace I x) :
    ‖covV (fun y ↦ LinearMap.BilinMap.metricTrace
        ((ContinuousLinearMap.toLinearMap₁₂ (A y)).compl₂
          ((A y).flip (s y) : TangentSpace I y →ₗ[ℝ] V y))) x v‖ ≤
      Module.finrank ℝ E * (2 * c * ‖A x‖ * ‖v‖ * ‖s x‖ + ‖A x‖ ^ 2 * ‖covV s x v‖) := by
  set e := stdOrthonormalBasis ℝ (TangentSpace I x)
  set dA := cov.hom (covV.hom covV) A x
  rw [hcov.covariantDerivative_metricTrace_of_apply covV
    (mdifferentiableAt_compl₂_flip_apply hA hs) v
    ((ContinuousLinearMap.toLinearMap₁₂ (dA v)).compl₂
        ((A x).flip (s x) : TangentSpace I x →ₗ[ℝ] V x) +
      (ContinuousLinearMap.toLinearMap₁₂ (A x)).compl₂
        ((dA v).flip (s x) + (A x).flip (covV s x v) : TangentSpace I x →ₗ[ℝ] V x))
    fun σ τ hσ hτ ↦ by
    simp only [LinearMap.add_apply, LinearMap.compl₂_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.flip_apply]
    rw [covariantDerivative_clm_apply covV covV (hA.clm_bundle_apply hσ)
        ((hA.clm_bundle_apply hτ).clm_bundle_apply hs) v,
      covariantDerivative_clm_apply cov (covV.hom covV) hA hσ v,
      covariantDerivative_clm_apply covV covV (hA.clm_bundle_apply hτ) hs v,
      covariantDerivative_clm_apply cov (covV.hom covV) hA hτ v]
    simp only [add_apply, map_add]
    abel]
  refine LinearMap.BilinMap.norm_metricTrace_le _ e fun i ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.compl₂_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.flip_apply]
  have hAe (w : V x) : ‖A x (e i) w‖ ≤ ‖A x‖ * ‖w‖ :=
    (A x).norm_apply_orthonormalBasis_apply_le e i w
  have hdAe' : ‖dA v (e i)‖ ≤ c * ‖v‖ := by
    simpa only [e.orthonormal.1 i, mul_one] using hdA v (e i)
  have hdAe (w : V x) : ‖dA v (e i) w‖ ≤ c * ‖v‖ * ‖w‖ :=
    ((dA v (e i)).le_opNorm w).trans (mul_le_mul_of_nonneg_right hdAe' (norm_nonneg w))
  have hcv : 0 ≤ c * ‖v‖ := (norm_nonneg _).trans hdAe'
  have h₁ := (hdAe (A x (e i) (s x))).trans (mul_le_mul_of_nonneg_left (hAe (s x)) hcv)
  have h₂ := (hAe (dA v (e i) (s x) + A x (e i) (covV s x v))).trans
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (hdAe (s x)) (hAe (covV s x v)))) (A x).opNorm_nonneg)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

end Norm

end CovariantDerivative
