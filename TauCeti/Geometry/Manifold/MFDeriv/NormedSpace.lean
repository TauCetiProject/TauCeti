/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Derivatives of vector-valued functions

For a function `g` from a manifold to a normed space `F`, Mathlib has two derivatives at `x`:
`mfderiv I 𝓘(𝕜, F) g x`, with values in the tangent space `TangentSpace 𝓘(𝕜, F) (g x)`, and
`mvfderiv I g x`, with values in `F` itself. They differ by the identification of the tangent space
with `F`. The canonical identification relates their vanishing, injectivity and ranges.

## Main results

* `NormedSpace.fromTangentSpace_apply`, `NormedSpace.fromTangentSpace_symm_apply`: the canonical
  tangent-space identification of a normed space preserves the underlying vector, as an explicit
  equation.
* `TauCeti.mvfderiv_eq_fderiv_apply`: on normed spaces, `mvfderiv` applied to a tangent vector is
  `fderiv` applied to it.
* `TauCeti.mvfderiv_apply_one_eq_deriv`: on the scalar field, `mvfderiv` applied to `1` is
  `deriv`.
* `TauCeti.injective_mfderiv_iff_injective_fderiv`, `TauCeti.range_mfderiv_eq_range_fderiv`: on
  normed spaces, `mfderiv` and `fderiv` are injective at the same points and have the same range.
* `HasFDerivAt.mfderiv_apply`: on normed spaces, the manifold derivative of a map with Fréchet
  derivative `f'` applies `f'` through the tangent-space identifications.
* `TauCeti.mvfderiv_apply_eval`: the derivative of evaluation `a ↦ a u` of continuous linear maps
  is evaluation at `u`.
* `TauCeti.mvfderiv_comp_apply_of_differentiableAt`: the chain rule when the outer map is
  between normed spaces.
* `TauCeti.mvfderiv_comp_chartAt_apply`: the chain rule through a chart, with the tangent vector
  read in the tangent trivialization.
* `TauCeti.mvfderiv_scalar_comp`: the chain rule `d(φ ∘ g) = φ'(g x) • dg` for scalar `φ`.
* `ContinuousLinearMap.mvfderiv_comp` and `ContinuousLinearMap.mvfderiv_comp_apply`: the chain
  rule when the outer map is continuous linear. For a continuous linear equivalence,
  `ContinuousLinearEquiv.mvfderiv_comp_apply` requires no differentiability hypothesis.
* `ContinuousLinearMap.mvfderiv_comp_modelWithCorners_apply`: the derivative of a continuous linear
  map `L` composed with a model with corners is `L`.
* `ContinuousLinearMap.mfderiv_iterate`, `ContinuousLinearMap.mfderiv_iterate_apply`: the
  derivative of the `n`-th iterate of a continuous linear map `A` is `A ^ n` at every point.
* `MDifferentiableAt.mvfderiv_prod_eq_add_apply`: the vector-valued derivative on a product
  is the sum of its partial derivatives.
* `MDifferentiableAt.mvfderiv_prod_eq_apply_of_snd_eq_zero`,
  `MDifferentiableAt.mvfderiv_prod_eq_apply_of_fst_eq_zero`: along a tangent vector of one factor,
  the derivative on a product is the derivative of the slice through the point.
* `MDifferentiableAt.mvfderiv_prod_eq_zero_iff`: the derivative on a product vanishes exactly when
  the derivatives of both slices through the point do.
* `MDifferentiableAt.mfderiv_prodMk_id_apply`: the derivative of the graph map `y ↦ (y, u y)`
  sends a tangent vector `v` to `(v, d u v)`.
* `TauCeti.fderiv_comp_graph_apply_of_mdifferentiableAt`: the chain rule along the graph of a
  manifold-valued map on a normed space.
* `TauCeti.fderiv_comp_apply_eq_mfderiv`: the chain rule for a map between normed spaces which
  factors through a manifold.
* `HasMFDerivAt.hasDerivAt_comp_graph`: the chain rule `d/du f(u, γ u) = ∂_t f + d(f u)(γ')` along
  a curve in a manifold.
* `TauCeti.continuous_fderiv_of_contMDiff`: the derivative in the domain variable of a `C¹`
  family along a `C¹` manifold-valued map is continuous.
* `TauCeti.mfderiv_apply_eq_zero_of_const_line`: the derivative of a map from a normed space
  vanishes on a direction along which the map is constant.
* `MDifferentiableAt.mvfderiv_prodMk_apply`: the derivative of a pair map into a product of normed
  spaces is the pair of the derivatives.
* `MDifferentiableAt.mvfderiv_fst_apply` and `MDifferentiableAt.mvfderiv_snd_apply`: the derivative
  of a component of a map into a product of normed spaces is that component of the derivative.
* `TauCeti.mvfderiv_apply`: the derivative of a component of a function into a finite product is
  the component of its derivative, and `TauCeti.mvfderiv_apply_apply` is its evaluated form.
* `TauCeti.mvfderiv_of_notMem_tsupport`: the derivative of a function vanishes off its topological
  support.
* `mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply`,
  `mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply`: evaluating `mvfderiv` is evaluating
  `mfderiv` and applying the canonical tangent-space identification, with both sides of one type.
* `mfderiv_comp_eq_mvfderiv_comp`: composing a continuous linear map with `mfderiv` is composing it
  with `mvfderiv`.
* `Submodule.map_mvfderiv`: the image of a tangent submodule under `mvfderiv` is the image under
  the canonical tangent-space identification of its image under `mfderiv`.
* `TauCeti.mvfderiv_const_smul`: `mvfderiv` commutes with multiplication by a constant scalar.
* `TauCeti.mvfderiv_const_smul_field`: the same for a scalar in a division semiring, without a
  differentiability hypothesis.
* `TauCeti.mdifferentiableAt_const_smul_iff₀`, `TauCeti.contMDiffAt_const_smul_iff₀`: for a
  nonzero scalar `c`, the map `c • g` is differentiable, or `C^n`, at a point exactly when `g` is.
* `TauCeti.mfderiv_fun_const_smul_field`: `mfderiv` of `c • g` is `c` times that of `g`, without a
  differentiability hypothesis.
* `TauCeti.mvfderiv_smul_algebra`: the Leibniz rule for multiplication by a function with values in
  a normed algebra acting on the target.
* `TauCeti.mvfderiv_apply_eq_neg_mul_mul_of_mul_eq_one`: the derivative of a pointwise inverse in a
  normed algebra is `dg = -g (df) g`.
* `TauCeti.mvfderiv_fun_div_apply`: the quotient rule `d(u / f)(v) = du(v) / f - u df(v) / f²`.
* `TauCeti.mvfderiv_smul_left`: for a group acting on a normed space by continuous linear maps,
  the derivative of `k • ·` is `k • ·`.
* `TauCeti.mvfderiv_add_const`: adding a constant does not change `mvfderiv`, without a
  differentiability hypothesis, and neither does adding one on the left
  (`TauCeti.mvfderiv_const_add`) or subtracting one (`TauCeti.mvfderiv_sub_const`); subtracting
  from a constant changes its sign (`TauCeti.mvfderiv_const_sub`).
* `TauCeti.mvfderiv_fun_sum`: `mvfderiv` of a finite sum of differentiable functions is the sum of
  their `mvfderiv`s.
* `Filter.EventuallyEq.mvfderiv_eq`: `mvfderiv` depends only on the germ of the function.
* `TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt`: a map with the germ of the extended chart
  at `x` has the identity as derivative at `x`.
* `TauCeti.mvfderiv_modelWithCorners_apply`: the derivative of a model with corners is the
  identity.
* `TauCeti.mvfderiv_eq_fderivWithin_range`: the derivative at `x` of a map differentiable at
  `x` is the derivative of its coordinate expression within the range of the model with corners.
* `TauCeti.mvfderiv_eq_fderivWithin_extChartAt_target`: the derivative at `x` of a map
  differentiable at `x` is the derivative of its coordinate expression within the extended chart
  target.
* `TauCeti.mvfderiv_eq_zero_iff`: `mvfderiv I g x = 0 ↔ mfderiv I 𝓘(𝕜, F) g x = 0`.
* `TauCeti.range_mvfderiv_eq_top_of_mfderiv_ne_zero`: the derivative of a scalar function at a
  noncritical point is onto the scalars.
* `TauCeti.range_mvfderiv`: the tangent-space identification transports derivative ranges.
* `TauCeti.injective_mvfderiv_iff`:
  `Function.Injective (mvfderiv I g x) ↔ Function.Injective (mfderiv I 𝓘(𝕜, F) g x)`.
* `TauCeti.mdifferentiableAt_of_mvfderiv_apply_ne_zero`: a function whose `mvfderiv` is nonzero on
  some tangent vector is differentiable there.
* `TauCeti.mfderiv_neg_eq_zero_iff`: `mfderiv I 𝓘(𝕜, F) (-g) x = 0 ↔ mfderiv I 𝓘(𝕜, F) g x = 0`.
* `TauCeti.exists_contMDiffAt_mvfderiv_eq_one`, `TauCeti.exists_contMDiffAt_mvfderiv_ne_zero`: any
  nonzero tangent vector admits a scalar function `C^n` at the point whose differential sends it to
  `1`.
* `TauCeti.exists_contMDiffAt_bijective_mfderiv_comp`: at a point where the differential of `f` is
  injective, there is a map `ρ` to the model space of the source, `C^n` at the image point, with the
  differential of `ρ ∘ f` bijective.
-/

public section

open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- The canonical model-space tangent identification preserves the underlying vector.
Use this equation explicitly: automatic simplification can change an equality's codomain
from the tangent fibre to the model, whose normed-space instances are distinct. -/
theorem _root_.NormedSpace.fromTangentSpace_apply (x : E) (v : TangentSpace 𝓘(𝕜, E) x) :
    NormedSpace.fromTangentSpace (𝕜 := 𝕜) x v = v := rfl

/-- On normed spaces, `mfderiv` is injective exactly when `fderiv` is. The tangent spaces are the
spaces themselves, but not reducibly, so that `mfderiv_eq_fderiv` does not rewrite this. -/
theorem injective_mfderiv_iff_injective_fderiv {f : E → F} {x : E} :
    Function.Injective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f x) ↔ Function.Injective (fderiv 𝕜 f x) :=
  (congrArg (fun A : E →L[𝕜] F ↦ Function.Injective A) mfderiv_eq_fderiv).to_iff

/-- On normed spaces, `mfderiv` and `fderiv` have the same range, as subspaces of the target. -/
theorem range_mfderiv_eq_range_fderiv (f : E → F) (x : E) :
    ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f x).range : Submodule 𝕜 F) = (fderiv 𝕜 f x).range :=
  congrArg (fun A : E →L[𝕜] F ↦ A.range) mfderiv_eq_fderiv

/-- The inverse model-space tangent identification preserves the underlying vector.
As with `fromTangentSpace_apply`, this equation is for explicit tangent/model conversions. -/
theorem _root_.NormedSpace.fromTangentSpace_symm_apply (x : E) (v : E) :
    (NormedSpace.fromTangentSpace (𝕜 := 𝕜) x).symm v = v := rfl

/-- For maps between normed spaces, the vector-valued manifold derivative applied to a tangent
vector is the Fréchet derivative applied to the same vector. Not `@[simp]`: `mvfderiv_eq_fderiv`
already rewrites the left-hand side. -/
theorem mvfderiv_eq_fderiv_apply (f : F → F') (x : F) (v : TangentSpace 𝓘(𝕜, F) x) :
    mvfderiv 𝓘(𝕜, F) f x v = fderiv 𝕜 f x v := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg _ (NormedSpace.fromTangentSpace_apply (𝕜 := 𝕜) x v)

/-- On the scalar field, the vector-valued manifold derivative of a function applied to `1` is its
derivative. -/
theorem mvfderiv_apply_one_eq_deriv (f : 𝕜 → F') (x : 𝕜) :
    mvfderiv 𝓘(𝕜) f x (1 : 𝕜) = deriv f x :=
  (mvfderiv_eq_fderiv_apply f x (1 : 𝕜)).trans (fderiv_apply_one_eq_deriv ..)

/-- For a map between normed spaces with Fréchet derivative `f'` at `x`, the manifold derivative
at `x` applies `f'` to a tangent vector, read through the model-space tangent identifications. -/
theorem _root_.HasFDerivAt.mfderiv_apply {f : F → F'} {f' : F →L[𝕜] F'} {x : F}
    (h : HasFDerivAt f f' x) (v : TangentSpace 𝓘(𝕜, F) x) :
    mfderiv 𝓘(𝕜, F) 𝓘(𝕜, F') f x v =
      (NormedSpace.fromTangentSpace (f x)).symm (f' (NormedSpace.fromTangentSpace x v)) := by
  rw [mfderiv_eq_fderiv, h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]

/-- The derivative of the evaluation map `a ↦ a u` on continuous linear maps is evaluation
at `u`. -/
theorem mvfderiv_apply_eval (u : F) (a γ : F →L[𝕜] F') :
    mvfderiv 𝓘(𝕜, F →L[𝕜] F') (fun b : F →L[𝕜] F' ↦ b u) a γ = γ u := by
  refine (mvfderiv_eq_fderiv_apply _ a γ).trans ?_
  -- The coercion of `ContinuousLinearMap.apply 𝕜 F' u` is the evaluation map `b ↦ b u` by
  -- definition, which lets `ContinuousLinearMap.fderiv` compute its derivative.
  rw [show (fun b : F →L[𝕜] F' ↦ b u) = ContinuousLinearMap.apply 𝕜 F' u from rfl,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.apply_apply]

/-- For a normed vector-space target, `mvfderiv` applied to a tangent vector is the canonical
tangent-space identification applied to `mfderiv` of that vector. Both sides have type `F`, so
this is the form to rewrite with. -/
theorem _root_.mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply
    (f : M → F) (x : M) (v : TangentSpace I x) :
    mvfderiv I f x v = NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(𝕜, F) f x v) := rfl

/-- For a normed vector-space target, `mfderiv` applied to a tangent vector is the inverse
canonical tangent-space identification applied to `mvfderiv` of that vector. Both sides lie in
the tangent space of `F` at `f x`. -/
theorem _root_.mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply
    (f : M → F) (x : M) (v : TangentSpace I x) :
    mfderiv I 𝓘(𝕜, F) f x v = (NormedSpace.fromTangentSpace (f x)).symm (mvfderiv I f x v) := rfl

/-- For a normed vector-space target, composing a continuous linear map `A` into the tangent space
at `x` with `mfderiv` is composing it with `mvfderiv`, the tangent space of `F` at `f x` being
identified with `F`. -/
theorem _root_.mfderiv_comp_eq_mvfderiv_comp {V : Type*} [TopologicalSpace V] [AddCommMonoid V]
    [Module 𝕜 V] (f : M → F) {x : M} (A : V →L[𝕜] TangentSpace I x) :
    (mfderiv I 𝓘(𝕜, F) f x).comp A = (mvfderiv I f x).comp A :=
  ContinuousLinearMap.ext fun v ↦
    ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply f x (A v)).trans
      (NormedSpace.fromTangentSpace_apply (f x) _)).symm

/-- The image of a tangent submodule under the vector-valued derivative is the image of its image
under the manifold derivative, under the canonical identification of the target tangent space with
its model. -/
theorem _root_.Submodule.map_mvfderiv {x : M} (S : Submodule 𝕜 (TangentSpace I x)) (f : M → F) :
    S.map (mvfderiv I f x).toLinearMap =
      (S.map (mfderiv I 𝓘(𝕜, F) f x).toLinearMap).map
        (NormedSpace.fromTangentSpace (f x)).toLinearMap := by
  have h : (mvfderiv I f x).toLinearMap =
      (NormedSpace.fromTangentSpace (f x)).toLinearMap ∘ₗ (mfderiv I 𝓘(𝕜, F) f x).toLinearMap :=
    LinearMap.ext (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply f x)
  rw [h, Submodule.map_comp]

/-- The derivative at `x` of a vector-valued function, read in the target space, depends only on
the germ of the function at `x`. -/
theorem _root_.Filter.EventuallyEq.mvfderiv_eq {f₁ f : M → F} {x : M} (hf : f₁ =ᶠ[𝓝 x] f) :
    mvfderiv I f₁ x = mvfderiv I f x := by
  ext v
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hf.mfderiv_eq]
  -- `tangentSpaceCast` identifies two tangent spaces of `F`, both of which are `F` itself.
  rfl

/-- The derivative of a vector-valued function vanishes off its topological support: the manifold
version of `fderiv_of_notMem_tsupport`. -/
theorem mvfderiv_of_notMem_tsupport {f : M → F} {x : M} (hx : x ∉ tsupport f) :
    mvfderiv I f x = 0 :=
  (notMem_tsupport_iff_eventuallyEq.1 hx).mvfderiv_eq.trans mvfderiv_zero

/-- The support of the derivative of a vector-valued function along a vector field lies in the
support of the function: the manifold version of `tsupport_fderiv_apply_subset`. -/
theorem tsupport_mvfderiv_apply_subset (f : M → F) (V : ∀ x, TangentSpace I x) :
    tsupport (fun x ↦ mvfderiv I f x (V x)) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
  by_contra h
  rw [Function.mem_support, mvfderiv_of_notMem_tsupport h, zero_apply] at hx
  exact hx rfl

/-- A map into the model space with the germ of the extended chart at `x` has the identity as
derivative at `x`, a tangent vector at `x` being read as a vector of the model space. -/
theorem mvfderiv_apply_of_eventuallyEq_extChartAt {f : M → E} {x : M}
    (hf : f =ᶠ[𝓝 x] extChartAt I x) (v : TangentSpace I x) : mvfderiv I f x v = v := by
  rw [hf.mvfderiv_eq]
  simp only [mvfderiv, mfderiv_extChartAt_eq_id]
  -- Both tangent identifications are the identity of `E` across type synonyms.
  rfl

/-- The derivative of a model with corners `I`, as a map from its model space into `E`, is the
identity at every point, including the points of the boundary of its range. -/
theorem mvfderiv_modelWithCorners_apply (x : H) (v : TangentSpace I x) : mvfderiv I I x v = v :=
  -- On the model space, the preferred extended chart is the model embedding itself.
  mvfderiv_apply_of_eventuallyEq_extChartAt (.of_eq (extChartAt_self_eq (I := I)).symm) v

/-- The manifold derivative of a vector-valued map differentiable at `x` is the Fréchet derivative
of its coordinate expression within the range of the model with corners. -/
theorem mvfderiv_eq_fderivWithin_range {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(𝕜, F) f x) :
    mvfderiv I f x =
      fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (Set.range I) (extChartAt I x x) := by
  simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp] using hf.mvfderiv

/-- The derivative at `x` of a vector-valued map differentiable at `x` is the derivative within the
extended chart target of its coordinate expression. -/
theorem mvfderiv_eq_fderivWithin_extChartAt_target {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(𝕜, F) f x) :
    mvfderiv I f x = fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x).target
      (extChartAt I x x) := by
  rw [hf.mvfderiv, fderivWithin_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)
    I.uniqueDiffWithinAt_image (hf.differentiableWithinAt_writtenInExtChartAt.mono
      (extChartAt_target_subset_range x)), writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.id_comp]

/-- The chain rule for a vector-valued function on a manifold followed by a map between normed
spaces that is differentiable at the relevant point, evaluated on a tangent vector. -/
theorem mvfderiv_comp_apply_of_differentiableAt {g : M → F} {φ : F → F'} {x : M}
    (hφ : DifferentiableAt 𝕜 φ (g x)) (hg : MDiffAt g x) (v : TangentSpace I x) :
    mvfderiv I (φ ∘ g) x v = fderiv 𝕜 φ (g x) (mvfderiv I g x v) := by
  rw [mvfderiv_comp_apply x hφ.mdifferentiableAt hg, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]

open ContinuousLinearMap in
/-- **Leibniz rule along the kernel of a weight.** The derivative of a weighted map
`z ↦ φ (f z) • g z` along a tangent vector killed by the derivative of `f` is the weight times the
derivative of `g`. -/
theorem mvfderiv_fun_smul_apply_of_mvfderiv_eq_zero {f : M → 𝕜} {g : M → F} {φ : 𝕜 → 𝕜} {x : M}
    (hφ : DifferentiableAt 𝕜 φ (f x)) (hf : MDiffAt f x) (hg : MDiffAt g x)
    {v : TangentSpace I x} (hv : mvfderiv I f x v = 0) :
    mvfderiv I (fun z ↦ φ (f z) • g z) x v = φ (f x) • mvfderiv I g x v := by
  have hφf : MDifferentiableAt I 𝓘(𝕜) (fun z ↦ φ (f z)) x := hφ.mdifferentiableAt.comp x hf
  rw [mvfderiv_fun_smul hφf hg, add_apply, smul_apply, smulRight_apply, ← Function.comp_def φ f,
    mvfderiv_comp_apply_of_differentiableAt hφ hf, hv, map_zero, zero_smul, add_zero]

/-- **The chain rule through a chart.** On a manifold modelled on a normed space `E` without
boundary, the derivative at `x` of a function read in the chart at `c` is the derivative of its
reading at the chart point, applied to the tangent vector read in the tangent trivialization at
`c`. -/
theorem mvfderiv_comp_chartAt_apply {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M']
    [IsManifold 𝓘(𝕜, E) 1 M'] {g : E → F} {c x : M'} (hx : x ∈ (chartAt E c).source)
    (hg : DifferentiableAt 𝕜 g (chartAt E c x)) (w : TangentSpace 𝓘(𝕜, E) x) :
    mvfderiv 𝓘(𝕜, E) (fun x' ↦ g (chartAt E c x')) x w =
      fderiv 𝕜 g (chartAt E c x)
        ((trivializationAt E (TangentSpace 𝓘(𝕜, E) : M' → Type _) c).continuousLinearMapAt 𝕜 x
          w) := by
  have hfun : (fun x' ↦ g (chartAt E c x')) = g ∘ extChartAt 𝓘(𝕜, E) c := by
    funext x'
    simp
  have hch : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) c) x :=
    mdifferentiableAt_extChartAt hx
  have hg' : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) g (extChartAt 𝓘(𝕜, E) c x) := by
    simpa using hg.mdifferentiableAt
  rw [hfun, mvfderiv_comp_apply x hg' hch, mvfderiv_eq_fderiv,
    TangentBundle.continuousLinearMapAt_trivializationAt hx, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply]
  -- For the trivial model, `extChartAt 𝓘(𝕜, E) c` is `chartAt E c` as a function.
  rfl

/-- The chain rule for a scalar function on a manifold followed by a scalar function
differentiable at the relevant point: the derivative is scaled by `φ'(g x)`. -/
theorem mvfderiv_scalar_comp {g : M → 𝕜} {φ : 𝕜 → 𝕜} {x : M} (hg : MDiffAt g x)
    (hφ : DifferentiableAt 𝕜 φ (g x)) :
    mvfderiv I (φ ∘ g) x = deriv φ (g x) • mvfderiv I g x := by
  ext v
  rw [mvfderiv_comp_apply_of_differentiableAt hφ hg, hφ.hasDerivAt.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_apply]
  -- Both sides are products of two scalars, the first read in the tangent space of `𝕜`.
  exact mul_comm _ _

/-- The chain rule for a vector-valued function on a manifold followed by a continuous linear map,
evaluated on a tangent vector: the derivative of `L ∘ g` is `L` applied to the derivative of `g`. -/
theorem _root_.ContinuousLinearMap.mvfderiv_comp_apply (L : F →L[𝕜] F') {g : M → F} {x : M}
    (hg : MDiffAt g x) (v : TangentSpace I x) :
    mvfderiv I (L ∘ g) x v = L (mvfderiv I g x v) := by
  rw [mvfderiv_comp_apply_of_differentiableAt L.differentiableAt hg, ContinuousLinearMap.fderiv]

/-- The chain rule for a vector-valued function on a manifold followed by a continuous linear map:
the derivative of `L ∘ g` is `L` composed with the derivative of `g`. -/
theorem _root_.ContinuousLinearMap.mvfderiv_comp (L : F →L[𝕜] F') {g : M → F} {x : M}
    (hg : MDiffAt g x) : mvfderiv I (L ∘ g) x = L.comp (mvfderiv I g x) :=
  ContinuousLinearMap.ext (L.mvfderiv_comp_apply hg)

/-- The derivative of a continuous linear map `L` composed with a model with corners `I` is `L` at
every point, including the points of the boundary of the range of `I`. -/
theorem _root_.ContinuousLinearMap.mvfderiv_comp_modelWithCorners_apply (L : E →L[𝕜] F) (x : H)
    (v : TangentSpace I x) : mvfderiv I (L ∘ I) x v = L v := by
  rw [L.mvfderiv_comp_apply (I.contMDiff.mdifferentiableAt (n := 1) one_ne_zero) v,
    mvfderiv_modelWithCorners_apply]

/-- Postcomposing by a continuous linear equivalence commutes with the vector-valued
manifold derivative, evaluated on a tangent vector. Both derivatives are zero when `g` is
not differentiable at `x`, since the inverse equivalence preserves differentiability. -/
theorem _root_.ContinuousLinearEquiv.mvfderiv_comp_apply (L : F ≃L[𝕜] F') (g : M → F) (x : M)
    (v : TangentSpace I x) : mvfderiv I (L ∘ g) x v = L (mvfderiv I g x v) := by
  by_cases hg : MDiffAt g x
  · exact L.toContinuousLinearMap.mvfderiv_comp_apply hg v
  have hLg : ¬ MDiffAt (L ∘ g) x := fun hLg ↦ hg (by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using
      L.symm.toContinuousLinearMap.mdifferentiableAt.comp x hLg)
  simp only [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hLg,
    mfderiv_zero_of_not_mdifferentiableAt hg, ContinuousLinearMap.comp_zero, zero_apply, map_zero]

/-- The derivative of an iterate of a continuous linear map is the corresponding power. -/
theorem _root_.ContinuousLinearMap.mfderiv_iterate (A : E →L[𝕜] E) (n : ℕ) (x : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (⇑A)^[n] x = A ^ n := by
  rw [← FunLike.coe_pow_eq_iterate]
  exact (A ^ n).mfderiv_eq

/-- The derivative of an iterate of a continuous linear map, applied to a tangent vector, is the
iterate applied to that vector. -/
theorem _root_.ContinuousLinearMap.mfderiv_iterate_apply (A : E →L[𝕜] E) (n : ℕ) (x : E)
    (v : TangentSpace 𝓘(𝕜, E) x) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (⇑A)^[n] x v = (⇑A)^[n] v := by
  rw [ContinuousLinearMap.mfderiv_iterate]
  exact congrFun (FunLike.coe_pow_eq_iterate A n) v

/-- The derivative of a pair map `z ↦ (f z, g z)` into a product of normed spaces is the pair of
the derivatives of its components. -/
theorem _root_.MDifferentiableAt.mvfderiv_prodMk_apply {f : M → F} {g : M → F'} {x : M}
    (hf : MDiffAt f x) (hg : MDiffAt g x) (v : TangentSpace I x) :
    mvfderiv I (fun z ↦ (f z, g z)) x v = (mvfderiv I f x v, mvfderiv I g x v) := by
  have hd : MDifferentiableAt I 𝓘(𝕜, F × F') (fun z ↦ (f z, g z)) x := hf.prodMk_space hg
  -- The components of the pair map are `fst` and `snd` composed with it.
  ext1
  · exact ((ContinuousLinearMap.fst 𝕜 F F').mvfderiv_comp_apply hd v).symm
  · exact ((ContinuousLinearMap.snd 𝕜 F F').mvfderiv_comp_apply hd v).symm

/-- The derivative of the first component of a function into a product of normed spaces is the
first component of its derivative. -/
theorem _root_.MDifferentiableAt.mvfderiv_fst_apply {g : M → F × F'} {x : M}
    (hg : MDifferentiableAt I 𝓘(𝕜, F × F') g x) (v : TangentSpace I x) :
    mvfderiv I (fun z ↦ (g z).1) x v = (mvfderiv I g x v).1 :=
  -- The first component is `fst ∘ g` by definition of the projection.
  (ContinuousLinearMap.fst 𝕜 F F').mvfderiv_comp_apply hg v

/-- The derivative of the second component of a function into a product of normed spaces is the
second component of its derivative. -/
theorem _root_.MDifferentiableAt.mvfderiv_snd_apply {g : M → F × F'} {x : M}
    (hg : MDifferentiableAt I 𝓘(𝕜, F × F') g x) (v : TangentSpace I x) :
    mvfderiv I (fun z ↦ (g z).2) x v = (mvfderiv I g x v).2 :=
  -- The second component is `snd ∘ g` by definition of the projection.
  (ContinuousLinearMap.snd 𝕜 F F').mvfderiv_comp_apply hg v

/-- The vector-valued derivative on a product is the sum of its partial derivatives. -/
theorem _root_.MDifferentiableAt.mvfderiv_prod_eq_add_apply
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M × M' → F'} {p : M × M'}
    (hf : MDifferentiableAt (I.prod I') 𝓘(𝕜, F') f p)
    (v : TangentSpace (I.prod I') p) :
    mvfderiv (I.prod I') f p v =
      mvfderiv I (fun y ↦ f (y, p.2)) p.1 v.1 +
        mvfderiv I' (fun y ↦ f (p.1, y)) p.2 v.2 := by
  rcases p with ⟨x, y⟩
  have h := congrArg (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (f (x, y)))
    (mfderiv_prod_eq_add_apply hf (v := v))
  simpa only [mvfderiv, ContinuousLinearMap.coe_comp, Function.comp_def,
    ContinuousLinearEquiv.coe_coe, map_add] using h

/-- Along a tangent vector of the first factor, the vector-valued derivative of a function on a
product is the derivative of its slice through the point. -/
theorem _root_.MDifferentiableAt.mvfderiv_prod_eq_apply_of_snd_eq_zero
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M × M' → F'} {p : M × M'}
    (hf : MDifferentiableAt (I.prod I') 𝓘(𝕜, F') f p)
    {v : TangentSpace (I.prod I') p} (hv : v.2 = (0 : TangentSpace I' p.2)) :
    mvfderiv (I.prod I') f p v = mvfderiv I (fun y ↦ f (y, p.2)) p.1 v.1 := by
  rw [hf.mvfderiv_prod_eq_add_apply, hv, map_zero, add_zero]

/-- Along a tangent vector of the second factor, the vector-valued derivative of a function on a
product is the derivative of its slice through the point. -/
theorem _root_.MDifferentiableAt.mvfderiv_prod_eq_apply_of_fst_eq_zero
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M × M' → F'} {p : M × M'}
    (hf : MDifferentiableAt (I.prod I') 𝓘(𝕜, F') f p)
    {v : TangentSpace (I.prod I') p} (hv : v.1 = (0 : TangentSpace I p.1)) :
    mvfderiv (I.prod I') f p v = mvfderiv I' (fun y ↦ f (p.1, y)) p.2 v.2 := by
  rw [hf.mvfderiv_prod_eq_add_apply, hv, map_zero, zero_add]

/-- A differentiable function on a product has vanishing vector-valued derivative at a point
exactly when both of its slices through the point do. -/
theorem _root_.MDifferentiableAt.mvfderiv_prod_eq_zero_iff
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M × M' → F'} {p : M × M'}
    (hf : MDifferentiableAt (I.prod I') 𝓘(𝕜, F') f p) :
    mvfderiv (I.prod I') f p = 0 ↔
      mvfderiv I (fun y ↦ f (y, p.2)) p.1 = 0 ∧ mvfderiv I' (fun y ↦ f (p.1, y)) p.2 = 0 := by
  refine ⟨fun h ↦ ⟨ContinuousLinearMap.ext fun v ↦ ?_, ContinuousLinearMap.ext fun w ↦ ?_⟩,
    fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  · rw [← hf.mvfderiv_prod_eq_apply_of_snd_eq_zero (v := (v, 0)) rfl, h]
    -- Both zero maps evaluate to zero. `ContinuousLinearMap.zero_apply` cannot rewrite `0 (v, 0)`,
    -- since `(v, 0)` typechecks only through the tangent-space wrapper, so this is closed by `rfl`.
    rfl
  · rw [← hf.mvfderiv_prod_eq_apply_of_fst_eq_zero (v := (0, w)) rfl, h]
    -- As in the previous case, closed by `rfl` through the tangent-space wrapper.
    rfl
  · rw [hf.mvfderiv_prod_eq_add_apply, h.1, h.2]
    -- The zero maps evaluate to zero; the components of `v` are vectors of the model spaces.
    exact add_zero (0 : F')

/-- The derivative of a graph map, evaluated in the product tangent space. -/
theorem _root_.MDifferentiableAt.mfderiv_prodMk_id_apply {u : F → M} {x : F}
    (hu : MDifferentiableAt 𝓘(𝕜, F) I u x) (v : TangentSpace 𝓘(𝕜, F) x) :
    mfderiv 𝓘(𝕜, F) (𝓘(𝕜, F).prod I) (fun y ↦ (y, u y)) x v =
      (v, mfderiv 𝓘(𝕜, F) I u x v) := by
  have h := mfderiv_prodMk mdifferentiableAt_id hu
  rw [mfderiv_id] at h
  -- The product tangent fibre and the pair of factor tangent fibres share the product model.
  -- Evaluating the bundled derivative equation records this identification explicitly.
  exact congrArg (fun L ↦ L v) h

/-- The chain rule along the graph of a manifold-valued map on a normed space, splitting the
result into the derivative in the domain variable and the derivative in the manifold variable. -/
theorem fderiv_comp_graph_apply_of_mdifferentiableAt {u : F → M} {f : F → M → F'} {x : F}
    (hu : MDifferentiableAt 𝓘(𝕜, F) I u x)
    (hf : MDifferentiableAt (𝓘(𝕜, F).prod I) 𝓘(𝕜, F') (Function.uncurry f) (x, u x)) (v : F) :
    fderiv 𝕜 (fun y ↦ f y (u y)) x v =
      fderiv 𝕜 (fun y ↦ f y (u x)) x v +
        mvfderiv I (f x) (u x) (mfderiv 𝓘(𝕜, F) I u x v) := by
  have hc := mvfderiv_comp_apply x hf (mdifferentiableAt_id.prodMk hu)
    ((NormedSpace.fromTangentSpace x).symm v)
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hc
  simp only [id_eq] at hc
  rw [hu.mfderiv_prodMk_id_apply] at hc
  -- Supply the graph vector in the product tangent fibre explicitly, rather than asking
  -- rewriting to match the product model against the pair of tangent fibres.
  have hs := hf.mvfderiv_prod_eq_add_apply
    (v := ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) x).symm v,
      mfderiv 𝓘(𝕜, F) I u x ((NormedSpace.fromTangentSpace x).symm v)))
  have hc := hc.trans hs
  rw [mvfderiv_eq_fderiv] at hc
  simp only [ContinuousLinearMap.coe_comp, Function.comp_def,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hc
  simpa only [NormedSpace.fromTangentSpace_symm_apply,
    Function.uncurry_apply_pair, id_eq] using hc

/-- The chain rule for a map between normed spaces which factors through a manifold: the derivative
of `Φ ∘ f` is the composite of the manifold derivatives of `f` and `Φ`. -/
theorem fderiv_comp_apply_eq_mfderiv {Φ : M → F'} {f : F → M} {x : F}
    (hΦ : MDifferentiableAt I 𝓘(𝕜, F') Φ (f x)) (hf : MDifferentiableAt 𝓘(𝕜, F) I f x) (a : F) :
    fderiv 𝕜 (Φ ∘ f) x a = mfderiv I 𝓘(𝕜, F') Φ (f x) (mfderiv 𝓘(𝕜, F) I f x a) := by
  have h := mfderiv_comp_apply x hΦ hf a
  -- `mfderiv_eq_fderiv` reads the tangent spaces of `F` and `F'` as the spaces themselves through
  -- `NormedSpace.fromTangentSpace`, which is the identity.
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- **The chain rule along a curve for a time-dependent family.** If the curve `u` has velocity
`w` at `t` and `f` is jointly differentiable at `(t, u t)`, then `s ↦ f s (u s)` has derivative
`∂_t f(t, u t) + d(f t)(w)` at `t`: the derivative of `f` in the time variable plus the
derivative of the slice `f t` along the velocity. -/
theorem _root_.HasMFDerivAt.hasDerivAt_comp_graph {u : 𝕜 → M} {f : 𝕜 → M → F'} {t : 𝕜}
    {w : TangentSpace I (u t)} (hu : HasMFDerivAt 𝓘(𝕜) I u t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hf : MDifferentiableAt (𝓘(𝕜).prod I) 𝓘(𝕜, F') (Function.uncurry f) (t, u t)) :
    HasDerivAt (fun s ↦ f s (u s)) (deriv (fun s ↦ f s (u t)) t + mvfderiv I (f t) (u t) w) t := by
  have hd : DifferentiableAt 𝕜 (fun s ↦ f s (u s)) t :=
    mdifferentiableAt_iff_differentiableAt.1
      (hf.comp t (mdifferentiableAt_id.prodMk hu.mdifferentiableAt))
  -- The velocity map `r ↦ r • w` sends `1` to `w`.
  have hw : mfderiv 𝓘(𝕜) I u t (1 : 𝕜) = w := by
    rw [hu.mfderiv]
    exact one_smul 𝕜 w
  have h := fderiv_comp_graph_apply_of_mdifferentiableAt hu.mdifferentiableAt hf 1
  rw [hw, fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv] at h
  exact h ▸ hd.hasDerivAt

/-- Along a `C¹` map `u : F → M` from a normed space to a manifold, the derivative in the domain
variable of a `C¹` family `f : F → M → F'`, taken at `(y, u y)`, depends continuously on `y`. It is
a partial derivative of the `C¹` map `(w, y) ↦ f w (u y)` on `F × F`. -/
theorem continuous_fderiv_of_contMDiff {u : F → M} {f : F → M → F'}
    (hu : ContMDiff 𝓘(𝕜, F) I 1 u)
    (hf : ContMDiff (𝓘(𝕜, F).prod I) 𝓘(𝕜, F') 1 (Function.uncurry f)) :
    Continuous fun y ↦ fderiv 𝕜 (fun w ↦ f w (u y)) y :=
  Continuous.fderiv_one (f := fun y w ↦ f w (u y))
    (contMDiff_iff_contDiff.mp
      (hf.comp (contDiff_snd.contMDiff.prodMk (hu.comp contDiff_fst.contMDiff))))
    continuous_id

/-- For a nonzero scalar `c` acting continuously on a normed space `F`, such as a nonzero
scalar of the base field, the map `c • g` into `F` is differentiable at `x` exactly when `g` is. -/
theorem mdifferentiableAt_const_smul_iff₀ {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] {g : M → F} {x : M} {c : R} (hc : c ≠ 0) :
    MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ c • g y) x ↔ MDifferentiableAt I 𝓘(𝕜, F) g x := by
  have key (d : R) {h : M → F} (hh : MDifferentiableAt I 𝓘(𝕜, F) h x) :
      MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ d • h y) x :=
    ((d • ContinuousLinearMap.id 𝕜 F).mdifferentiableAt (x := h x)).comp x hh
  refine ⟨fun h ↦ ?_, key c⟩
  -- `g = c⁻¹ • (c • g)`.
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using key c⁻¹ h

/-- For a nonzero scalar `c` acting continuously on a normed space `F`, such as a nonzero
scalar of the base field, the map `c • g` into `F` is `C^n` at `x` exactly when `g` is. -/
theorem contMDiffAt_const_smul_iff₀ {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] {g : M → F} {x : M} {n : WithTop ℕ∞}
    {c : R} (hc : c ≠ 0) :
    ContMDiffAt I 𝓘(𝕜, F) n (fun y ↦ c • g y) x ↔ ContMDiffAt I 𝓘(𝕜, F) n g x := by
  have key (d : R) {h : M → F} (hh : ContMDiffAt I 𝓘(𝕜, F) n h x) :
      ContMDiffAt I 𝓘(𝕜, F) n (fun y ↦ d • h y) x :=
    ((d • ContinuousLinearMap.id 𝕜 F).contMDiffAt (x := h x)).comp x hh
  refine ⟨fun h ↦ ?_, key c⟩
  -- `g = c⁻¹ • (c • g)`.
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using key c⁻¹ h

/-- The derivative of a vector-valued function, read in the target space, commutes with
multiplication by a constant scalar acting continuously on the target, such as a complex scalar on
a complex normed space regarded as a real one. -/
theorem mvfderiv_const_smul {R : Type*} [Semiring R] [Module R F] [SMulCommClass 𝕜 R F]
    [ContinuousConstSMul R F] {g : M → F} {x : M} (hg : MDiffAt g x) (c : R) :
    mvfderiv I (fun y ↦ c • g y) x = c • mvfderiv I g x := by
  have hcg : MDiffAt (fun y ↦ c • g y) x :=
    ((c • ContinuousLinearMap.id 𝕜 F).mdifferentiableAt (x := g x)).comp x hg
  rw [hcg.mvfderiv, hg.mvfderiv]
  have hd := hg.differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_def, id] at hd ⊢
  exact fderivWithin_const_smul I.uniqueDiffWithinAt_image hd c

/-- Multiplication by a nonzero scalar preserves injectivity of the manifold derivative
of a differentiable map into a normed space. -/
theorem _root_.MDifferentiableAt.injective_mfderiv_const_smul {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(𝕜, F) f x)
    (hinj : Function.Injective (mfderiv I 𝓘(𝕜, F) f x)) {c : 𝕜} (hc : c ≠ 0) :
    Function.Injective (mfderiv I 𝓘(𝕜, F) (c • f) x) := by
  rw [const_smul_mfderiv hf c]
  exact (smul_right_injective F hc).comp hinj

/-- A version of `TauCeti.mvfderiv_const_smul` without differentiability hypothesis, for a scalar in
a division semiring, such as the base field or `ℂ` acting on a complex normed space regarded as a
real one: the derivative of a vector-valued function, read in the target space, commutes with
multiplication by any constant. -/
@[simp]
theorem mvfderiv_const_smul_field {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] (g : M → F) (x : M) (c : R) :
    mvfderiv I (c • g) x = c • mvfderiv I g x := by
  by_cases hg : MDiffAt g x
  · exact mvfderiv_const_smul hg c
  rcases eq_or_ne c 0 with rfl | hc
  · simp [mvfderiv_zero]
  -- Neither `g` nor `c • g` is differentiable at `x`, so both derivatives vanish.
  have hcg : ¬MDiffAt (c • g) x := (mdifferentiableAt_const_smul_iff₀ hc).not.2 hg
  simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hg,
    mfderiv_zero_of_not_mdifferentiableAt hcg]

/-- The derivative of `c • g` is `c` times that of `g`, for any scalar `c` and with no
differentiability hypothesis on `g`. -/
theorem mfderiv_fun_const_smul_field {g : M → F} {x : M} (c : 𝕜) :
    mfderiv I 𝓘(𝕜, F) (fun y ↦ c • g y) x = c • mfderiv I 𝓘(𝕜, F) g x := by
  by_cases hg : MDifferentiableAt I 𝓘(𝕜, F) g x
  · exact (hg.hasMFDerivAt.const_smul c).mfderiv
  rcases eq_or_ne c 0 with rfl | hc
  · -- For `c = 0`, the map `c • g` is constant.
    exact ((hasMFDerivAt_const (I := I) (I' := 𝓘(𝕜, F)) (0 : F) x).congr_of_eventuallyEq_abuse
      (Filter.Eventually.of_forall fun y ↦ zero_smul 𝕜 (g y))).mfderiv.trans
      (zero_smul 𝕜 (mfderiv I 𝓘(𝕜, F) g x)).symm
  -- For `c ≠ 0`, the map `c • g` is not differentiable either, so both derivatives vanish.
  rw [mfderiv_zero_of_not_mdifferentiableAt hg, smul_zero,
    mfderiv_zero_of_not_mdifferentiableAt ((mdifferentiableAt_const_smul_iff₀ hc).not.2 hg)]
  -- The two zero maps take values in the tangent spaces of `F` at `c • g x` and `g x`, which are
  -- both `F` by definition, so they agree by `rfl`.
  rfl

/-- The Leibniz rule for the derivative of a vector-valued function, read in the target space,
multiplied by a function with values in a normed algebra acting on the target, such as a complex
valued function and a complex normed space regarded as a real one. This generalizes
`mvfderiv_smul` from functions with values in the base field. -/
theorem mvfderiv_smul_algebra {𝕜' : Type*} [NormedRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] [Module 𝕜' F]
    [IsBoundedSMul 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {a : M → 𝕜'} {g : M → F} {x : M}
    (ha : MDifferentiableAt I 𝓘(𝕜, 𝕜') a x) (hg : MDiffAt g x) :
    mvfderiv I (a • g) x = a x • mvfderiv I g x + (mvfderiv I a x).smulRight (g x) := by
  have hd := ha.differentiableWithinAt_writtenInExtChartAt.smul
    hg.differentiableWithinAt_writtenInExtChartAt
  have hag : MDiffAt (a • g) x :=
    (mdifferentiableAt_iff _ _).2 ⟨ha.continuousAt.smul hg.continuousAt, hd⟩
  rw [hag.mvfderiv, ha.mvfderiv, hg.mvfderiv]
  have h := fderivWithin_smul (x := extChartAt I x x) I.uniqueDiffWithinAt_image
    ha.differentiableWithinAt_writtenInExtChartAt hg.differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp] at h ⊢
  rwa [Function.comp_apply, Function.comp_apply, extChartAt_to_inv] at h

/-- The derivative of a pointwise inverse in a normed algebra: if `f * g = 1` near `x` and
`g x * f x = 1`, then `dg = -g (df) g` at `x`. -/
theorem mvfderiv_apply_eq_neg_mul_mul_of_mul_eq_one {A : Type*} [NormedRing A]
    [NormedAlgebra 𝕜 A] {f g : M → A} {x : M} (hf : MDifferentiableAt I 𝓘(𝕜, A) f x)
    (hg : MDifferentiableAt I 𝓘(𝕜, A) g x) (hfg : f * g =ᶠ[𝓝 x] 1) (hgf : g x * f x = 1)
    (v : TangentSpace I x) :
    mvfderiv I g x v = -(g x * mvfderiv I f x v * g x) := by
  have hfg' : f • g =ᶠ[𝓝 x] fun _ ↦ 1 :=
    hfg.mono fun y hy ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.one_apply] using hy
  have h := mvfderiv_smul_algebra (F := A) hf hg
  rw [hfg'.mvfderiv_eq, mvfderiv_const] at h
  have h' : f x * mvfderiv I g x v + mvfderiv I f x v * g x = 0 := by
    simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      zero_apply] using (congrArg (fun L ↦ L v) h).symm
  calc mvfderiv I g x v = g x * (f x * mvfderiv I g x v) := by
        rw [← mul_assoc, hgf, one_mul]
    _ = _ := by rw [eq_neg_of_add_eq_zero_left h']; noncomm_ring

/-- **The quotient rule** on a manifold: `d(u / f)(v) = du(v) / f - u df(v) / f²` at a point where
`u` and `f` are differentiable and `f` does not vanish. -/
theorem mvfderiv_fun_div_apply {u f : M → 𝕜} {x : M} (hu : MDiffAt u x) (hf : MDiffAt f x)
    (hx : f x ≠ 0) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ u y / f y) x v =
      mvfderiv I u x v / f x - u x * mvfderiv I f x v / f x ^ 2 := by
  have hinv := mvfderiv_apply_eq_neg_mul_mul_of_mul_eq_one hf (hf.inv hx)
    ((hf.continuousAt.eventually_ne hx).mono fun _ hy ↦ mul_inv_cancel₀ hy)
    (inv_mul_cancel₀ hx) v
  have hdiv : (fun y ↦ u y / f y) = u * f⁻¹ := by
    ext y
    rw [Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
  rw [hdiv, mvfderiv_mul hu (hf.inv hx)]
  simp only [add_apply, smul_apply, smul_eq_mul, hinv, Pi.inv_apply]
  ring

/-- For a group acting on a normed space by continuous linear maps, the derivative of `k • ·`, read
in the space, is `k • ·` at every point. -/
theorem mvfderiv_smul_left {K : Type*} [Group K] [DistribMulAction K F] [SMulCommClass K 𝕜 F]
    [ContinuousConstSMul K F] (k : K) (p : F) (v : TangentSpace 𝓘(𝕜, F) p) :
    mvfderiv 𝓘(𝕜, F) (fun x ↦ k • x) p v = k • NormedSpace.fromTangentSpace p v := by
  have h : HasFDerivAt (fun x : F ↦ k • x)
      (ContinuousLinearEquiv.smulLeft (R₁ := 𝕜) (M₁ := F) k : F →L[𝕜] F) p :=
    (ContinuousLinearEquiv.smulLeft (R₁ := 𝕜) (M₁ := F) k).hasFDerivAt
  simp [mvfderiv_eq_fderiv, h.fderiv]

/-- Adding a constant does not change the derivative of a vector-valued function, read in the
target space. No differentiability is needed: `g` and `g + c` are differentiable at the same
points. This is the manifold version of `fderiv_add_const`. -/
@[simp]
theorem mvfderiv_add_const (g : M → F) (c : F) (x : M) :
    mvfderiv I (fun y ↦ g y + c) x = mvfderiv I g x := by
  by_cases hg : MDiffAt g x
  · rw [mvfderiv_fun_add hg mdifferentiableAt_const, mvfderiv_const, add_zero]
  -- Neither `g` nor `g + c` is differentiable at `x`, so both derivatives vanish.
  have hgc : ¬MDiffAt (fun y ↦ g y + c) x := fun hgc ↦ by
    have hfun : ((fun y ↦ g y + c) + fun _ : M ↦ -c) = g := by
      funext y
      simp
    exact hg (hfun ▸ hgc.add mdifferentiableAt_const)
  simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hg,
    mfderiv_zero_of_not_mdifferentiableAt hgc]

/-- Adding a constant on the left does not change the derivative of a vector-valued function,
read in the target space. This is the manifold version of `fderiv_const_add`. -/
@[simp]
theorem mvfderiv_const_add (c : F) (g : M → F) (x : M) :
    mvfderiv I (fun y ↦ c + g y) x = mvfderiv I g x := by
  simp_rw [add_comm c]
  exact mvfderiv_add_const g c x

/-- Subtracting a constant does not change the derivative of a vector-valued function, read in the
target space, without a differentiability hypothesis. This is the manifold version of
`fderiv_sub_const`. -/
@[simp]
theorem mvfderiv_sub_const (g : M → F) (c : F) (x : M) :
    mvfderiv I (fun y ↦ g y - c) x = mvfderiv I g x := by
  simp_rw [sub_eq_add_neg]
  exact mvfderiv_add_const g (-c) x

/-- Subtracting a vector-valued function from a constant changes the sign of its derivative, read
in the target space, without a differentiability hypothesis. This is the manifold version of
`fderiv_const_sub`. -/
@[simp]
theorem mvfderiv_const_sub (c : F) (g : M → F) (x : M) :
    mvfderiv I (fun y ↦ c - g y) x = -mvfderiv I g x := by
  simp_rw [sub_eq_add_neg]
  rw [mvfderiv_const_add, mvfderiv_fun_neg]

/-- The derivative of a finite sum of vector-valued functions, read in the target space, is the
sum of their derivatives at a point where each summand is differentiable. This is the manifold
version of `fderiv_fun_sum`. -/
theorem mvfderiv_fun_sum {ι : Type*} {u : Finset ι} {f : ι → M → F} {x : M}
    (hf : ∀ i ∈ u, MDiffAt (f i) x) :
    mvfderiv I (fun y ↦ ∑ i ∈ u, f i y) x = ∑ i ∈ u, mvfderiv I (f i) x := by
  have hfun : (fun y ↦ ∑ i ∈ u, f i y) = ∑ i ∈ u, f i := by
    ext y
    simp
  have hH : HasMFDerivAt I 𝓘(𝕜, F) (∑ i ∈ u, f i) x (∑ i ∈ u, mvfderiv I (f i) x) :=
    HasMFDerivAt.sum fun i hi ↦ (hf i hi).hasMFDerivAt
  ext v
  rw [hfun, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hH.mfderiv]
  -- The tangent spaces of `F` in which `mfderiv` takes values are `F` itself.
  rfl

/-- The range of the vector-valued derivative is the image of the manifold derivative's range
under the canonical identification of the target tangent space with its model. -/
theorem range_mvfderiv {g : M → F} {x : M} :
    (mvfderiv I g x).range =
      (mfderiv I 𝓘(𝕜, F) g x).range.map
        (NormedSpace.fromTangentSpace (g x)).toLinearMap :=
  LinearMap.range_comp _ _

/-- The derivative of a vector-valued function, read in the target space, vanishes exactly when
its manifold derivative does. -/
theorem mvfderiv_eq_zero_iff {g : M → F} {x : M} :
    mvfderiv I g x = 0 ↔ mfderiv I 𝓘(𝕜, F) g x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [mvfderiv, h]⟩
  ext u
  simpa [mvfderiv] using congrArg (fun L ↦ L u) h

/-- At a point where a scalar function is not critical, its derivative, read in the scalars, is
onto: it is a nonzero linear form. -/
theorem range_mvfderiv_eq_top_of_mfderiv_ne_zero {g : M → 𝕜} {x : M}
    (h : mfderiv I 𝓘(𝕜) g x ≠ 0) : (mvfderiv I g x).range = ⊤ :=
  LinearMap.range_eq_top_of_surjective _
    (ContinuousLinearMap.surjective_iff_ne_zero.2 (mvfderiv_eq_zero_iff.not.2 h))

/-- The derivative of a vector-valued function, read in the target space, is injective if and only
if its manifold derivative is. -/
theorem injective_mvfderiv_iff {g : M → F} {x : M} :
    Function.Injective (mvfderiv I g x) ↔ Function.Injective (mfderiv I 𝓘(𝕜, F) g x) := by
  refine ⟨fun h v w hvw ↦ h ?_,
    fun h v w hvw ↦ h ((NormedSpace.fromTangentSpace (g x)).injective ?_)⟩
  · rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hvw]
  · rwa [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply] at hvw

/-- A vector-valued function whose derivative does not vanish on some tangent vector is
differentiable there. -/
theorem mdifferentiableAt_of_mvfderiv_apply_ne_zero {g : M → F} {x : M} {v : TangentSpace I x}
    (h : mvfderiv I g x v ≠ 0) : MDifferentiableAt I 𝓘(𝕜, F) g x := by
  by_contra hnd
  simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hnd] at h

/-- The derivative of `-g` vanishes at `x` if and only if the derivative of `g` does. -/
@[simp]
theorem mfderiv_neg_eq_zero_iff {g : M → F} {x : M} :
    mfderiv I 𝓘(𝕜, F) (-g) x = 0 ↔ mfderiv I 𝓘(𝕜, F) g x = 0 := by
  rw [← mvfderiv_eq_zero_iff, mvfderiv_neg, neg_eq_zero, mvfderiv_eq_zero_iff]

/-- The derivative of a component of a function into a finite product of normed spaces is the
component of its derivative, at a point where the function is differentiable. This is the
manifold version of `fderiv_apply`. -/
theorem mvfderiv_apply {ι : Type*} [Fintype ι] {F'' : ι → Type*}
    [∀ i, NormedAddCommGroup (F'' i)] [∀ i, NormedSpace 𝕜 (F'' i)] {Φ : M → (i : ι) → F'' i}
    {x : M} (hΦ : MDifferentiableAt I 𝓘(𝕜, (i : ι) → F'' i) Φ x) (i : ι) :
    mvfderiv I (fun y ↦ Φ y i) x = (ContinuousLinearMap.proj i).comp (mvfderiv I Φ x) := by
  ext v
  -- The component `fun y ↦ Φ y i` is `proj i ∘ Φ` by definition of the projection.
  exact (ContinuousLinearMap.proj (R := 𝕜) (φ := F'') i).mvfderiv_comp_apply hΦ v

/-- A component of the derivative of a function into a finite product of normed spaces is the
derivative of the corresponding component of the function, evaluated on a tangent vector. -/
theorem mvfderiv_apply_apply {ι : Type*} [Fintype ι] {F'' : ι → Type*}
    [∀ i, NormedAddCommGroup (F'' i)] [∀ i, NormedSpace 𝕜 (F'' i)] {Φ : M → (i : ι) → F'' i}
    {x : M} (hΦ : MDifferentiableAt I 𝓘(𝕜, (i : ι) → F'' i) Φ x) (v : TangentSpace I x) (i : ι) :
    mvfderiv I Φ x v i = mvfderiv I (fun y ↦ Φ y i) x v := by
  rw [mvfderiv_apply hΦ i, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- The derivative of a map from a normed space vanishes on a direction `w` along which the map is
constant. -/
theorem mfderiv_apply_eq_zero_of_const_line {f : F → M} {z w : F}
    (hconst : ∀ t : 𝕜, f (z + t • w) = f z) : mfderiv 𝓘(𝕜, F) I f z w = 0 := by
  by_cases hd : MDifferentiableAt 𝓘(𝕜, F) I f z
  · let c : 𝕜 → F := fun t ↦ z + t • w
    have hc : HasFDerivAt c ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w) 0 :=
      ((hasFDerivAt_id (0 : 𝕜)).smul_const w).const_add z
    have hmc : mfderiv 𝓘(𝕜, 𝕜) 𝓘(𝕜, F) c 0 = (1 : 𝕜 →L[𝕜] 𝕜).smulRight w := by
      rw [mfderiv_eq_fderiv, hc.fderiv]
      -- Mathlib identifies model-space tangent spaces definitionally with the model spaces.
      rfl
    have hmc' : mfderiv 𝓘(𝕜, 𝕜) 𝓘(𝕜, F) c 0 (1 : 𝕜) = w := by
      rw [hmc]
      -- Read the tangent spaces of the model spaces as the model spaces.
      change ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w) (1 : 𝕜) = w
      simp
    rw [← hmc', ← mfderiv_comp_apply_of_eq (0 : 𝕜) hd hc.differentiableAt.mdifferentiableAt
      (by simp [c]) (1 : 𝕜), show f ∘ c = fun _ ↦ f z from funext hconst, mfderiv_const]
    rfl
  · rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    rfl

/-- **Existence of a local `C^n` scalar function separating a nonzero tangent vector.** For any
nonzero tangent vector `v` at `x` and any regularity `n : ℕ∞ω` (including smooth and analytic),
there exists a scalar function `g : M → 𝕜` which is `C^n` at `x` with `dg_x(v) = 1`. No manifold
smoothness, finite dimension, or boundaryless assumption is required: `g` is a continuous linear
functional composed with the preferred extended chart at `x`. -/
theorem exists_contMDiffAt_mvfderiv_eq_one [SeparatingDual 𝕜 E] {x : M} {v : TangentSpace I x}
    (hv : v ≠ 0) (n : ℕ∞ω) :
    ∃ g : M → 𝕜, ContMDiffAt I 𝓘(𝕜) n g x ∧ mvfderiv I g x v = 1 := by
  -- `TangentSpace I x` is definitionally the model space `E`.
  have hv' : @Ne E v 0 := hv
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hv'
  refine ⟨ℓ ∘ extChartAt I x,
    (ℓ.contDiff.contMDiff (n := n)).contMDiffAt.comp x contMDiffAt_extChartAt, ?_⟩
  rw [ℓ.mvfderiv_comp_apply ((contMDiffAt_extChartAt (I := I) (n := 1)).mdifferentiableAt
    one_ne_zero), mvfderiv_apply_of_eventuallyEq_extChartAt Filter.EventuallyEq.rfl]
  exact hℓ

/-- Any nonzero tangent vector `v` at `x` admits a scalar function `g : M → 𝕜` that is `C^n` at
`x` with `dg_x(v) ≠ 0`. -/
theorem exists_contMDiffAt_mvfderiv_ne_zero [SeparatingDual 𝕜 E] {x : M} {v : TangentSpace I x}
    (hv : v ≠ 0) (n : ℕ∞ω) :
    ∃ g : M → 𝕜, ContMDiffAt I 𝓘(𝕜) n g x ∧ mvfderiv I g x v ≠ 0 := by
  obtain ⟨g, hg, hgv⟩ := exists_contMDiffAt_mvfderiv_eq_one (I := I) hv n
  exact ⟨g, hg, hgv.symm ▸ one_ne_zero⟩

/-- **A map transverse to an immersed point.** If the differential at `x` of a map `f` into a
manifold with finite-dimensional model is injective, there is a map `ρ` from the target to the model
space of the source, `C^n` at `f x`, such that the differential of `ρ ∘ f` at `x` is bijective: the
preferred chart at `f x` followed by a linear left inverse of the differential. So the level set of
`ρ` through `f x` is transverse to `f` at `x`. -/
theorem exists_contMDiffAt_bijective_mfderiv_comp [CompleteSpace 𝕜]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    (n : WithTop ℕ∞) {f : M → M'} {x : M} (hf : MDifferentiableAt I I' f x)
    (hx : Function.Injective (mfderiv I I' f x)) :
    ∃ ρ : M' → E, ContMDiffAt I' 𝓘(𝕜, E) n ρ (f x) ∧
      Function.Bijective (mfderiv I 𝓘(𝕜, E) (ρ ∘ f) x) := by
  let D : E →L[𝕜] E' := mfderiv I I' f x
  obtain ⟨P, hP⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hx)
  refine ⟨P.toContinuousLinearMap ∘ extChartAt I' (f x),
    P.toContinuousLinearMap.contMDiff.contMDiffAt.comp (f x) contMDiffAt_extChartAt, ?_⟩
  -- The chart has the identity as differential at its centre, so the composite has `P ∘ D = id`.
  have hid : HasMFDerivAt I 𝓘(𝕜, E) ((P.toContinuousLinearMap ∘ extChartAt I' (f x)) ∘ f) x
      (ContinuousLinearMap.id 𝕜 E) :=
    ((P.toContinuousLinearMap.hasMFDerivAt.comp (f x)
      (hasMFDerivAt_extChartAt_self (f x))).comp x hf.hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.ext fun w ↦ DFunLike.congr_fun hP w)
  rw [hid.mfderiv]
  exact Function.bijective_id

/-- If `dg_x(v) ≠ 0`, the hyperplane `ker dg_x` is complementary to the line `𝕜 ∙ v`. -/
theorem isCompl_ker_mvfderiv_span_singleton {g : M → 𝕜} {x : M} {v : TangentSpace I x}
    (hgv : mvfderiv I g x v ≠ 0) :
    IsCompl (LinearMap.ker (mvfderiv I g x : TangentSpace I x →ₗ[𝕜] 𝕜)) (𝕜 ∙ v) :=
  ⟨Submodule.disjoint_span_singleton_of_notMem hgv,
    codisjoint_iff.2 (by rw [sup_comm]; exact LinearMap.span_singleton_sup_ker_eq_top _ hgv)⟩

end TauCeti
