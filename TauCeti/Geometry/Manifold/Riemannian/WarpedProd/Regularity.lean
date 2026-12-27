/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Regularity of the factors of a warped product

Suppose that the warped metric `⟪u₁, v₁⟫ + f(x)² ⟪u₂, v₂⟫` on `M × N` is of class `C^n`. If `N` is
nonempty, the metric of `M` is `C^n`: it is the restriction to a slice `M × {y}`. If `f x ≠ 0` for
some `x`, the metric of `N` is `C^n`: it is `1 / f(x)²` times the restriction to the fibre
`{x} × N`. If `N` has a nonzero tangent vector, `f` is `C^n` at each point where it is continuous,
since `f²` is the squared length of a vertical vector field divided by its squared length in `N`.
For zero-dimensional `N` any other function may be used in place of `f`
(`TauCeti.Manifold.IsWarpedProduct.of_subsingleton`). These are converses of
`TauCeti.Manifold.IsWarpedProduct.isContMDiffRiemannianBundle`.

## Main results

In the namespace `TauCeti.Manifold.IsWarpedProduct`:

* `isContMDiffRiemannianBundle_base`: the metric of the base is `C^n`, if the fibre is nonempty.
* `isContMDiffRiemannianBundle_fiber`: the metric of the fibre is `C^n`, if the warping function is
  nonzero somewhere.
* `contMDiffAt_warping`: the warping function is `C^n` at each point where it is continuous, if the
  fibre has a nonzero tangent vector.
* `exists_contMDiff_ne_zero`: a smooth warped product with nonempty fibre and continuous warping
  function has a smooth nowhere vanishing warping function.
-/

public section

open Bundle FiberBundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)] {n : ℕ∞ω} {f : M → ℝ}

section Metric

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [IsContMDiffRiemannianBundle (I.prod J) n (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p)]

/-- The base of a `C^n` warped product with nonempty fibre has a `C^n` metric. -/
theorem IsWarpedProduct.isContMDiffRiemannianBundle_base (h : IsWarpedProduct I J N f) (y : N) :
    IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x) := by
  have hd (x : M) (u : TangentSpace I x) : tangentSpaceProdEquiv (J := J) (x, y)
      (mfderiv I (I.prod J) (fun z : M ↦ (z, y)) x u) = (u, 0) :=
    (tangentSpaceProdEquiv_apply _ _).trans (mfderiv_prod_left_apply x y u)
  have hy : ContMDiff I (I.prod J) (n + 1) fun z : M ↦ (z, y) :=
    contMDiff_id.prodMk contMDiff_const
  exact hy.isContMDiffRiemannianBundle_of_inner_mfderiv fun x v w ↦ by
    rw [h.inner_eq, hd, hd, inner_zero_left, mul_zero, add_zero]

/-- The fibre of a `C^n` warped product has a `C^n` metric, as soon as the warping function does
not vanish identically. -/
theorem IsWarpedProduct.isContMDiffRiemannianBundle_fiber (h : IsWarpedProduct I J N f) {x : M}
    (hx : f x ≠ 0) : IsContMDiffRiemannianBundle J n F (fun y : N ↦ TangentSpace J y) := by
  obtain ⟨g, hg, hgi⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := I.prod J) (n := n)
    (F := E × F) (E := fun p : M × N ↦ TangentSpace (I.prod J) p)
  refine ⟨_, fun y ↦ (contMDiffAt_bilinearForm_pullback (f := fun z : N ↦ (x, z)) (hg (x, y))
    (contMDiffAt_const.prodMk contMDiffAt_id)).const_smul_section (a := (f x ^ 2)⁻¹),
    fun y v w ↦ ?_⟩
  have hd (u : TangentSpace J y) : tangentSpaceProdEquiv (I := I) (x, y)
      (mfderiv J (I.prod J) (fun z : N ↦ (x, z)) y u) = (0, u) := by
    rw [mfderiv_prod_right, tangentSpaceProdEquiv_apply]
    exact ContinuousLinearMap.inr_apply u
  rw [Pi.smul_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← hgi, h.inner_eq, hd, hd,
    inner_zero_left, zero_add, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero 2 hx)]

end Metric

/-- The warping function of a `C^n` warped product is `C^n` wherever it is continuous, if the fibre
has a nonzero tangent vector. -/
theorem IsWarpedProduct.contMDiffAt_warping [IsManifold I 1 M] [IsManifold J 1 N]
    [IsContMDiffRiemannianBundle (I.prod J) n (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    (h : IsWarpedProduct I J N f) {x : M} (hf : ContinuousAt f x) {y : N} {v : TangentSpace J y}
    (hv : v ≠ 0) : ContMDiffAt I 𝓘(ℝ) n f x := by
  have hx : f x ≠ 0 := fun h₀ ↦ hv (h.eq_zero_of_warping_eq_zero (p := (x, y)) h₀ v)
  have hv' : (0 : ℝ) < inner ℝ v v := real_inner_self_pos.mpr hv
  -- `f²` is the squared length of the vertical field through `v`, up to a constant.
  let V : Π p : M × N, TangentSpace (I.prod J) p := prodVectorField 0 (extend F v)
  have hV : ContMDiffAt (I.prod J) (I.prod J).tangent n (T% V) (x, y) :=
    contMDiffAt_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffAt
      (contMDiffAt_extend J F v)
  have hsq : ContMDiffAt I 𝓘(ℝ) n (fun z ↦ inner ℝ (V (z, y)) (V (z, y)) / inner ℝ v v) x :=
    ((hV.inner_bundle hV).comp x (f := fun z : M ↦ (z, y))
      (contMDiffAt_id.prodMk contMDiffAt_const)).div_const _
  have hVz (z : M) : tangentSpaceProdEquiv (z, y) (V (z, y)) = (0, v) :=
    (tangentSpaceProdEquiv_prodVectorField _ _ _).trans (Prod.ext rfl (extend_apply_self F v))
  have hsq' : (fun z ↦ inner ℝ (V (z, y)) (V (z, y)) / inner ℝ v v) = fun z ↦ f z ^ 2 :=
    funext fun z ↦ by
      rw [h.inner_eq, hVz, inner_zero_left, zero_add, mul_div_cancel_right₀ _ hv'.ne']
  rw [hsq'] at hsq
  have habs : ContMDiffAt I 𝓘(ℝ) n (fun z ↦ √(f z ^ 2)) x :=
    (Real.contDiffAt_sqrt (pow_ne_zero 2 hx)).contMDiffAt.comp x hsq
  -- Near `x` the function has the sign of `f x`.
  rcases hx.lt_or_gt with hneg | hpos
  · refine habs.neg.congr_of_eventuallyEq ?_
    filter_upwards [hf.eventually_lt continuousAt_const hneg] with z hz
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hz, neg_neg]
  · refine habs.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hf hpos] with z hz
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hz]

/-- A smooth warped product with nonempty fibre and continuous warping function `f` is a warped
product with a smooth nowhere vanishing warping function: `f` itself if the fibre has positive
dimension, and the constant `1` otherwise. -/
theorem IsWarpedProduct.exists_contMDiff_ne_zero [IsManifold I 1 M] [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    (h : IsWarpedProduct I J N f) (hf : Continuous f) (y : N) :
    ∃ f' : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f' ∧ (∀ x, f' x ≠ 0) ∧ IsWarpedProduct I J N f' := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · exact ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ one_ne_zero, h.of_subsingleton _⟩
  · have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
    obtain ⟨v, hv⟩ := exists_ne (0 : F)
    exact ⟨f, fun x ↦ h.contMDiffAt_warping hf.continuousAt (y := y) (v := v) hv,
      h.warping_ne_zero y, h⟩

end TauCeti.Manifold
