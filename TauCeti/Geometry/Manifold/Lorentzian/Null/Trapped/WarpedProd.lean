/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Null.Trapped.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
import TauCeti.Geometry.Manifold.SmoothEmbedding.Slice
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.WarpedProd

/-!
# Trapped fibres of warped products

Let `(M, g)` be a Lorentzian surface, `f` a positive function on it and `(N, h)` a Riemannian
manifold of positive dimension `n`. The fibres `y ↦ (x, y)` of the warped product `g + f² h` are
spacelike immersions of codimension two, with null expansions `θ(u, 0) = n df(u) / f`. Minus the
trace of their second fundamental form is `(n / f) grad f`. So for the time orientation lifted from
`M`, the fibre over `x` is

* trapped exactly when `grad f` is future-directed timelike at `x`;
* marginally trapped exactly when `grad f` is future-directed null at `x`;
* untrapped exactly when `g(grad f, grad f) > 0` at `x`.

## Main results

In the namespace `TauCeti.Manifold.LorentzianMetric`:

* `isSpacelikeCodimTwo_warpedProdTangentSpace_prodMk`: the fibres are spacelike of codimension two.
* `TimeOrientation.isTrappedAt_warpedProd_prodMk_iff`,
  `TimeOrientation.isMarginallyTrappedAt_warpedProd_prodMk_iff` and
  `TimeOrientation.isUntrappedAt_warpedProdTangentSpace_prodMk_iff`: the three conditions for the
  fibres.
* `TimeOrientation.isTrappedAt_or_isTrappedAt_neg_warpedProdTangentSpace_prodMk_iff`: a fibre is
  trapped for one of two opposite time orientations exactly where `grad f` is timelike.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 7 (warped products).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] {k : ℕ∞ω}

namespace LorentzianMetric

omit [FiniteDimensional ℝ F] in
private theorem sq_finrank_div_pos {r : ℝ} (hF : finrank ℝ F ≠ 0) (hr : r ≠ 0) :
    0 < (finrank ℝ F / r) ^ 2 :=
  pow_two_pos_of_ne_zero (div_ne_zero (Nat.cast_ne_zero.2 hF) hr)

variable (g : LorentzianMetric I M k) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f)
  (hf₀ : ∀ x, f x ≠ 0) (h : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y))
  (x : M) (y : N)

omit [FiniteDimensional ℝ E] in
/-- The general statement for the fibres of a warped product, read for the Lorentzian one. -/
private theorem posDef_inducedForm_warpedProdTangentSpace_prodMk :
    ((g.warpedProdTangentSpace f hf hf₀ h).val.inducedForm J
      (fun z ↦ (x, z)) y).toQuadraticMap.PosDef := by
  rw [val_warpedProdTangentSpace]
  exact g.val.posDef_inducedForm_warpedProdTangentSpace_prodMk hf hf₀ x y h

variable (hE : finrank ℝ E = 2)
include hE

/-- The fibres of a Lorentzian warped product over a surface are spacelike immersions of codimension
two. -/
theorem isSpacelikeCodimTwo_warpedProdTangentSpace_prodMk [I.Boundaryless] [J.Boundaryless] :
    (g.warpedProdTangentSpace f hf hf₀ h).IsSpacelikeCodimTwo J (fun z ↦ (x, z)) where
  isImmersion := (isSmoothEmbedding_prodMkRight x).isImmersion
  finrank_add_two := by rw [finrank_prod, hE, add_comm]
  posDef y := g.posDef_inducedForm_warpedProdTangentSpace_prodMk hf hf₀ h x y

namespace TimeOrientation

variable {g}
variable {cov : CovariantDerivative (I.prod J) (E × F)
    (fun p : M × N ↦ TangentSpace (I.prod J) p)}
  (hcov : (g.warpedProdTangentSpace f hf hf₀ h).val.IsLeviCivitaConnection cov) (hk : k ≠ 0)
include hcov hk

omit hE in
private theorem tangentSpaceProdEquiv_neg_traceSecondFundamentalForm :
    tangentSpaceProdEquiv (x, y)
        (-(g.warpedProdTangentSpace f hf hf₀ h).val.traceSecondFundamentalForm J cov
          (fun z ↦ (x, z)) y) =
      ((finrank ℝ F / f x) • g.val.gradient f x, (0 : TangentSpace J y)) := by
  rw [val_warpedProdTangentSpace] at hcov
  rw [val_warpedProdTangentSpace, map_neg,
    ContMDiffNondegenerateMetric.traceSecondFundamentalForm_warpedProdTangentSpace_prodMk _ _ _ _ _
      _ hcov hk, ContinuousLinearEquiv.apply_symm_apply, neg_smul, Prod.neg_mk, neg_neg, neg_zero]

omit hE in
private theorem apply_neg_traceSecondFundamentalForm_self :
    g.warpedProdTangentSpace f hf hf₀ h (x, y)
        (-(g.warpedProdTangentSpace f hf hf₀ h).val.traceSecondFundamentalForm J cov
          (fun z ↦ (x, z)) y)
        (-(g.warpedProdTangentSpace f hf hf₀ h).val.traceSecondFundamentalForm J cov
          (fun z ↦ (x, z)) y) =
      (finrank ℝ F / f x) ^ 2 * g x (g.val.gradient f x) (g.val.gradient f x) := by
  rw [warpedProdTangentSpace_apply,
    tangentSpaceProdEquiv_neg_traceSecondFundamentalForm hf hf₀ h x y hcov hk]
  simp only [map_smul, smul_apply, smul_eq_mul, map_zero, mul_zero, add_zero]
  ring

omit hE in
private theorem apply_traceSecondFundamentalForm_self :
    g.warpedProdTangentSpace f hf hf₀ h (x, y)
        ((g.warpedProdTangentSpace f hf hf₀ h).val.traceSecondFundamentalForm J cov
          (fun z ↦ (x, z)) y)
        ((g.warpedProdTangentSpace f hf hf₀ h).val.traceSecondFundamentalForm J cov
          (fun z ↦ (x, z)) y) =
      (finrank ℝ F / f x) ^ 2 * g x (g.val.gradient f x) (g.val.gradient f x) := by
  have hself := apply_neg_traceSecondFundamentalForm_self hf hf₀ h x y hcov hk
  rwa [map_neg, map_neg, neg_apply, neg_neg] at hself

/-- **Untrapped fibres.** A fibre of a Lorentzian warped product over a surface is untrapped, for
any time orientation, exactly where the gradient of the warping function is spacelike and
nonzero. -/
theorem isUntrappedAt_warpedProdTangentSpace_prodMk_iff
    (σ : (g.warpedProdTangentSpace f hf hf₀ h).TimeOrientation) (hF : finrank ℝ F ≠ 0) :
    σ.IsUntrappedAt J cov (fun z ↦ (x, z)) y ↔
      0 < g x (g.val.gradient f x) (g.val.gradient f x) := by
  rw [isUntrappedAt_iff_apply_self_pos (by rw [finrank_prod, hE, add_comm])
    (g.posDef_inducedForm_warpedProdTangentSpace_prodMk hf hf₀ h x y),
    apply_traceSecondFundamentalForm_self hf hf₀ h x y hcov hk,
    mul_pos_iff_of_pos_left (sq_finrank_div_pos hF (hf₀ x))]

/-- A fibre of a Lorentzian warped product over a surface is trapped for one of two opposite time
orientations exactly where the gradient of the warping function is timelike. -/
theorem isTrappedAt_or_isTrappedAt_neg_warpedProdTangentSpace_prodMk_iff
    (σ : (g.warpedProdTangentSpace f hf hf₀ h).TimeOrientation) (hF : finrank ℝ F ≠ 0) :
    σ.IsTrappedAt J cov (fun z ↦ (x, z)) y ∨ (-σ).IsTrappedAt J cov (fun z ↦ (x, z)) y ↔
      g x (g.val.gradient f x) (g.val.gradient f x) < 0 := by
  rw [isTrappedAt_or_isTrappedAt_neg_iff (by rw [finrank_prod, hE, add_comm])
    (g.posDef_inducedForm_warpedProdTangentSpace_prodMk hf hf₀ h x y),
    apply_traceSecondFundamentalForm_self hf hf₀ h x y hcov hk,
    ← smul_eq_mul, smul_neg_iff_of_pos_left (sq_finrank_div_pos hF (hf₀ x))]

variable (τ : g.TimeOrientation) (hfx : 0 < f x) (hF : finrank ℝ F ≠ 0)
include hfx hF

omit hE in
/-- Minus the trace of the second fundamental form of a fibre is future-directed causal exactly when
the gradient of the warping function is. -/
private theorem isFutureCausal_neg_traceSecondFundamentalForm_iff :
    (τ.warpedProd hf hf₀ h).IsFutureCausal
        (-(g.warpedProdTangentSpace f hf hf₀ h).val.traceSecondFundamentalForm J cov
          (fun z ↦ (x, z)) y) ↔ τ.IsFutureCausal (g.val.gradient f x) := by
  have hc : 0 < finrank ℝ F / f x := div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF)) hfx
  have hfst := congrArg Prod.fst
    (tangentSpaceProdEquiv_neg_traceSecondFundamentalForm hf hf₀ h x y hcov hk)
  rw [isFutureCausal_warpedProd_iff, hfst, isFutureCausal_smul_iff hc, and_iff_right_iff_imp]
  intro hv
  have hv' := LinearMap.BilinForm.isCausal_iff.1 hv.isCausal
  rw [ContinuousLinearMap.toBilinForm_apply] at hv'
  rw [LinearMap.BilinForm.isCausal_iff, ContinuousLinearMap.toBilinForm_apply,
    apply_neg_traceSecondFundamentalForm_self hf hf₀ h x y hcov hk]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv'.1, fun h0 ↦ ?_⟩
  rw [h0, map_zero, Prod.fst_zero] at hfst
  exact (smul_ne_zero hc.ne' hv'.2) hfst.symm

/-- **Trapped fibres.** The fibre over `x` of a Lorentzian warped product over a surface is trapped
exactly when the gradient of the warping function is future-directed timelike at `x`. -/
theorem isTrappedAt_warpedProd_prodMk_iff :
    (τ.warpedProd hf hf₀ h).IsTrappedAt J cov (fun z ↦ (x, z)) y ↔
      τ.IsFutureTimelike (g.val.gradient f x) := by
  rw [isTrappedAt_iff_isFutureTimelike (by rw [finrank_prod, hE, add_comm])
    (g.posDef_inducedForm_warpedProdTangentSpace_prodMk hf hf₀ h x y), isFutureTimelike_iff,
    isFutureTimelike_iff,
    isFutureCausal_neg_traceSecondFundamentalForm_iff hf hf₀ h x y hcov hk τ hfx hF,
    LinearMap.BilinForm.isTimelike_iff, LinearMap.BilinForm.isTimelike_iff,
    ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    apply_neg_traceSecondFundamentalForm_self hf hf₀ h x y hcov hk,
    ← smul_eq_mul, smul_neg_iff_of_pos_left (sq_finrank_div_pos hF (hf₀ x))]

/-- **Marginally trapped fibres.** The fibre over `x` of a Lorentzian warped product over a surface
is marginally trapped exactly when the gradient of the warping function is future-directed null at
`x`. -/
theorem isMarginallyTrappedAt_warpedProd_prodMk_iff :
    (τ.warpedProd hf hf₀ h).IsMarginallyTrappedAt J cov (fun z ↦ (x, z)) y ↔
      g x (g.val.gradient f x) (g.val.gradient f x) = 0 ∧
        τ.IsFutureCausal (g.val.gradient f x) := by
  rw [isMarginallyTrappedAt_iff_isFutureNullNormal (by rw [finrank_prod, hE, add_comm])
    (g.posDef_inducedForm_warpedProdTangentSpace_prodMk hf hf₀ h x y), isFutureNullNormal_iff,
    isFutureCausal_neg_traceSecondFundamentalForm_iff hf hf₀ h x y hcov hk τ hfx hF,
    apply_neg_traceSecondFundamentalForm_self hf hf₀ h x y hcov hk, mul_eq_zero,
    or_iff_right (sq_finrank_div_pos hF (hf₀ x)).ne']
  exact and_iff_right (neg_mem (ContMDiffNondegenerateMetric.traceSecondFundamentalForm_mem ..))

end TimeOrientation

end LorentzianMetric

end TauCeti.Manifold
