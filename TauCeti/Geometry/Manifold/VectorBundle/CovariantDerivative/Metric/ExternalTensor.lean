/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExternalTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Riemannian

/-!
# The external tensor product of metric connections is metric

Let `∇¹` be a connection on a real vector bundle `V` over `M` and `∇²` one on a real vector bundle
`W` over `N`, whose fibres are finite-dimensional inner product spaces with `C¹` fibre metrics.
Give the fibres `V x ⊗ W y` of the external tensor product `V ⊠ W` over `M × N` the tensor product
metric `⟪v ⊗ w, v' ⊗ w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫` (`TauCeti.ExternalTensor.instInnerProductSpace`). If
`∇¹` and `∇²` are metric, then so is their external tensor product `∇¹ ⊠ ∇²`
(`CovariantDerivative.IsMetricCompatible.externalTensor`). This supplies the metric compatibility
hypothesis of `CovariantDerivative.IsMetricCompatible.isFormalAdjoint_smoothRoughLaplacian` for
`V ⊠ W`. Applying that theorem also needs a boundaryless, sigma-compact base `M × N` carrying a
smooth Riemannian metric, for example `Bundle.ContMDiffRiemannianMetric.prodTangentSpace`, and
its Levi-Civita connection.

The defect `(X, σ, τ) ↦ X⟪σ, τ⟫ - ⟪∇_X σ, τ⟫ - ⟪σ, ∇_X τ⟫` of metric compatibility is tensorial
(`CovariantDerivative.derivMetricTensor`), so it is determined by its values on the pure tensors
`v ⊗ w` and `v' ⊗ w'` of each fibre. For arbitrary connections these values are
`D¹(v, v', X₁) ⟪w, w'⟫ + ⟪v, v'⟫ D²(w, w', X₂)` at `X = (X₁, X₂)`, where `D¹` and `D²` are the
defects of `∇¹` and `∇²` (`CovariantDerivative.derivMetricTensor_externalTensor_tmul`). Indeed,
evaluate the defects on the sections `σ(x, y) = s(x) ⊗ t(y)` and `τ(x, y) = s'(x) ⊗ t'(y)` built
from sections `s`, `s'` of `V` and `t`, `t'` of `W` through the given vectors. The function
`⟪σ, τ⟫(x, y) = ⟪s, s'⟫(x) ⟪t, t'⟫(y)` has derivative `X₁⟪s, s'⟫ ⟪t, t'⟫ + ⟪s, s'⟫ X₂⟪t, t'⟫`
along `X`, and the Leibniz rule `(∇¹ ⊠ ∇²)_X σ = ∇¹_{X₁} s ⊗ t + s ⊗ ∇²_{X₂} t`
(`CovariantDerivative.externalTensor_tmul_apply`) expands `⟪∇_X σ, τ⟫ + ⟪σ, ∇_X τ⟫` into the same
expression with the derivatives of `⟪s, s'⟫` and `⟪t, t'⟫` replaced by the corresponding terms for
`∇¹` and `∇²`.

## Main results

* `CovariantDerivative.derivMetricTensor_externalTensor_tmul`: the defect of metric compatibility
  of `∇¹ ⊠ ∇²` on pure tensors, in terms of the defects of `∇¹` and `∇²`.
* `CovariantDerivative.IsMetricCompatible.externalTensor`: the external tensor product of metric
  connections is metric for the tensor product metric.
* `CovariantDerivative.innerCovariantDerivative_externalTensor_tmul`: for the product metric on
  `M × N`, the pointwise energy of pure tensors is
  `⟪∇(s ⊗ t), ∇(s' ⊗ t')⟫ = ⟪∇s, ∇s'⟫ ⟪t, t'⟫ + ⟪s, s'⟫ ⟪∇t, ∇t'⟫`, computed in an orthonormal basis
  of `T(M × N)` made of orthonormal bases of the two factors.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 5
  (metric connections, and the connections they induce on tensor bundles).
-/

public section

open Bundle FiberBundle TauCeti
open scoped Manifold ContDiff TensorProduct InnerProductSpace

namespace CovariantDerivative

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, FiniteDimensional ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
  [∀ y, FiniteDimensional ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle 1 G W J] [IsContMDiffRiemannianBundle J 1 G W]
  (cov₁ : CovariantDerivative I F V) (cov₂ : CovariantDerivative J G W)

/-- **The defect of metric compatibility of `∇¹ ⊠ ∇²` on pure tensors.** The tensor
`(X, σ, τ) ↦ X⟪σ, τ⟫ - ⟪∇_X σ, τ⟫ - ⟪σ, ∇_X τ⟫` of the external tensor product connection, at
`v ⊗ w`, `v' ⊗ w'` and `X = (X₁, X₂)`, is `D¹(v, v', X₁) ⟪w, w'⟫ + ⟪v, v'⟫ D²(w, w', X₂)`, where
`D¹` and `D²` are the corresponding tensors of `∇¹` and `∇²`. -/
@[simp]
theorem derivMetricTensor_externalTensor_tmul (p : M × N) (v v' : V p.1) (w w' : W p.2)
    (X : TangentSpace (I.prod J) p) :
    (cov₁.externalTensor cov₂).derivMetricTensor p (v ⊗ₜ w : ExternalTensor ℝ V W p)
        (v' ⊗ₜ w' : ExternalTensor ℝ V W p) X =
      cov₁.derivMetricTensor p.1 v v' X.1 * ⟪w, w'⟫_ℝ +
        ⟪v, v'⟫_ℝ * cov₂.derivMetricTensor p.2 w w' X.2 := by
  -- Evaluate all three tensors on sections through the given vectors.
  let s := extend F v
  let s' := extend F v'
  let t := extend G w
  let t' := extend G w'
  have hs : MDiffAt (T% s) p.1 := mdifferentiableAt_extend I F _
  have hs' : MDiffAt (T% s') p.1 := mdifferentiableAt_extend I F _
  have ht : MDiffAt (T% t) p.2 := mdifferentiableAt_extend J G _
  have ht' : MDiffAt (T% t') p.2 := mdifferentiableAt_extend J G _
  have key := (cov₁.externalTensor cov₂).derivMetricTensor_apply (X := fun _ ↦ X) p
    (σ := fun q ↦ (s q.1 ⊗ₜ t q.2 : ExternalTensor ℝ V W q))
    (τ := fun q ↦ (s' q.1 ⊗ₜ t' q.2 : ExternalTensor ℝ V W q))
    (ExternalTensor.mdifferentiableAt_totalSpace_tmul hs ht)
    (ExternalTensor.mdifferentiableAt_totalSpace_tmul hs' ht')
  have key₁ := cov₁.derivMetricTensor_apply (X := fun _ ↦ X.1) p.1 hs hs'
  have key₂ := cov₂.derivMetricTensor_apply (X := fun _ ↦ X.2) p.2 ht ht'
  -- The inner product of the two sections is a product of a function of `x` and one of `y`, whose
  -- derivatives along `X` are those of the factors along `X.1` and `X.2`.
  have hinner : (fun q : M × N ↦
      ⟪(s q.1 ⊗ₜ t q.2 : ExternalTensor ℝ V W q), s' q.1 ⊗ₜ t' q.2⟫_ℝ) =
      (fun x ↦ ⟪s x, s' x⟫_ℝ) ∘ Prod.fst * (fun y ↦ ⟪t y, t' y⟫_ℝ) ∘ Prod.snd :=
    funext fun q ↦ ExternalTensor.inner_tmul ..
  rw [hinner, mvfderiv_mul ((hs.inner_bundle hs').comp p mdifferentiableAt_fst)
      ((ht.inner_bundle ht').comp p mdifferentiableAt_snd), add_apply, smul_apply, smul_apply,
    mvfderiv_comp_apply p (hs.inner_bundle hs') mdifferentiableAt_fst,
    mvfderiv_comp_apply p (ht.inner_bundle ht') mdifferentiableAt_snd, mfderiv_fst,
    mfderiv_snd] at key
  -- Expand the inner products of pure tensors by the Leibniz rule for `∇¹ ⊠ ∇²`, then identify
  -- the values of the sections at `p` with the given vectors.
  simp only [externalTensor_tmul_apply cov₁ cov₂ hs ht, externalTensor_tmul_apply cov₁ cov₂ hs' ht',
    inner_add_left, inner_add_right, ExternalTensor.inner_tmul, smul_eq_mul,
    Function.comp_apply] at key
  simp only [s, s', t, t', extend_apply_self] at key key₁ key₂
  rw [key, key₁, key₂]
  -- `TangentSpace (I.prod J) p` is the product of the tangent spaces of the factors only after
  -- unfolding, so `ring!` identifies the projections `fst X` and `snd X` with `X.1` and `X.2`.
  ring!

variable {cov₁ cov₂} in
/-- **The external tensor product of metric connections is metric.** If `∇¹` is metric on `V`
and `∇²` is metric on `W`, then `∇¹ ⊠ ∇²` is metric on `V ⊠ W` for the tensor product metric
`⟪v ⊗ w, v' ⊗ w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫`. -/
theorem IsMetricCompatible.externalTensor (h₁ : cov₁.IsMetricCompatible)
    (h₂ : cov₂.IsMetricCompatible) : (cov₁.externalTensor cov₂).IsMetricCompatible := by
  refine isMetricCompatible_iff_derivMetricTensor_eq_zero.2 (funext fun p ↦ ?_)
  -- The defect is bilinear on the fibre `V p.1 ⊗ W p.2`, so it suffices that it vanishes on pure
  -- tensors.
  refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun v w ↦ ?_)
  refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun v' w' ↦ ?_)
  ext X
  -- `v`, `v'` lie in the fibre of the pullback of `V` at `p`, which is `V p.1` only by
  -- definition, so the vanishing lemmas are instantiated explicitly; likewise for `W`.
  simpa [h₁.derivMetricTensor_apply_eq_zero p.1 v v' X.1,
    h₂.derivMetricTensor_apply_eq_zero p.2 w w' X.2] using
    derivMetricTensor_externalTensor_tmul cov₁ cov₂ p v v' w w' X

section Energy

open TauCeti.Manifold

variable [FiniteDimensional ℝ EM] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ EN] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

omit [IsContMDiffRiemannianBundle I 1 F V] [IsContMDiffRiemannianBundle J 1 G W] in
/-- **The pointwise energy of pure tensors.** For the external tensor product connection and the
product metric, `⟪∇(s ⊗ t), ∇(s' ⊗ t')⟫ = ⟪∇s, ∇s'⟫ ⟪t, t'⟫ + ⟪s, s'⟫ ⟪∇t, ∇t'⟫`. -/
theorem innerCovariantDerivative_externalTensor_tmul {s s' : Π x : M, V x}
    {t t' : Π y : N, W y} {p : M × N} (hs : MDiffAt (T% s) p.1) (hs' : MDiffAt (T% s') p.1)
    (ht : MDiffAt (T% t) p.2) (ht' : MDiffAt (T% t') p.2) :
    (cov₁.externalTensor cov₂).innerCovariantDerivative
        (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q))
        (fun q ↦ (s' q.1 ⊗ₜ[ℝ] t' q.2 : ExternalTensor ℝ V W q)) p =
      cov₁.innerCovariantDerivative s s' p.1 * ⟪t p.2, t' p.2⟫_ℝ +
        ⟪s p.1, s' p.1⟫_ℝ * cov₂.innerCovariantDerivative t t' p.2 := by
  -- Orthonormal bases of the factors combine into an orthonormal basis of the product, whose
  -- vectors lie in one factor each.
  let b₁ := stdOrthonormalBasis ℝ (TangentSpace I p.1)
  let b₂ := stdOrthonormalBasis ℝ (TangentSpace J p.2)
  rw [innerCovariantDerivative_eq_sum _ _ _ p
      ((b₁.prod b₂).map (tangentSpaceProdLinearIsometryEquiv p).symm), Fintype.sum_sum_type,
    innerCovariantDerivative_eq_sum cov₁ s s' p.1 b₁,
    innerCovariantDerivative_eq_sum cov₂ t t' p.2 b₂, Finset.sum_mul, Finset.mul_sum]
  simp only [OrthonormalBasis.map_apply, tangentSpaceProdLinearIsometryEquiv_symm_apply,
    OrthonormalBasis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    LinearMap.inl_apply, LinearMap.inr_apply, tangentSpaceProdEquiv_symm_apply,
    externalTensor_tmul_apply_mk_zero cov₁ cov₂ hs ht,
    externalTensor_tmul_apply_mk_zero cov₁ cov₂ hs' ht',
    externalTensor_tmul_apply_zero_mk cov₁ cov₂ hs ht,
    externalTensor_tmul_apply_zero_mk cov₁ cov₂ hs' ht', ExternalTensor.inner_tmul]

end Energy

end CovariantDerivative
