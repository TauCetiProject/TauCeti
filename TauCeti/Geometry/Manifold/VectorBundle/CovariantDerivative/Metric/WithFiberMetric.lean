/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric

/-!
# Connections on a bundle carrying a chosen metric

Let `E` be a real vector bundle with a connection `∇` and a Riemannian metric `g`. The copy
`TauCeti.WithFiberMetric g` of `E` has the sections of `E`, and its fibres carry the inner product
`g`. This file regards `∇` as a connection on the copy
(`CovariantDerivative.withFiberMetric`). Compatibility of the connection on the copy with its
inner product is then compatibility of `∇` with `g`,

`X (g(σ, τ)) = g(∇_X σ, τ) + g(σ, ∇_X τ)`

(`CovariantDerivative.isMetricCompatible_withFiberMetric_iff`), also when the fibres of `E` already
carry a norm which `g` does not induce. Compatibility with a Clifford multiplication does not
involve the metric, and is the same on the copy
(`CovariantDerivative.isCliffordCompatible_withFiberMetric_iff`).

This is the case for a direct sum `E₁ ×ᵇ E₂` of Riemannian bundles, whose fibres carry the maximum
norm. The orthogonal sum of their metrics is a metric on the direct sum
(`Bundle.ContMDiffRiemannianMetric.prod`), and the direct sum `∇¹ ⊕ ∇²` of two metric connections
is compatible with it (`CovariantDerivative.IsMetricCompatible.prod`), also for chosen metrics on
the summands (`CovariantDerivative.IsMetricCompatible.prod_withFiberMetric`).

## Main definitions

* `CovariantDerivative.withFiberMetric`: a connection on `E`, as a connection on the copy of `E`
  carrying a metric.

## Main results

* `CovariantDerivative.isMetricCompatible_withFiberMetric_iff`: metric compatibility on the copy.
* `CovariantDerivative.isCliffordCompatible_withFiberMetric_iff`: Clifford compatibility on the
  copy.
* `CovariantDerivative.IsMetricCompatible.prod_withFiberMetric`,
  `CovariantDerivative.IsMetricCompatible.prod`: the direct sum of metric connections is a metric
  connection for the orthogonal sum of the metrics.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018, Chapter 5.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff InnerProductSpace

namespace CovariantDerivative

section WithFiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] (cov : _root_.CovariantDerivative I F V)

/-- A connection on `V`, as a connection on the copy of `V` whose fibres carry the metric `g`. The
two bundles have the same sections. -/
def withFiberMetric (g : ContinuousRiemannianMetric F V) :
    _root_.CovariantDerivative I F (WithFiberMetric g) where
  toFun := cov.toFun
  isCovariantDerivativeOnUniv := cov.isCovariantDerivativeOnUniv

/-- The connection on the copy is the connection of the original bundle. -/
@[simp]
theorem withFiberMetric_apply (g : ContinuousRiemannianMetric F V) (σ : Π x, V x) (x : M)
    (v : TangentSpace I x) : cov.withFiberMetric g σ x v = cov σ x v :=
  (rfl)

/-- The connection on the copy is `C^k` when the original connection is. -/
instance contMDiffCovariantDerivative_withFiberMetric [IsManifold I 1 M]
    (g : ContinuousRiemannianMetric F V) {k : ℕ∞ω} [h : ContMDiffCovariantDerivative cov k] :
    ContMDiffCovariantDerivative (cov.withFiberMetric g) k :=
  ⟨h.contMDiff⟩

/-- **Clifford compatibility on the copy.** The connection on the copy of `V` carrying `g` is
compatible with a Clifford multiplication `c` and a connection `∇ᵂ` exactly when the original
connection is: the condition does not involve the metric of the fibres. -/
theorem isCliffordCompatible_withFiberMetric_iff (g : ContinuousRiemannianMetric F V)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
    [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W]
    (covW : _root_.CovariantDerivative I G W) (c : Π x, W x →L[ℝ] V x →L[ℝ] V x) :
    (cov.withFiberMetric g).IsCliffordCompatible covW c ↔ cov.IsCliffordCompatible covW c :=
  -- The copy has the fibres, topology and bundle structure of `V`, and the same sections.
  Iff.rfl

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

/-- The covariant derivative of a field of endomorphisms is the same on the copy as on the original
bundle. -/
@[simp]
theorem hom_withFiberMetric_apply [FiniteDimensional ℝ F] (g : ContinuousRiemannianMetric F V)
    (A : Π x, V x →L[ℝ] V x) (x : M) (v : TangentSpace I x) (σ : V x) :
    (cov.withFiberMetric g).hom (cov.withFiberMetric g) A x v σ = cov.hom cov A x v σ :=
  -- The copy has the fibres, topology and bundle structure of `V`, so the same sections are
  -- differentiable, and the connection on the copy is `cov`; `hom` does not use the metric.
  (rfl)

variable {cov} in
/-- **Metric compatibility on the copy.** The connection on the copy of `V` carrying a `C¹` metric
`g` is compatible with its inner product exactly when the original connection satisfies the product
rule for `g`. -/
theorem isMetricCompatible_withFiberMetric_iff [FiniteDimensional ℝ F] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n F V) (hn : 1 ≤ n) :
    (letI : IsContMDiffRiemannianBundle I 1 F (WithFiberMetric g.toContinuousRiemannianMetric) :=
        .of_le hn;
      (cov.withFiberMetric g.toContinuousRiemannianMetric).IsMetricCompatible) ↔
      ∀ {x : M} {X : Π x, TangentSpace I x} {σ τ : (x : M) → V x},
        MDiffAt (T% X) x → MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        mvfderiv I (fun y ↦ g.inner y (σ y) (τ y)) x (X x) =
          g.inner x (cov σ x (X x)) (τ x) + g.inner x (σ x) (cov τ x (X x)) := by
  -- The inner product of the copy is `g` by definition, and the two bundles have the same sections.
  let _ : IsContMDiffRiemannianBundle I 1 F (WithFiberMetric g.toContinuousRiemannianMetric) :=
    .of_le hn
  rw [isMetricCompatible_iff]
  rfl

end WithFiberMetric

section Prod

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]

section Metric

variable {E₁ E₂ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul ℝ (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℝ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁] [ContMDiffVectorBundle ∞ F₁ E₁ IB]
  [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂] [ContMDiffVectorBundle ∞ F₂ E₂ IB]
  {cov₁ : _root_.CovariantDerivative IB F₁ E₁} {cov₂ : _root_.CovariantDerivative IB F₂ E₂}
  {g₁ : ContMDiffRiemannianMetric IB ∞ F₁ E₁} {g₂ : ContMDiffRiemannianMetric IB ∞ F₂ E₂}

/-- **The direct sum of metric connections is a metric connection**, for chosen metrics. If `∇¹`
and `∇²` are compatible with the metrics `g₁` of `E₁` and `g₂` of `E₂`, then `∇¹ ⊕ ∇²` is
compatible with the orthogonal sum of `g₁` and `g₂`. -/
theorem IsMetricCompatible.prod_withFiberMetric
    (h₁ : (cov₁.withFiberMetric g₁.toContinuousRiemannianMetric).IsMetricCompatible)
    (h₂ : (cov₂.withFiberMetric g₂.toContinuousRiemannianMetric).IsMetricCompatible) :
    ((cov₁.prod cov₂).withFiberMetric
      (g₁.prod g₂).toContinuousRiemannianMetric).IsMetricCompatible := by
  rw [isMetricCompatible_withFiberMetric_iff _ (by simp)] at h₁ h₂ ⊢
  intro x X σ τ hX hσ hτ
  rw [Bundle.mdifferentiableAt_section_prod_iff] at hσ hτ
  simp only [ContMDiffRiemannianMetric.prod_inner, prod_apply]
  rw [mvfderiv_fun_add (g₁.mdifferentiableAt_inner (by simp) hσ.1 hτ.1)
    (g₂.mdifferentiableAt_inner (by simp) hσ.2 hτ.2), _root_.add_apply]
  linear_combination h₁ hX hσ.1 hτ.1 + h₂ hX hσ.2 hτ.2

end Metric

variable {E₁ E₂ : B → Type*}
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℝ (E₁ x)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁] [ContMDiffVectorBundle ∞ F₁ E₁ IB]
  [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂] [ContMDiffVectorBundle ∞ F₂ E₂ IB]
  [IsContMDiffRiemannianBundle IB ∞ F₁ E₁] [IsContMDiffRiemannianBundle IB ∞ F₂ E₂]
  {cov₁ : _root_.CovariantDerivative IB F₁ E₁} {cov₂ : _root_.CovariantDerivative IB F₂ E₂}

/-- **The direct sum of metric connections is a metric connection.** If `∇¹` and `∇²` are metric
connections on the Riemannian bundles `E₁` and `E₂`, then `∇¹ ⊕ ∇²` is compatible with the
orthogonal sum of their metrics. -/
theorem IsMetricCompatible.prod (h₁ : cov₁.IsMetricCompatible) (h₂ : cov₂.IsMetricCompatible) :
    ((cov₁.prod cov₂).withFiberMetric
      ((ContMDiffRiemannianMetric.ofInnerProductSpace IB ∞ F₁ E₁).prod
        (.ofInnerProductSpace IB ∞ F₂ E₂)).toContinuousRiemannianMetric).IsMetricCompatible := by
  refine IsMetricCompatible.prod_withFiberMetric
    ((isMetricCompatible_withFiberMetric_iff _ (by simp)).2 fun {_ X _ _} _ hσ hτ ↦ ?_)
    ((isMetricCompatible_withFiberMetric_iff _ (by simp)).2 fun {_ X _ _} _ hσ hτ ↦ ?_)
  · simpa only [ContMDiffRiemannianMetric.ofInnerProductSpace_inner] using
      h₁.mvfderiv_inner_eq X hσ hτ
  · simpa only [ContMDiffRiemannianMetric.ofInnerProductSpace_inner] using
      h₂.mvfderiv_inner_eq X hσ hτ

end Prod

end CovariantDerivative
