/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.InfinitesimalAction
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HilbertSchmidt
import TauCeti.Analysis.InnerProductSpace.IsometricSMul
import TauCeti.Geometry.Lie.FundamentalVectorField.Adjoint
import TauCeti.Topology.Algebra.Lie.Bracket

/-!
# The bracket of the adjoint bundle and covariant derivatives

Let `P → B` be a principal `G`-bundle. The bracket of the Lie algebra of `G` makes the adjoint
bundle `ad P` a bundle of Lie algebras. This file relates this bracket to the covariant derivatives
which one-forms on the total space of `P`, such as connection forms, induce on `ad P`, and to the
fibre metric which an `Ad`-invariant inner product of the Lie algebra induces on `ad P`.

## Main results

* `TauCeti.AssociatedBundle.infinitesimalAction_adjointModule_apply`: the infinitesimal action of
  `ad P` on itself is the bracket.
* `TauCeti.AssociatedBundle.covariantDerivative_lie`: the covariant derivative is a derivation of
  the bracket.
* `TauCeti.AdjointBundle.inner_lie_left`: the bracket with a vector is skew-adjoint for an
  `Ad`-invariant inner product.
* `TauCeti.AssociatedBundle.hilbertSchmidtRiemannianMetric_inner_oneFormAction_left`: so is the
  bracket of `ad P`-valued one-forms with a section, for the Hilbert–Schmidt metric.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.1 (connections on associated bundles and the bundle of Lie algebras).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff InnerProductSpace
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] {HB : Type*} [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] {HG : Type*} [TopologicalSpace HG]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]

section Real

variable [NormedSpace ℝ EB] {IB : ModelWithCorners ℝ EB HB}
  [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] {IG : ModelWithCorners ℝ EG HG} [LieGroup IG ∞ G]

/-- The infinitesimal action of the adjoint bundle on itself is the bracket. -/
@[simp]
theorem infinitesimalAction_adjointModule_apply {x : B} (y z : AdjointBundle IG G P x) :
    infinitesimalAction IB IG P (AdjointModule IG G) x y z = ⁅y, z⁆ := by
  obtain ⟨p, X, rfl⟩ := exists_mk y
  obtain ⟨Z, rfl⟩ := (mk_bijective (G := G) (F := AdjointModule IG G) p).2 z
  obtain ⟨X, rfl⟩ := AdjointModule.of.surjective X
  rw [infinitesimalAction_mk, AdjointModule.fundamentalLinearMap_eq_lie, AdjointBundle.lie_mk]

/-- **The Leibniz rule for the bracket of the adjoint bundle**: the covariant derivative which a
one-form `A` on the total space induces on `ad(P)` satisfies `∇ ⁅ξ, η⁆ = ⁅∇ ξ, η⁆ + ⁅ξ, ∇ η⁆`. -/
theorem covariantDerivative_lie [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    {ξ η : ∀ y, AdjointBundle IG G P y} {x : B}
    (hξ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, AdjointModule IG G))
      (fun y ↦ TotalSpace.mk' (AdjointModule IG G) y (ξ y)) x)
    (hη : MDifferentiableAt IB (IB.prod 𝓘(ℝ, AdjointModule IG G))
      (fun y ↦ TotalSpace.mk' (AdjointModule IG G) y (η y)) x) (v : TangentSpace IB x) :
    covariantDerivative (F := AdjointModule IG G) A (fun y ↦ ⁅ξ y, η y⁆) x v =
      ⁅covariantDerivative (F := AdjointModule IG G) A ξ x v, η x⁆ +
        ⁅ξ x, covariantDerivative (F := AdjointModule IG G) A η x v⁆ := by
  have hβ (g : G) (X Y : AdjointModule IG G) :
      lieL ℝ (AdjointModule IG G) (AdjointModule IG G) (g • X) (g • Y) =
        g • lieL ℝ (AdjointModule IG G) (AdjointModule IG G) X Y := by
    rw [lieL_apply, lieL_apply, AdjointModule.smul_lie]
  have hlie (y : B) (a b : AdjointBundle IG G P y) : bilinearMap _ hβ y a b = ⁅a, b⁆ := by
    obtain ⟨p, X, rfl⟩ := exists_mk a
    obtain ⟨Z, rfl⟩ := (mk_bijective (G := G) (F := AdjointModule IG G) p).2 b
    rw [bilinearMap_mk, lieL_apply, AdjointBundle.lie_mk]
  simpa only [hlie] using covariantDerivative_bilinearMap A _ hβ hξ hη v

end Real

section Metric

variable [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG] {IG : ModelWithCorners ℝ EG HG}
  [LieGroup IG ∞ G] [IsIsometricSMul G (AdjointModule IG G)]

omit [ChartedSpace HB B] [TopologicalSpace HB] [NormedAddCommGroup EB] in
/-- **The bracket of the adjoint bundle is skew-adjoint** for the fibre metric induced by an
`Ad`-invariant inner product: `⟪⁅a, y⁆, b⟫ = -⟪a, ⁅b, y⁆⟫`. -/
theorem _root_.TauCeti.AdjointBundle.inner_lie_left {x : B} (a y b : AdjointBundle IG G P x) :
    ⟪⁅a, y⁆, b⟫_ℝ = -⟪a, ⁅b, y⁆⟫_ℝ := by
  rw [inner_eq_bilinMap, inner_eq_bilinMap, ← lie_skew a y, ← lie_skew b y, map_neg, map_neg,
    neg_apply, neg_neg, AdjointBundle.bilinMap_lie_eq_neg_bilinMap_lie
      isBoundedBilinearMap_inner_toContinuousLinearMap_smul_smul, neg_neg]

variable [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] {IB : ModelWithCorners ℝ EB HB}
  [IsManifold IB ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]

/-- The action of a section of `ad(P)` on `ad(P)`-valued one-forms through the bracket is
skew-adjoint for the Hilbert–Schmidt inner product, if the inner product of the Lie algebra is
`Ad`-invariant. -/
theorem hilbertSchmidtRiemannianMetric_inner_oneFormAction_left {x : B}
    (a b : TangentSpace IB x →L[ℝ] AdjointBundle IG G P x) (y : AdjointBundle IG G P x) :
    (hilbertSchmidtRiemannianMetric IB B ∞ (AdjointModule IG G) (AdjointBundle IG G P)).inner x
        (oneFormAction IB IG P (AdjointModule IG G) x a y) b =
      -(hilbertSchmidtRiemannianMetric IB B ∞ (AdjointModule IG G) (AdjointBundle IG G P)).inner x
        a (oneFormAction IB IG P (AdjointModule IG G) x b y) := by
  simp only [hilbertSchmidtRiemannianMetric_inner,
    ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _
      (stdOrthonormalBasis ℝ (TangentSpace IB x)), oneFormAction_apply,
    infinitesimalAction_adjointModule_apply, AdjointBundle.inner_lie_left, Finset.sum_neg_distrib]

end Metric

end TauCeti.AssociatedBundle
