/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Current.Basic
public import TauCeti.Geometry.Manifold.Current.Boundary
import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent.Support

/-!
# Support of the current of a Lipschitz chain

The current of a Lipschitz simplex in a smooth Riemannian manifold without boundary is supported in
the image of the simplex, and the current of a Lipschitz chain in the union of the images of the
simplices with nonzero coefficient. In particular both have compact support. The inclusion can be
strict, since the currents of different simplices can cancel.

## Main results

* `TauCeti.TopCat.dsupport_lipschitzSimplexCurrent_subset`: the support of `[σ]` lies in the image
  of `σ`.
* `TauCeti.TopCat.dsupport_lipschitzSingularChainCurrent_subset`: the support of `[α]` lies in
  `TauCeti.TopCat.lipschitzSingularChainSupport α`.
* `TauCeti.TopCat.isCompact_dsupport_lipschitzSingularChainCurrent`: `[α]` has compact support.
-/

public section

open Bundle CategoryTheory Manifold Set
open scoped Bundle ContDiff Manifold Simplicial

namespace TauCeti.TopCat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoEMetricSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)] {n : ℕ}

/-- The current of a Lipschitz simplex is supported in the image of the simplex. -/
theorem dsupport_lipschitzSimplexCurrent_subset
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) :
    BundleTest.dsupport (lipschitzSimplexCurrent (I := I) σ) ⊆ range (simplexOnFull σ) := by
  obtain ⟨q, hq⟩ :=
    (eventually_forall_mem_support_subdivision_iterate_range_subset I σ n).exists
  choose x hx using fun v : ((AffineChain.subdivision _ n)^[q] (AffineChain.simplex n)).support ↦
    hq _ v.val v.property
  rw [lipschitzSimplexCurrent_eq_sum_simplexChartCurrent σ q x hx]
  refine (Current.dsupport_sum_subset _ _).trans (iUnion₂_subset fun v _ ↦ ?_)
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_simplexInChart_of_riemannian (hx v)
  exact (Current.dsupport_zsmul_subset _ _).trans
    ((dsupport_simplexChartCurrent_subset (hx v) hK).trans
      (range_simplexOnFull_lipschitzSimplexCompAffine_subset σ v.val))

/-- The current of a Lipschitz simplex has compact support. -/
theorem isCompact_dsupport_lipschitzSimplexCurrent
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) :
    IsCompact (BundleTest.dsupport (lipschitzSimplexCurrent (I := I) σ)) :=
  (isCompact_range_simplexOnFull σ).of_isClosed_subset
    (BundleTest.isClosed_dsupport _) (dsupport_lipschitzSimplexCurrent_subset σ)

/-- The current of a Lipschitz chain is supported in the support of the chain, the union of the
images of its simplices with nonzero coefficient. -/
theorem dsupport_lipschitzSingularChainCurrent_subset
    (c : (lipschitzSingularChainComplex M).X n) :
    BundleTest.dsupport (lipschitzSingularChainCurrent (I := I) n c) ⊆
      lipschitzSingularChainSupport c := by
  rw [lipschitzSingularChainCurrent_apply, Finsupp.sum]
  refine (Current.dsupport_sum_subset _ _).trans (iUnion₂_subset fun σ hσ ↦ ?_)
  refine ((Current.dsupport_zsmul_subset _ _).trans
    (dsupport_lipschitzSimplexCurrent_subset σ)).trans ?_
  rintro _ ⟨t, rfl⟩
  exact (mem_lipschitzSingularChainSupport_iff _ _).2
    ⟨σ, Finsupp.mem_support_iff.1 hσ, fullSimplexEquivStdSimplex n t,
      (simplexOnFull_apply σ t).symm⟩

/-- The current of a Lipschitz chain has compact support. -/
theorem isCompact_dsupport_lipschitzSingularChainCurrent
    (c : (lipschitzSingularChainComplex M).X n) :
    IsCompact (BundleTest.dsupport (lipschitzSingularChainCurrent (I := I) n c)) :=
  (isCompact_lipschitzSingularChainSupport c).of_isClosed_subset
    (BundleTest.isClosed_dsupport _) (dsupport_lipschitzSingularChainCurrent_subset c)

end TauCeti.TopCat
