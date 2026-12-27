/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Current.Basic
public import TauCeti.Geometry.Manifold.Current.Integral
import TauCeti.AlgebraicTopology.Singular.Lipschitz.Current.Boundary
import TauCeti.AlgebraicTopology.Singular.Lipschitz.Current.Support
import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent.Riemannian
import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent.Support
import TauCeti.Analysis.Distribution.Rectifiable.Integer.Parametrized

/-!
# The current of a Lipschitz chain is an integral current

Let `M` be a smooth Riemannian manifold without boundary. The current `[σ]` of a Lipschitz simplex
`σ : Δⁿ → M`, integration of forms over `σ`, is integer-rectifiable
(`TauCeti.TopCat.isIntegerRectifiable_lipschitzSimplexCurrent`): in a chart containing its image it
is the pushforward of the current of the standard simplex along a Lipschitz map into a Euclidean
space, and in general it is a finite signed sum of such pieces. Neither injectivity nor full rank is
assumed: overlapping sheets add up, and pieces of lower rank contribute nothing.

Hence the current `[α] = ∑ₖ cₖ [σₖ]` of an integral Lipschitz chain `α = ∑ₖ cₖ σₖ` is
integer-rectifiable, and since `∂[α] = [∂α]` it is a compactly supported integral current
(`TauCeti.TopCat.isCompactlySupportedIntegral_lipschitzSingularChainCurrent`).

## Main results

* `TauCeti.TopCat.toChart_simplexChartCurrent`: the expression in the chart of the current of a
  simplex contained in this chart.
* `TauCeti.TopCat.isIntegerRectifiable_lipschitzSimplexCurrent`,
  `TauCeti.TopCat.isIntegerRectifiable_lipschitzSingularChainCurrent`: the currents of Lipschitz
  simplices and of integral Lipschitz chains are integer-rectifiable.
* `TauCeti.TopCat.isCompactlySupportedIntegral_lipschitzSingularChainCurrent`: the current of an
  integral Lipschitz chain is a compactly supported integral current.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.24 and §4.1.28.
-/

public section

open Bundle CategoryTheory Distribution Manifold MeasureTheory Set
open scoped Bundle ContDiff Distributions Manifold NNReal Simplicial Topology

namespace TauCeti.TopCat

section Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoEMetricSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- In the chart at `x`, the current of a Lipschitz simplex contained in the source of this chart is
the pushforward of the current of the standard simplex along the expression of the simplex. -/
theorem toChart_simplexChartCurrent {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) {K : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) :
    Current.toChart x (simplexChartCurrent (I := I) σ x hx) =
      lipschitzPushforward (simplexCurrent n ⊤) (simplexInChart (I := I) σ x) := by
  ext φ
  let c := (nonempty_simplexChartCutoff (I := I) hx).some
  rw [Current.toChart_apply, simplexChartCurrent_eq_with hx hK c,
    simplexChartCurrentWith_apply c hK,
    lipschitzPushforward_simplexCurrent_apply_of_lipschitzOnWith hK]
  refine setIntegral_congr_fun (isCompact_fullSimplex n).measurableSet fun t ht ↦ ?_
  -- The cutoff is one on the image of the simplex.
  rw [TestForm.chartPullbackCLM_chartExtendCLM_apply_of_mem _ _ _ _ _ _
      (simplexInChart_mem_target_of_mem hx ht), extChartAt_symm_simplexInChart_of_mem hx ht,
    c.eq_one.self_of_nhdsSet _ (mem_range_self _), one_smul]

end Chart

section Integral

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [PseudoEMetricSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- The current of a Lipschitz simplex contained in a chart is integer-rectifiable. -/
theorem isIntegerRectifiable_simplexChartCurrent
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) {K : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) :
    Current.IsIntegerRectifiable (simplexChartCurrent (I := I) σ x hx) := by
  refine Current.isIntegerRectifiable_of_dsupport_subset_source
    ((dsupport_simplexChartCurrent_subset hx hK).trans hx) ?_
  rw [toChart_simplexChartCurrent hx hK]
  exact isIntegerRectifiable_lipschitzPushforward_simplexCurrent hK

variable [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)]

/-- **The current of a Lipschitz simplex in a Riemannian manifold is integer-rectifiable.** -/
theorem isIntegerRectifiable_lipschitzSimplexCurrent
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) :
    Current.IsIntegerRectifiable (lipschitzSimplexCurrent (I := I) σ) := by
  obtain ⟨q, hq⟩ :=
    (eventually_forall_mem_support_subdivision_iterate_range_subset I σ n).exists
  choose x hx using fun v : ((AffineChain.subdivision _ n)^[q] (AffineChain.simplex n)).support ↦
    hq _ v.val v.property
  rw [lipschitzSimplexCurrent_eq_sum_simplexChartCurrent σ q x hx]
  refine .sum fun v _ ↦ .zsmul ?_ _
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_simplexInChart_of_riemannian (hx v)
  exact isIntegerRectifiable_simplexChartCurrent (hx v) hK

/-- **The current of an integral Lipschitz chain in a Riemannian manifold is
integer-rectifiable.** -/
theorem isIntegerRectifiable_lipschitzSingularChainCurrent
    (c : (lipschitzSingularChainComplex M).X n) :
    Current.IsIntegerRectifiable (lipschitzSingularChainCurrent (I := I) n c) := by
  rw [lipschitzSingularChainCurrent_apply, Finsupp.sum]
  exact Current.IsIntegerRectifiable.sum fun σ _ ↦
    (isIntegerRectifiable_lipschitzSimplexCurrent (I := I) σ).zsmul _

variable [LindelofSpace M]

/-- The current of an integral Lipschitz chain is locally integral. -/
theorem isLocallyIntegral_lipschitzSingularChainCurrent
    (c : (lipschitzSingularChainComplex M).X n) :
    Current.IsLocallyIntegral (lipschitzSingularChainCurrent (I := I) n c) := by
  cases n with
  | zero =>
    exact Current.isLocallyIntegral_finZero_iff.2
      (isIntegerRectifiable_lipschitzSingularChainCurrent c)
  | succ n =>
    refine Current.isLocallyIntegral_succ_iff.2
      ⟨isIntegerRectifiable_lipschitzSingularChainCurrent c, ?_⟩
    rw [boundaryCLM_lipschitzSingularChainCurrent]
    exact isIntegerRectifiable_lipschitzSingularChainCurrent _

/-- **The current `[α]` of an integral Lipschitz chain `α` in a Riemannian manifold without boundary
is a compactly supported integral current.** -/
theorem isCompactlySupportedIntegral_lipschitzSingularChainCurrent
    (c : (lipschitzSingularChainComplex M).X n) :
    Current.IsCompactlySupportedIntegral (lipschitzSingularChainCurrent (I := I) n c) :=
  (isLocallyIntegral_lipschitzSingularChainCurrent c).isCompactlySupportedIntegral
    (isCompact_dsupport_lipschitzSingularChainCurrent c)

/-- The current of a Lipschitz simplex in a Riemannian manifold without boundary is a compactly
supported integral current. -/
theorem isCompactlySupportedIntegral_lipschitzSimplexCurrent
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) :
    Current.IsCompactlySupportedIntegral (lipschitzSimplexCurrent (I := I) σ) := by
  have h := isCompactlySupportedIntegral_lipschitzSingularChainCurrent (I := I)
    ((lipschitzSingularSubcomplex M).toSSet.ιChainComplex
      (R := ModuleCat.of ℤ (ULift ℤ)) σ (ULift.up 1))
  rwa [lipschitzSingularChainCurrent_ι, one_smul] at h

end Integral

end TauCeti.TopCat
