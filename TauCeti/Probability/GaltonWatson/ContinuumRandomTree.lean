/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.PlaneTree
public import TauCeti.Probability.BrownianMotion.ContinuumRandomTree
public import TauCeti.Probability.GaltonWatson.ConditionedTree
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.PlaneTree.Limit
import TauCeti.Probability.GaltonWatson.JointLimit

/-!
# Large conditioned trees converge to the Brownian continuum random tree

Let `ν` be an offspring law of mean `1`, finite variance `σ² > 0` and span `1`, and let `T n` be the
Bienaymé–Galton–Watson tree of `ν` conditioned to have `n` vertices. This file proves Aldous's
theorem: `T n` with edges of length `σ / √n`, its root and the uniform probability measure on its
vertices converges in distribution, in the rooted Gromov–Hausdorff–Prokhorov space, to the Brownian
continuum random tree, with its root and its mass measure. So the limit depends on `ν` only through
the factor `σ`.

The continuum random tree is the real tree `T_{2e}` coded by `2 e`, where `e` is the Vervaat
transform of a Brownian bridge (`TauCeti.crtMeasure` is its law). With edges of length `1 / √n` the
limit is the tree coded by `(2 / σ) e`.

The proof is that of Le Gall and Miermont. The contour function of `T n` divided by `√n` converges
in distribution to `(2 / σ) e`. The tree coded by a function depends continuously on that function,
and a plane tree with edges of length `a` is at distance at most `2 a` from the tree coded by `a`
times its contour function.

The conditioned law is the zero measure for the sizes `n` that have probability `0`. There are
finitely many of them, but the theorems are for all `n`, so they are stated for the integrals of
bounded continuous functions.

## Main results

In the namespace `MeasureTheory.Measure`:

* `tendsto_integral_scaledTreeClass_sizeConditionedLaw_vervaat`: with edges of length `1 / √n`, the
  limit is the tree coded by `(2 / σ) e`, where `e` is the Vervaat transform of any given Brownian
  bridge.
* `tendsto_integral_scaledTreeClass_sizeConditionedLaw_crtMeasure`: with edges of length `σ / √n`,
  the limit is the Brownian continuum random tree.

## References

* D. Aldous, *The continuum random tree III*, Ann. Probab. 21 (1993), 248–289, Theorem 23, p. 280,
  for another topology on trees.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), arXiv:1101.4856v2, Theorem 3.9 and its proof, p. 21, for
  uniform plane trees and the pointed Gromov–Hausdorff distance.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  modules `BGW.StableTrees.FiniteVarianceContour` and `BGW.ContinuumTrees.ContourLawConvergence`: an
  earlier formalization of the convergence of the contour functions for critical offspring laws of
  finite variance, and of the passage from contour functions to trees.
-/

public section

open ContinuousMap Filter ProbabilityTheory TauCeti unitInterval
open scoped BoundedContinuousFunction Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- **Aldous's theorem, for the tree coded by a given Brownian bridge.** Let `ν` be an offspring law
of mean `1`, finite variance `σ² > 0` and span `1`, and let `b` be a Brownian bridge. As `n → ∞`,
the tree of offspring law `ν` conditioned to have `n` vertices, with edges of length `1 / √n`, its
root and the uniform measure on its vertices, converges in distribution to the tree coded by
`2 / σ` times the Vervaat transform of `b`, in the rooted Gromov–Hausdorff–Prokhorov space.

A variance `Var[·; ν]` that is infinite is `0` by convention, so `hvar` contains the finiteness. The
conditioned law is the zero measure when the tree has `n` vertices with probability `0`. By the
statement for `F = 1`, this happens for finitely many `n` only. -/
theorem tendsto_integral_scaledTreeClass_sizeConditionedLaw_vervaat
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν])
    (hspan : ν.offspringSpan = 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Ω → C(I, ℝ)} (hb : IsBrownianBridge b P) (F : RootedGHPSpace →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (scaledTreeClass t (√n)⁻¹) ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F (codedTreeClass ((2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω))) ∂P)) :=
  have := hb.isProbabilityMeasure
  tendsto_integral_scaledTreeClass
    (Z := fun ω ↦ (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω))
    (fun G ↦
      tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw_vervaat
        hcrit hvar hspan hb (G.compContinuous ⟨fun p ↦ p.2.2, by fun_prop⟩))
    ((measurable_vervaat.comp_aemeasurable hb.aemeasurable).fun_const_smul _)
    (.of_forall fun _ ↦ by positivity)
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)) F

/-- **Aldous's theorem.** Let `ν` be an offspring law of mean `1`, finite variance `σ² > 0` and span
`1`. As `n → ∞`, the tree of offspring law `ν` conditioned to have `n` vertices, with edges of
length `σ / √n`, its root and the uniform measure on its vertices, converges in distribution to the
Brownian continuum random tree, in the rooted Gromov–Hausdorff–Prokhorov space. A variance
`Var[·; ν]` that is infinite is `0` by convention, so `hvar` contains the finiteness. The
conditioned law is the zero measure when the tree has `n` vertices with probability `0`, which
happens for finitely many `n` only. -/
theorem tendsto_integral_scaledTreeClass_sizeConditionedLaw_crtMeasure
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν])
    (hspan : ν.offspringSpan = 1) (F : RootedGHPSpace →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (scaledTreeClass t (√Var[fun k : ℕ ↦ (k : ℝ); ν] / √n))
      ∂ν.sizeConditionedLaw n) atTop (𝓝 (∫ p, F p ∂crtMeasure)) := by
  obtain ⟨P, hb⟩ := exists_isBrownianBridge
  have hσ : √Var[fun k : ℕ ↦ (k : ℝ); ν] ≠ 0 := Real.sqrt_ne_zero'.2 hvar
  -- Multiply all distances by `σ` in the previous theorem.
  have h := tendsto_integral_scaledTreeClass_sizeConditionedLaw_vervaat hcrit hvar hspan hb
    (F.compContinuous ⟨RootedGHPSpace.scale √Var[fun k : ℕ ↦ (k : ℝ); ν], by fun_prop⟩)
  rw [← hb.hasLaw_crtClass_vervaat.integral_comp F.continuous.aestronglyMeasurable]
  simpa [← codedTreeClass_smul, smul_smul, mul_div_cancel₀ _ hσ, crtClass_def,
    ← div_eq_mul_inv] using h

end MeasureTheory.Measure
