/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Contour
public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.BrownianMotion.Excursion
public import TauCeti.Probability.GaltonWatson.ConditionedTree
public import TauCeti.Topology.ContinuousMap.Vervaat
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.BrownianMotion.Excursion.PlaneTree
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.GaltonWatson.GeometricOffspring
import TauCeti.Probability.GaltonWatson.JointLimit
import TauCeti.Probability.GaltonWatson.VervaatLimit
import TauCeti.Topology.UnitInterval.Half

/-!
# Vervaat's theorem

Let `b` be a Brownian bridge on `[0, 1]`. Its Vervaat transform `ContinuousMap.vervaat b` is the
path obtained by exchanging the parts of `b` before and after its first minimum, and subtracting the
minimum. Vervaat's theorem states that this path is a normalized Brownian excursion: its marginals
have the Itô–McKean densities.

The proof goes through uniform plane trees. The uniform plane tree with `n + 1` vertices is the
Bienaymé–Galton–Watson tree with geometric offspring of parameter `1 / 2`, of variance `2`,
conditioned to have `n + 1` vertices. By the invariance principle for conditioned trees, its contour
function divided by `√(2n)` converges in distribution, in `C([0, 1])`, to the Vervaat transform of a
Brownian bridge. On the other hand, by exact counting, the finite-dimensional marginals of these
contour functions converge to those of the normalized excursion. The two limits agree.

In return, Vervaat's theorem replaces the Vervaat transform of the bridge by any normalized
excursion in the limit theorems for conditioned trees.

## Main results

* `TauCeti.IsBrownianBridge.isNormalizedExcursion_vervaat`: **Vervaat's theorem**.
* `TauCeti.PlaneTree.tendstoInDistribution_contourFunction`: the contour functions of uniform plane
  trees with `n + 1` vertices, divided by `√(2n)`, converge in distribution in `C([0, 1])` to the
  normalized excursion.
* `TauCeti.IsNormalizedExcursion.tendsto_integral_interpolate_lukasiewiczPath_sizeConditionedLaw`:
  the Łukasiewicz paths of the trees with a critical offspring law of finite variance `σ² > 0` and
  span `1`, conditioned to have `n` vertices and divided by `σ √n`, converge in distribution in
  `C([0, 1])` to the normalized excursion.

## References

* W. Vervaat, *A relation between Brownian bridge and Brownian excursion*, Ann. Probab. 7 (1979),
  143–149, Theorem 1, p. 143. There the excursion is defined from the Brownian path between its
  zeros around time `1`.
* J.-F. Le Gall, G. Miermont, *Scaling limits of random trees and planar maps*,
  arXiv:1101.4856v2, Theorem 2.10 and its proof, pp. 12–14, for the contour functions of uniform
  plane trees and the computation of their marginals.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean:
  two earlier formalizations of Vervaat's theorem. In the module
  `BGW.ContinuumTrees.StandardBrownianExcursion`, the theorem `law_eq_vervaatBridge` is for the
  Brownian bridge in `C([0, 1])`. The excursion there is the Euclidean norm of three independent
  bridges, whose marginal densities are computed in `map_eval_law_eq_withDensity`, and the proof
  shifts it cyclically by an independent uniform time. In the module `BGW.StableTrees.VervaatIto`,
  the theorem `map_vervaatD_stableBridgeLaw` is for the stable bridges of index in `(1, 2]`, in the
  Skorokhod space, with the excursion defined from Itô's measure. Its proof, like the one here,
  compares two limits of the same conditioned trees.
-/

public section

open ContinuousMap Filter MeasureTheory Measure ProbabilityTheory TauCeti.Probability unitInterval
open scoped BoundedContinuousFunction Topology

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {b e : Ω → C(I, ℝ)} {P : Measure Ω}

/-- The contour function of a uniform plane tree with `n + 1` vertices, divided by `√(2n)`,
converges in distribution to the Vervaat transform of a Brownian bridge. -/
private theorem IsBrownianBridge.tendstoInDistribution_contourFunction [IsProbabilityMeasure P]
    (hb : IsBrownianBridge b P) :
    TendstoInDistribution (fun (n : ℕ) (T : PlaneTree Unit) ↦ (√(2 * n))⁻¹ • T.contourFunction)
      atTop (fun ω ↦ vervaat (b ω)) (fun n ↦ uniformOn {T | T.size = n + 1}) P := by
  -- The uniform plane tree is a conditioned tree with geometric offspring of parameter `1 / 2`.
  have hmean : (geometricMeasure half).offspringMean = 1 := by norm_num
  have hvar : Var[fun k : ℕ ↦ (k : ℝ); geometricMeasure half] = 2 := by
    rw [variance_natCast_geometricMeasure]
    norm_num
  have hspan := offspringSpan_geometricMeasure half_ne_zero half_ne_one
  have hn := tendsto_add_atTop_nat 1
  -- The invariance principle, with the scale `√(n + 1)`.
  have hlim : TendstoInDistribution
      (fun (n : ℕ) (T : PlaneTree Unit) ↦ (√(n + 1 : ℕ))⁻¹ • T.contourFunction) atTop
      (fun ω ↦ √2 • vervaat (b ω)) (fun n ↦ uniformOn {T | T.size = n + 1}) P := by
    refine tendstoInDistribution_of_forall_integral_tendsto
      (fun _ ↦ Measurable.of_discrete.aemeasurable) fun F ↦ ?_
    simpa [hvar, sizeConditionedLaw_geometric_eq_uniformOn] using
      tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw hmean
        (by simp [hvar]) hn (fun G ↦
          (tendsto_integral_interpolate_lukasiewiczPath_sizeConditionedLaw_of_isBrownianBridge hmean
            (by simp [hvar]) hspan hb G).comp hn)
        (F.compContinuous (.comp .snd .snd))
  -- Change the scale to `√(2n)`.
  have hscale : Tendsto (fun n : ℕ ↦ √(n + 1 : ℕ) / √(2 * n)) atTop (𝓝 (√2)⁻¹) := by
    have h : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (2 * n)) atTop (𝓝 2⁻¹) := by
      simpa [add_comm] using tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 0 1 two_ne_zero
    simpa using h.sqrt
  have hsmul (n : ℕ) (f : C(I, ℝ)) :
      (√(n + 1 : ℕ) / √(2 * n)) • (√(n + 1 : ℕ))⁻¹ • f = (√(2 * n))⁻¹ • f := by
    rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ (by positivity), one_div]
  simpa only [hsmul, inv_smul_smul₀ (Real.sqrt_ne_zero'.2 two_pos)] using
    hlim.smul_of_tendsto hscale

/-- **Vervaat's theorem**: the Vervaat transform of a Brownian bridge is a normalized Brownian
excursion. -/
theorem IsBrownianBridge.isNormalizedExcursion_vervaat (hb : IsBrownianBridge b P) :
    IsNormalizedExcursion (fun ω ↦ vervaat (b ω)) P :=
  have := hb.isProbabilityMeasure
  PlaneTree.isNormalizedExcursion_of_tendstoInDistribution_contourFunction (T := fun _ ↦ id)
    (fun _ ↦ .id) tendsto_id hb.tendstoInDistribution_contourFunction

/-- **The contour of a uniform plane tree converges to the normalized excursion.** Let `T i` be a
uniform plane tree with `n i + 1` vertices, where `n i → ∞`, and let `e` be a normalized Brownian
excursion. Then the contour function of `T i`, divided by `√(2 n i)`, converges in distribution in
`C([0, 1])` to `e`. Conversely, every limit in distribution of these paths along a nontrivial filter
is a normalized excursion
(`TauCeti.PlaneTree.isNormalizedExcursion_of_tendstoInDistribution_contourFunction`). -/
theorem PlaneTree.tendstoInDistribution_contourFunction [IsProbabilityMeasure P] {ι : Type*}
    {l : Filter ι} {n : ι → ℕ} {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)]
    {μ : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (μ i)] {T : ∀ i, Ω' i → PlaneTree Unit}
    (hT : ∀ i, HasLaw (T i) (uniformOn {T | T.size = n i + 1}) (μ i)) (hn : Tendsto n l atTop)
    (he : IsNormalizedExcursion e P) :
    TendstoInDistribution (fun i ω ↦ (√(2 * n i))⁻¹ • (T i ω).contourFunction) l e μ P := by
  obtain ⟨Q, hb⟩ := exists_isBrownianBridge
  have := hb.isProbabilityMeasure
  have h := (hb.tendstoInDistribution_contourFunction.comp_tendsto hn).comp_hasLaw hT
  exact h.congr_map h.forall_aemeasurable he.aemeasurable (.of_forall fun _ ↦ rfl)
    (he.iff_identDistrib.1 hb.isNormalizedExcursion_vervaat).map_eq

/-- **The Łukasiewicz path of large critical trees converges to the normalized excursion.** Let `ν`
be a probability measure on `ℕ` of mean `1`, finite variance `σ² > 0` and span `1`, and let `e` be a
normalized Brownian excursion. Take the Łukasiewicz path of the Bienaymé–Galton–Watson tree of
offspring law `ν` conditioned to have `n` vertices, divide it by `σ √n` and interpolate it on
`[0, 1]` at speed `n`. As `n → ∞`, the mean of every bounded continuous function of this path
converges to its mean for `e`. A variance `Var[·; ν]` that is infinite is `0` by convention, so
`hvar` contains the finiteness. The conditioned law is the zero measure when the tree has `n`
vertices with probability `0`; by the statement for `F = 1`, this happens for finitely many `n`
only. -/
theorem IsNormalizedExcursion.tendsto_integral_interpolate_lukasiewiczPath_sizeConditionedLaw
    (he : IsNormalizedExcursion e P) {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν])
    (hspan : ν.offspringSpan = 1) (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (interpolate n fun k ↦
        (t.degrees.lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √n))
          ∂ν.sizeConditionedLaw n) atTop (𝓝 (∫ ω, F (e ω) ∂P)) := by
  obtain ⟨Q, hb⟩ := exists_isBrownianBridge
  have hlaw := (he.iff_identDistrib.1 hb.isNormalizedExcursion_vervaat).comp F.continuous.measurable
  have hint : ∫ ω, F (vervaat ω) ∂Q = ∫ ω, F (e ω) ∂P := hlaw.integral_eq
  rw [← hint]
  exact tendsto_integral_interpolate_lukasiewiczPath_sizeConditionedLaw_of_isBrownianBridge
    hmean hvar hspan hb F

end TauCeti
