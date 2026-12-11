/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Convex
import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Connected.Oscillation

/-!
# Oscillation of Sobolev functions with bounded gradient along segment chains

Let `Ω` be an open subset of a finite-dimensional real inner product space, and suppose that
nearby points of `Ω` are joined in `Ω` by short paths: any two points `x, y ∈ Ω` with
`‖x - y‖ < δ` are joined by three segments in `Ω` of total length at most `C ‖x - y‖`. If moreover
`Ω` is preconnected and covered by `N` balls of radius `δ / 2`, then for every `u ∈ W^{1,p}(Ω)`
whose weak gradient is essentially bounded by `M` on `Ω`, the precise representative `ū` of `u`
satisfies

`|ū(x) - ū(y)| ≤ N C δ M` for all `x, y ∈ Ω`

(`TauCeti.W1p.dist_preciseRepresentative_le_of_segment_chain`). Along each such path the
representative varies by at most `M` times its length
(`TauCeti.W1p.dist_preciseRepresentative_le_of_segment_subset`), so `ū` varies by at most `C δ M`
between points at distance less than `δ`, and the balls of the cover chain any point of the
preconnected set `Ω` to any other (`IsPreconnected.dist_le_card_mul_of_dist_lt`).

For `u ∈ W^{1,∞}(Ω)` this is the **Poincaré–Wirtinger inequality at `p = ∞`** with an explicit
constant: for every `S ⊆ Ω` of positive measure,

`‖u - ⨍_S u‖_{L^∞(Ω)} ≤ N C δ ‖∇u‖_{L^∞(Ω)}`

(`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_segment_chain`). The constant depends on `Ω`
only through the chain data `C`, `δ` and the number `N` of balls. Bounded Lipschitz domains have
such chain data (`Set.IsLipschitzDomain.exists_segment_chain`); the resulting oscillation bound on
them is in `TauCeti.Analysis.Sobolev.LipschitzDomain.Oscillation`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.8.1 and §5.8.2.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Metric TauCeti.MeasureTheory
open scoped ENNReal NNReal Finset

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Oscillation along chart chains.** Suppose that any two points of the preconnected open set
`Ω` at distance less than `δ` are joined in `Ω` by three segments of total length at most `C` times
their distance, and that `Ω` is covered by the balls of radius `δ / 2` about the points of `t`.
Then the precise representative of a Sobolev function whose weak gradient is essentially bounded
by `M` on `Ω` varies by at most `#t * C * δ * M` on `Ω`. -/
theorem W1p.dist_preciseRepresentative_le_of_segment_chain (u : W1p μ Ω p) {M : ℝ≥0}
    (hM : ∀ᵐ x ∂μ.restrict Ω, ‖W1p.gradient u x‖ ≤ M) (hΩ : IsPreconnected (Ω : Set E))
    {C δ : ℝ≥0} (hchain : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < δ → ∃ a b, segment ℝ x a ⊆ Ω ∧
      segment ℝ a b ⊆ Ω ∧ segment ℝ b y ⊆ Ω ∧ dist x a + dist a b + dist b y ≤ C * dist x y)
    {t : Finset E} (ht : (Ω : Set E) ⊆ ⋃ c ∈ t, ball c (δ / 2)) {x y : E} (hx : x ∈ Ω)
    (hy : y ∈ Ω) :
    dist (preciseRepresentative μ (W1p.value u) x) (preciseRepresentative μ (W1p.value u) y) ≤
      #t * C * δ * M := by
  rw [mul_assoc, mul_assoc]
  refine hΩ.dist_le_card_mul_of_dist_lt (fun z hz w hw hzw ↦ ?_) ht hx hy
  obtain ⟨a, b, hza, hab, hbw, hlen⟩ := hchain z hz w hw hzw
  calc _ ≤ M * (dist z a + dist a b + dist b w) :=
        W1p.dist_preciseRepresentative_le_of_segment_subset u hM hza hab hbw
    _ ≤ M * (C * δ) := by gcongr; exact hlen.trans (by gcongr)
    _ = C * (δ * M) := by ring

/-- **The Poincaré–Wirtinger inequality at `p = ∞`, with the chart-chain constant.** Under the
hypotheses of `TauCeti.W1p.dist_preciseRepresentative_le_of_segment_chain`, every
`u ∈ W^{1,∞}(Ω)` deviates from its mean over a set `S ⊆ Ω` of positive measure by at most
`#t * C * δ` times the `L^∞` norm of its weak gradient. -/
theorem W1p.eLpNorm_value_sub_setAverage_le_of_segment_chain (u : W1p μ Ω ∞)
    (hΩ : IsPreconnected (Ω : Set E)) {C δ : ℝ≥0}
    (hchain : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < δ → ∃ a b, segment ℝ x a ⊆ Ω ∧
      segment ℝ a b ⊆ Ω ∧ segment ℝ b y ⊆ Ω ∧ dist x a + dist a b + dist b y ≤ C * dist x y)
    {t : Finset E} (ht : (Ω : Set E) ⊆ ⋃ c ∈ t, ball c (δ / 2)) {S : Set E} (hS : S ⊆ Ω)
    (hS0 : μ S ≠ 0) :
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in S, W1p.value u y ∂μ) ∞ (μ.restrict Ω) ≤
      ENNReal.ofReal (#t * C * δ) * ‖W1p.gradient u‖ₑ := by
  -- `Ω` lies in finitely many balls, so it is bounded and `S` has finite measure.
  have hSfin : μ S ≠ ∞ :=
    (((Bornology.isBounded_biUnion_finset t).2 fun _ _ ↦ isBounded_ball).subset
      (hS.trans ht)).measure_lt_top.ne
  set ū := preciseRepresentative μ (W1p.value u)
  set K : ℝ := #t * C * δ * ‖W1p.gradient u‖₊
  have hosc {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) : dist (ū x) (ū y) ≤ K :=
    W1p.dist_preciseRepresentative_le_of_segment_chain u (Lp.ae_norm_le_norm_top _) hΩ hchain
      ht hx hy
  have hae : W1p.value u =ᵐ[μ.restrict S] ū :=
    ae_restrict_of_ae_restrict_of_subset hS (W1p.ae_eq_preciseRepresentative u)
  -- The mean over `S` is the mean of `ū`, which lies within `K` of each value of `ū` on `Ω`.
  have hint : IntegrableOn ū S μ := by
    have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSfin
    exact (((Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono hS le_rfl)).integrable
      le_top).congr hae
  have havg : ⨍ y in S, W1p.value u y ∂μ = ⨍ y in S, ū y ∂μ := by
    rw [setAverage_eq, setAverage_eq, integral_congr_ae hae]
  have hbound : ∀ᵐ x ∂μ.restrict Ω, ‖W1p.value u x - ⨍ y in S, W1p.value u y ∂μ‖ ≤ K := by
    filter_upwards [W1p.ae_eq_preciseRepresentative u, ae_restrict_mem Ω.isOpen.measurableSet]
      with x hx hxΩ
    rw [hx, havg, ← dist_eq_norm, dist_comm, ← mem_closedBall]
    exact (convex_closedBall _ _).set_average_mem isClosed_closedBall hS0 hSfin
      ((ae_restrict_of_ae_restrict_of_subset hS (ae_restrict_mem Ω.isOpen.measurableSet)).mono
        fun y hy ↦ hosc hy hxΩ) hint
  have hm : AEStronglyMeasurable (fun x ↦ W1p.value u x - ⨍ y in S, W1p.value u y ∂μ)
      (μ.restrict Ω) := (Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const
  rw [eLpNorm_exponent_top hm]
  refine (eLpNormEssSup_le_of_ae_bound hbound).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, eNorm_eq_nnNorm]

end TauCeti
