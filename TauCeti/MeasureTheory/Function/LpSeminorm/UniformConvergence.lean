/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Topology.EMetricSpace.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.ENorm

/-!
# Almost sure uniform convergence from `Lᵖ` bounds on suprema

Let `Y n : T → α → E` be a sequence of families of functions on a measure space `(α, μ)`, indexed by
an arbitrary set `T`, and let `S x ⊆ T` be a set of indices which may depend on the point `x`. The
distance of two families `Z` and `Z'` on `S` is measured by the `Lᵖ` seminorm of the maximal
function `x ↦ ⨆ t ∈ S x, edist (Z t x) (Z' t x)`, with `1 ≤ p`. If the distances of `Y n` to
`Y (n + 1)` are summable, and either `E` is complete or `Y n t x` converges for almost every `x` and
all `t ∈ S x`, then for almost every `x` the functions `t ↦ Y n t x` converge uniformly on `S x`.
For stochastic processes, `T` is the set of times and `S` is for example a deterministic interval of
times, or the random interval of the times before a stopping time.

The supremum is over an arbitrary, possibly uncountable, set. No measurability of the maximal
functions has to be checked separately: the `Lᵖ` seminorm of a function which is not almost
everywhere strongly measurable is `∞`, so that a finite bound contains the measurability.

## Main statements

* `TauCeti.ae_tendstoUniformlyOn_of_tsum_eLpNorm_iSup_edist_ne_top`: summable distances to `Z` give
  almost everywhere uniform convergence to `Z`.
* `TauCeti.ae_tendstoUniformlyOn_of_tsum_eLpNorm_iSup_edist_succ_ne_top`: if the distances between
  consecutive terms are summable, almost everywhere pointwise convergence is uniform.
* `TauCeti.ae_tendstoUniformlyOn_limUnder_of_tsum_eLpNorm_iSup_edist_succ_ne_top`: with values in a
  complete space, summable distances between consecutive terms give almost everywhere uniform
  convergence.
* `TauCeti.ae_eq_of_tendsto_eLpNorm_iSup_edist`: if the distances between two sequences tend to `0`,
  their pointwise limits are almost everywhere equal.
* `TauCeti.eLpNorm_iSup_le_of_ae_tendstoUniformlyOn`: Fatou's lemma for maximal functions.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.1,
  Lemma 1, and §24.4.

## Provenance

The uniform convergence from summable maximal functions is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/Construction.lean` by Rémy Degenne, declaration
`ae_tendstoUniformlyOn_of_controlNormSq_le`. There the exponent is `2` and the functions are the
elementary integrals against a control process.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {α T E : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} {Y : ℕ → T → α → E}
  {Z : T → α → E} {S : α → Set T}

section PseudoEMetricSpace

variable [PseudoEMetricSpace E]

/-- **Uniform convergence from summable distances.** If the `Lᵖ` seminorms of the maximal functions
`⨆ t ∈ S x, edist (Y n t x) (Z t x)` are summable, `1 ≤ p`, then for almost every `x` the functions
`t ↦ Y n t x` converge to `t ↦ Z t x` uniformly on `S x`. -/
theorem ae_tendstoUniformlyOn_of_tsum_eLpNorm_iSup_edist_ne_top (hp : 1 ≤ p)
    (h : ∑' n, eLpNorm (fun x ↦ ⨆ t ∈ S x, edist (Y n t x) (Z t x)) p μ ≠ ∞) :
    ∀ᵐ x ∂μ, TendstoUniformlyOn (fun n t ↦ Y n t x) (fun t ↦ Z t x) atTop (S x) := by
  filter_upwards [ae_tsum_lt_top_of_eLpNorm_le hp h fun n ↦ le_rfl] with x hx
  exact tendstoUniformlyOn_of_edist_le (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
    (.of_forall fun n t ht ↦ le_iSup₂ (f := fun t (_ : t ∈ S x) ↦ edist (Y n t x) (Z t x)) t ht)

/-- **Uniform convergence from summable increments.** If the `Lᵖ` seminorms of the maximal functions
`⨆ t ∈ S x, edist (Y n t x) (Y (n + 1) t x)` are summable, `1 ≤ p`, and `Y n t x → Z t x` for almost
every `x` and all `t ∈ S x`, then for almost every `x` this convergence is uniform on `S x`. -/
theorem ae_tendstoUniformlyOn_of_tsum_eLpNorm_iSup_edist_succ_ne_top (hp : 1 ≤ p)
    (h : ∑' n, eLpNorm (fun x ↦ ⨆ t ∈ S x, edist (Y n t x) (Y (n + 1) t x)) p μ ≠ ∞)
    (hZ : ∀ᵐ x ∂μ, ∀ t ∈ S x, Tendsto (fun n ↦ Y n t x) atTop (𝓝 (Z t x))) :
    ∀ᵐ x ∂μ, TendstoUniformlyOn (fun n t ↦ Y n t x) (fun t ↦ Z t x) atTop (S x) := by
  filter_upwards [ae_tsum_lt_top_of_eLpNorm_le hp h fun n ↦ le_rfl, hZ] with x hx hZx
  -- The distance to the limit is at most the tail of the series of the maximal functions.
  refine tendstoUniformlyOn_of_edist_le (ENNReal.tendsto_sum_nat_add _ hx.ne)
    (.of_forall fun n t ht ↦ ?_)
  simpa only [add_comm n] using edist_le_tsum_of_edist_le_of_tendsto
    (fun n ↦ ⨆ t ∈ S x, edist (Y n t x) (Y (n + 1) t x))
    (fun m ↦ le_iSup₂ (f := fun t (_ : t ∈ S x) ↦ edist (Y m t x) (Y (m + 1) t x)) t ht)
    (hZx t ht) n

/-- **Uniform convergence from summable increments**, with values in a complete space. If the `Lᵖ`
seminorms of the maximal functions `⨆ t ∈ S x, edist (Y n t x) (Y (n + 1) t x)` are summable,
`1 ≤ p`, then for almost every `x` the functions `t ↦ Y n t x` converge uniformly on `S x` to their
pointwise limit. -/
theorem ae_tendstoUniformlyOn_limUnder_of_tsum_eLpNorm_iSup_edist_succ_ne_top [CompleteSpace E]
    [Nonempty E] (hp : 1 ≤ p)
    (h : ∑' n, eLpNorm (fun x ↦ ⨆ t ∈ S x, edist (Y n t x) (Y (n + 1) t x)) p μ ≠ ∞) :
    ∀ᵐ x ∂μ, TendstoUniformlyOn (fun n t ↦ Y n t x) (fun t ↦ limUnder atTop fun n ↦ Y n t x)
      atTop (S x) := by
  refine ae_tendstoUniformlyOn_of_tsum_eLpNorm_iSup_edist_succ_ne_top
    (Z := fun t x ↦ limUnder atTop fun n ↦ Y n t x) hp h ?_
  filter_upwards [ae_tsum_lt_top_of_eLpNorm_le hp h fun n ↦ le_rfl] with x hx t ht
  exact (cauchySeq_of_edist_le_of_tsum_ne_top
    (fun n ↦ ⨆ t ∈ S x, edist (Y n t x) (Y (n + 1) t x))
    (fun n ↦ le_iSup₂ (f := fun t (_ : t ∈ S x) ↦ edist (Y n t x) (Y (n + 1) t x)) t ht)
    hx.ne).tendsto_limUnder

end PseudoEMetricSpace

/-- **Uniqueness of the limits under vanishing maximal distance.** If the `Lᵖ` seminorms of the
maximal functions `⨆ t ∈ S x, edist (Y i t x) (Y' i t x)` tend to `0`, `p ≠ 0`, and for almost every
`x` and all `t ∈ S x` the families `Y i t x` and `Y' i t x` tend to `Z t x` and `Z' t x`, then for
almost every `x` the limits `Z t x` and `Z' t x` are equal for all `t ∈ S x`. -/
theorem ae_eq_of_tendsto_eLpNorm_iSup_edist [EMetricSpace E] {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {Y Y' : ι → T → α → E} {Z' : T → α → E} (hp : p ≠ 0)
    (h : Tendsto (fun i ↦ eLpNorm (fun x ↦ ⨆ t ∈ S x, edist (Y i t x) (Y' i t x)) p μ) l (𝓝 0))
    (hZ : ∀ᵐ x ∂μ, ∀ t ∈ S x, Tendsto (fun i ↦ Y i t x) l (𝓝 (Z t x)))
    (hZ' : ∀ᵐ x ∂μ, ∀ t ∈ S x, Tendsto (fun i ↦ Y' i t x) l (𝓝 (Z' t x))) :
    ∀ᵐ x ∂μ, ∀ t ∈ S x, Z t x = Z' t x := by
  -- along a sequence, the maximal functions tend to `0` almost everywhere
  obtain ⟨φ, hφ, hae⟩ := exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm hp h
  filter_upwards [hae, hZ, hZ'] with x hx hZx hZ'x t ht
  refine edist_le_zero.1 <| le_of_tendsto_of_tendsto'
    (((hZx t ht).edist (hZ'x t ht)).comp hφ) hx fun n ↦ ?_
  exact le_iSup₂ (f := fun t (_ : t ∈ S x) ↦ edist (Y (φ n) t x) (Y' (φ n) t x)) t ht

/-- **Fatou's lemma for maximal functions.** If for almost every `x` the functions `t ↦ Y n t x`
converge to `t ↦ Z t x` uniformly on `S x`, and the `Lᵖ` seminorms of the maximal functions of `Y n`
are at most `c n` with `c n → C`, then the `Lᵖ` seminorm of the maximal function of `Z` is at most
`C`. -/
theorem eLpNorm_iSup_le_of_ae_tendstoUniformlyOn [SeminormedAddCommGroup E] {c : ℕ → ℝ≥0∞}
    {C : ℝ≥0∞}
    (hYZ : ∀ᵐ x ∂μ, TendstoUniformlyOn (fun n t ↦ Y n t x) (fun t ↦ Z t x) atTop (S x))
    (hY : ∀ n, eLpNorm (fun x ↦ ⨆ t ∈ S x, ‖Y n t x‖ₑ) p μ ≤ c n) (hc : Tendsto c atTop (𝓝 C)) :
    eLpNorm (fun x ↦ ⨆ t ∈ S x, ‖Z t x‖ₑ) p μ ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  -- Past some index the bounds are finite, so the maximal functions are measurable.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually_lt_const hC.lt_top)
  have hc' : Tendsto (fun n ↦ c (n + N)) atTop (𝓝 C) := hc.comp (tendsto_add_atTop_nat N)
  rw [← hc'.liminf_eq]
  refine (eLpNorm_le_liminf_eLpNorm_of_ae_tendsto
    (h := fun n x ↦ ⨆ t ∈ S x, ‖Y (n + N) t x‖ₑ) (fun n ↦ ?_) ?_).trans
    (liminf_le_liminf (.of_forall fun n ↦ hY (n + N)))
  · exact (aestronglyMeasurable_of_eLpNorm_ne_top
      ((hY _).trans_lt (hN _ (Nat.le_add_left N n))).ne).aemeasurable
  · filter_upwards [hYZ] with x hx
    exact hx.tendsto_iSup_eNorm.comp (tendsto_add_atTop_nat N)

end TauCeti
