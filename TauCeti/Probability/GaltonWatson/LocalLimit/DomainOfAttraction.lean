/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
public import TauCeti.Probability.GaltonWatson.Forest
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.Asymptotics.RegularVariation.Series
import TauCeti.Analysis.Bochner.CharFun.Support
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.Support
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.SeveralAncestors
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Moments
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Uncentered
import TauCeti.Probability.LocalLimit.FirstHit
import TauCeti.Probability.LocalLimit.Stable.Lattice
import TauCeti.Probability.Moments.Tail.Basic

/-!
# The size of Bienaymé–Galton–Watson trees and forests in a stable domain of attraction

Let `ν` be an offspring law on `ℕ` of span `d`, let `ξ 0, ξ 1, …` be independent of law `ν`, and let
`Sₙ = ξ 0 + ⋯ + ξ (n - 1)`. Suppose that `(Sₙ - n) / a n` converges in distribution to a law `μ`
that is not a point mass, where `a n > 0` for large `n`, and let `g = Measure.charFunDensity μ` be
the continuous density of `μ`. Then the number of vertices `|T|` of the Bienaymé–Galton–Watson (BGW)
tree with offspring law `ν` satisfies

`n · a n · P(|T| = n) → d g(0)` as `n → ∞` along `n ≡ 1 (mod d)`.

The centering `n` is that of a critical law, but criticality is not assumed. The law `μ` is stable
of some index `0 < α ≤ 2`, as a consequence of the convergence. If `α ≥ 1` then `g(0) > 0`, and
with `a n = n ^ (1 / α) L(n)`, where `L` is slowly varying,

`P(|T| = n) ∼ d g(0) / (n ^ (1 + 1 / α) L(n))` along `n ≡ 1 (mod d)`.

If moreover `ν` has a finite mean, then `ν` is critical, the tree is finite almost surely, and
summing these point probabilities gives the tail `a n · P(|T| ≥ n) → α g(0)` along all `n`. The
factor `d` disappears, since only one size in `d` has positive probability. For `r` trees the limit
is `r α g(0)`. For the spectrally positive stable law with Laplace exponent `l ^ α`,
`α g(0) = 1 / Γ(1 - 1/α)`, and the mean of `ν` is then automatically finite.

The constant depends on the norming through `μ`. If `ν` has a finite mean, the hypotheses imply that
`ν` is critical, that `1 < α ≤ 2`, and that `∫ e^{-l x} dμ(x) = e^{t l ^ α}` for some `t > 0` and
all `l ≥ 0`, and then `g(0) = t ^ (-1/α) / (α Γ(1 - 1/α))`. For a critical law in the domain of
attraction of a stable law of index `α > 1`, the norming can be chosen with `t = 1`. For critical
offspring laws of finite variance, and for those whose generating function has the expansion
`w + c (1 - w) ^ α + o(|1 - w| ^ α)`, the norming is a power of `n` and the constants are explicit:
see `MeasureTheory.Measure.tendsto_bgwLaw_vertexCount` and
`MeasureTheory.Measure.tendsto_bgwLaw_vertexCount_of_isLittleO`.

For the total number of vertices `|F_r|` of `r` independent BGW trees, the estimate is uniform in
`r`, and allows an arbitrary centering `b n` of `Sₙ`: for every `ε > 0`,
`|(a n / d) · n · P(|F_r| = n) - r g((n - r - b n) / a n)| ≤ ε r` for large `n` and all
`r ≡ n (mod d)`. For the centering `b n = n`,
`TauCeti.Probability.GaltonWatson.LocalLimit.ManyAncestors` has the complementary estimate with
error `ε a n` in place of `ε r`, which is sharper when `r` is large compared with `a n` and weaker
when `r` is small compared with `a n`, for instance for fixed `r`. It also treats the case `r → ∞`,
uniformly in `n`.

## Proof

`|F_r|` has the law of the first time at which the walk with steps `ξ i - 1` started at `r` is at
`0`, and the steps have maximal span `d` on `-1 + dℤ` if `ν` charges `0` and some `k ≠ 0`. So the
uniform estimate follows from Gnedenko's local limit theorem for the walk. If `ν` does not charge
`0`, the trees are infinite, and `Sₙ ≥ n`, so for large `n` the density `g` is small to the left of
`(n - b n) / a n`. The statements for a fixed number of trees are deduced from the uniform one.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_bgwForestLaw_sum_vertexCount_of_tendstoInDistribution`:
  the estimate for `|F_r|`, uniform in the number `r` of trees.
* `ProbabilityTheory.iIndepFun.tendsto_mul_bgwForestLaw_sum_vertexCount_of_tendstoInDistribution`:
  the limit of `n · a n · P(|F_r| = n)` for fixed `r`, when `(b n - n) / a n` converges.
* `ProbabilityTheory.iIndepFun.tendsto_mul_bgwLaw_vertexCount_of_tendstoInDistribution`: the limit
  of `n · a n · P(|T| = n)`.
* `ProbabilityTheory.iIndepFun.isEquivalent_bgwLaw_vertexCount_of_tendstoInDistribution`: the same
  limit as an asymptotic equivalence, for the centering `n` and a limit law of index at least one.
* `ProbabilityTheory.iIndepFun.exists_isRegularlyVarying_zero_isEquivalent_bgwLaw_vertexCount`: the
  equivalence written with the slowly varying factor of the norming constants.
* `ProbabilityTheory.iIndepFun.exists_isEquivalent_bgwLaw_vertexCount_of_offspringMean_lt_top`: the
  equivalence with an explicit constant, for offspring laws of finite mean and any norming.
* `ProbabilityTheory.iIndepFun.exists_isEquivalent_bgwLaw_vertexCount_of_isInDomainOfAttraction`:
  for a critical offspring law in the domain of attraction of a stable law of index `α > 1`, a
  norming exists for which the constant is `d / (α Γ(1 - 1/α))`.
* `ProbabilityTheory.iIndepFun.offspringMean_eq_one_of_tendstoInDistribution`: an offspring law of
  finite mean whose normalized sums converge to a law that is not a point mass, with `a n > 0`
  eventually, is critical when `(b n - n) / a n` converges.
* `iIndepFun.tendsto_mul_bgwForestLaw_real_setOf_le_sum_vertexCount_of_tendstoInDistribution` and
  `iIndepFun.tendsto_mul_bgwLaw_real_setOf_le_vertexCount_of_tendstoInDistribution` (in the
  namespace `ProbabilityTheory`): the tails `a n · P(|F_r| ≥ n) → r α g(0)` and
  `a n · P(|T| ≥ n) → α g(0)`, for offspring laws of finite mean.
* `ProbabilityTheory.iIndepFun.tendsto_mul_bgwLaw_real_setOf_le_vertexCount_of_eq_stableMeasure`:
  the limit `1 / Γ(1 - 1/α)` of the tail for the spectrally positive stable law.

## References

* I. Kortchemski, *Invariance principles for Galton–Watson trees conditioned on the number of
  leaves*, Stochastic Process. Appl. 122 (2012), 3126–3172, Lemma 1.11, p. 3135.
* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), Lemma 1 (i), p. 544, for one tree,
  and Lemma 3 (i), p. 550, for forests; both for critical offspring laws of span one in the domain
  of attraction of a stable law of index in `(1, 2]`. Lemma 1, p. 544, also gives the tail
  `a n · P(|T| ≥ n) → α g(0)` in this setting.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean, module
  `BGW.StableTrees.Attraction.SizeProbability`: an earlier Lean formalization of the asymptotics of
  `P(|T| = n)` for offspring laws in a stable domain
  (`BGW.StableTrees.Attraction.sizeProb_lattice_asymp`); and module
  `BGW.StableTrees.ForestLocalLimitLocal`, theorem `BGW.StableTrees.forestLocalLimit_uniform`: a
  local limit theorem for forests, for critical offspring laws in a stable domain of attraction,
  uniform over `n` of the order of `N` and `r` at most of the order of the norming constant at `N`,
  as `N → ∞`. The statements and proofs here are not adapted from it.
-/

public section

open MeasureTheory Measure ProbabilityTheory Filter Asymptotics TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure ℕ} {ξ : ℕ → Ω → ℕ} {a b : ℕ → ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-! ### The steps of the walk -/

/-- If the normalized sums of offspring numbers of law `ν` have a limit law which is not a point
mass, then `ν` is not a point mass either. -/
private theorem not_isDegenerate_of_tendstoInDistribution (hlaw : ∀ i, HasLaw (ξ i) ν P)
    (hμ : ¬ IsDegenerate μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) μ) : ¬ IsDegenerate ν := fun hν ↦ by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  have hmap : P.map (fun ω ↦ (ξ 0 ω : ℝ)) = ν.map (Nat.cast : ℕ → ℝ) :=
    ((HasLaw.mk hcast.aemeasurable rfl).comp (hlaw 0)).map_eq
  exact hconv.not_isDegenerate_map (X := fun i ω ↦ (ξ i ω : ℝ))
    (fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hcast) hμ (hmap ▸ hν.map _)

/-- If the normalized sums of offspring numbers of law `ν` have a limit law which is not a point
mass, then `ν` is not `δ₀`, so its span is not `0`. -/
theorem _root_.ProbabilityTheory.offspringSpan_ne_zero_of_tendstoInDistribution
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (hμ : ¬ IsDegenerate μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) μ) : ν.offspringSpan ≠ 0 := fun hd ↦ by
  have : IsProbabilityMeasure ν := (hlaw 0).isProbabilityMeasure_iff.1 inferInstance
  refine not_isDegenerate_of_tendstoInDistribution hlaw hμ hconv
    (isDegenerate_iff.2 ⟨0, eq_dirac_of_measure_singleton_eq_one ?_⟩)
  exact (prob_compl_eq_zero_iff (measurableSet_singleton 0)).1
    (ae_iff.1 (ae_iff_of_countable.2 (offspringSpan_eq_zero_iff.1 hd)))

/-- **Criticality in a stable domain of attraction.** Let `ν` be an offspring law of finite mean,
let `ξ 0, ξ 1, …` be independent of law `ν`, and let `a n > 0` for large `n`. If
`(ξ 0 + ⋯ + ξ (n - 1) - b n) / a n` converges in distribution to a law that is not a point mass,
and `(b n - n) / a n` converges, then `ν` is critical. Indeed `b n / n` tends to the mean of `ν`,
while `a n / n → 0`, so `(b n - n) / n → 0`. -/
theorem offspringMean_eq_one_of_tendstoInDistribution (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (hmean : ν.offspringMean < ∞) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hμ : ¬ IsDegenerate μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) μ) {y : ℝ} (hb : Tendsto (fun n ↦ (b n - n) / a n) atTop (𝓝 y)) :
    ν.offspringMean = 1 := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  have hident (i : ℕ) : IdentDistrib (fun ω ↦ (ξ i ω : ℝ)) (fun ω ↦ (ξ 0 ω : ℝ)) P P :=
    ((hlaw i).identDistrib (hlaw 0)).comp hcast
  have hνint := offspringMean_lt_top_iff.1 hmean
  have hint : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P := (hlaw 0).integrable_comp hνint
  have hpair : Pairwise fun i j ↦ IndepFun (fun ω ↦ (ξ i ω : ℝ)) (fun ω ↦ (ξ j ω : ℝ)) P :=
    fun i j hij ↦ (hindep.comp _ fun _ ↦ hcast).indepFun hij
  have h0 := (hb.mul (Pairwise.tendsto_norming_div_natCast_of_integrable hpair hident hint hμ
    hconv)).add_const (1 : ℝ)
  rw [mul_zero, zero_add] at h0
  have h1 : Tendsto (fun n ↦ b n / n) atTop (𝓝 1) := by
    refine h0.congr' ?_
    filter_upwards [ha, eventually_ne_atTop 0] with n han hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    field_simp
    ring
  have hE : ∫ k, (k : ℝ) ∂ν = 1 := by
    rw [← (hlaw 0).integral_comp hcast.aestronglyMeasurable]
    exact tendsto_nhds_unique
      (Pairwise.tendsto_centering_div_natCast_of_integrable hpair hident hint hμ hconv) h1
  rw [offspringMean_eq_ofReal_integral hνint, hE, ENNReal.ofReal_one]

/-- Convergence in distribution of the normalized sums of independent offspring numbers `ξ i` of law
`ν`, for the coordinates `x i` of `ν^ℕ` and in terms of the steps `x i - 1`. -/
private theorem tendstoInDistribution_sum_sub_one_infinitePi [IsProbabilityMeasure ν]
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) μ) :
    TendstoInDistribution
      (fun n (x : ℕ → ℕ) ↦ (∑ i ∈ Finset.range n, (((x i : ℤ) - 1 : ℤ) : ℝ) - (b n - n)) / a n)
      atTop id (fun _ ↦ infinitePi fun _ ↦ ν) μ := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  have hiid := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp hcast
  have h := ((hindep.comp _ fun _ ↦ hcast).tendstoInDistribution_sum_range_sub_div_iff
    fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hcast).1 hconv
  -- The convergence depends only on the common law of the summands.
  have hmap : P.map (Nat.cast ∘ ξ 0 : Ω → ℝ) = ν.map Nat.cast := by
    rw [← AEMeasurable.map_map_of_aemeasurable hcast.aemeasurable (hlaw 0).aemeasurable,
      (hlaw 0).map_eq]
  rw [hmap, ← hiid.map_eq 0] at h
  simpa using (hiid.iIndepFun.tendstoInDistribution_sum_range_sub_div_iff
    (hiid.identDistrib · 0)).2 h

/-! ### Forests -/

/-- **The local limit theorem for the size of a forest in a stable domain of attraction.** Let `ν`
be an offspring law of span `d`, let `ξ 0, ξ 1, …` be independent of law `ν`, and let `a n > 0` for
large `n`. Suppose that `(ξ 0 + ⋯ + ξ (n - 1) - b n) / a n` converges in distribution to a law `μ`
that is not a point mass, and let `g` be the continuous density `Measure.charFunDensity μ` of the
stable law `μ`. Let `F_r` be a forest of `r` independent BGW trees. Then for every `ε > 0`, for all
large `n` and all `r ≡ n (mod d)`,
`|(a n / d) · n · P(|F_r| = n) - r g((n - r - b n) / a n)| ≤ ε r`. The error is proportional to `r`,
so the estimate is informative both for fixed `r` and for `r` of the order of `a n`. -/
theorem localLimit_bgwForestLaw_sum_vertexCount_of_tendstoInDistribution (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n) (hμ : ¬ IsDegenerate μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) μ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≡ r [MOD ν.offspringSpan] →
      |a n / ν.offspringSpan * n *
          (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} -
        r * μ.charFunDensity ((n - r - b n) / a n)| ≤ ε * r := by
  have : IsProbabilityMeasure ν := (hlaw 0).isProbabilityMeasure_iff.1 inferInstance
  intro ε hε
  by_cases h0 : ν {0} = 0
  · -- The trees are infinite, and the limit term is small.
    filter_upwards [hconv.eventually_forall_le_sub_div_charFunDensity_le
      (fun i ↦ ((hlaw i).ae_one_le_of_apply_zero h0).mono fun _ ↦ Nat.one_le_cast.2) ha hε,
      ha, eventually_ne_atTop 0] with n hn han hn0 r _
    exact abs_mul_bgwForestLaw_real_sum_vertexCount_sub_le_of_apply_zero h0 hn0 r _
      ((abs_of_nonneg (charFunDensity_nonneg _)).trans_le (hn _ (by gcongr; simp)))
  have hiid := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := fun k : ℕ ↦ (k : ℤ) - 1) .of_discrete
  have hloc := hiid.iIndepFun.localLimit_stable_lattice (fun i ↦ hiid.identDistrib i 0)
    (hasMaximalSpan_map_sub_one_eval_infinitePi h0
      (offspringSpan_ne_zero_of_tendstoInDistribution hlaw hμ hconv) 0)
    ha hμ (hindep.tendstoInDistribution_sum_sub_one_infinitePi hlaw hconv)
  filter_upwards [localLimit_bgwForestLaw_sum_vertexCount_of_localLimit (ν := ν)
    (by simpa using hloc) ε hε] with n hn r hr
  convert hn r hr using 5
  ring

/-- **The size of a forest in a stable domain of attraction.** Let `ν` be an offspring law of span
`d`, let `ξ 0, ξ 1, …` be independent of law `ν`, and let `a n > 0` for large `n`. Suppose that
`(ξ 0 + ⋯ + ξ (n - 1) - b n) / a n` converges in distribution to a law `μ` that is not a point mass,
with continuous density `g`, and that `(b n - n) / a n → y`. Then the total number of vertices of
`r` independent BGW trees satisfies `n · a n · P(|F_r| = n) → d r g(-y)` as `n → ∞` along
`n ≡ r (mod d)`. For the centering `b n = n`, `y = 0`. -/
theorem tendsto_mul_bgwForestLaw_sum_vertexCount_of_tendstoInDistribution (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n) (hμ : ¬ IsDegenerate μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) μ) {y : ℝ} (hb : Tendsto (fun n ↦ (b n - n) / a n) atTop (𝓝 y))
    (r : ℕ) :
    Tendsto (fun n : ℕ ↦ n * a n * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n})
      (atTop ⊓ 𝓟 {n | n ≡ r [MOD ν.offspringSpan]})
      (𝓝 (ν.offspringSpan * r * μ.charFunDensity (-y))) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  have hd := offspringSpan_ne_zero_of_tendstoInDistribution hlaw hμ hconv
  have haTop : Tendsto a atTop atTop := (hindep.comp _ fun _ ↦ hcast).tendsto_norming_atTop
    (fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hcast) ha hμ hconv
  have hx : Tendsto (fun n : ℕ ↦ (n - r - b n) / a n) atTop (𝓝 (-y)) := by
    have := (hb.add (haTop.const_div_atTop (r : ℝ))).neg
    rw [add_zero] at this
    exact this.congr fun n ↦ by ring
  exact (((continuous_charFunDensity.tendsto _).comp hx).mono_left inf_le_left)
    |>.natCast_mul_mul_of_abs_sub_le (Nat.cast_ne_zero.2 hd) fun ε hε ↦
      eventually_inf_principal.2 <|
        (hindep.localLimit_bgwForestLaw_sum_vertexCount_of_tendstoInDistribution hlaw ha hμ hconv
          ε hε).mono fun _ hn ↦ hn r

/-- **The tail of the size of a forest in a stable domain of attraction.** Let `ν` be an offspring
law of finite mean, let `ξ 0, ξ 1, …` be independent of law `ν`, and let `a n > 0` for large `n`.
Suppose that `(ξ 0 + ⋯ + ξ (n - 1) - b n) / a n` converges in distribution to a stable law `μ` of
index `α`, with continuous density `g`, and that `(b n - n) / a n → y`. Then the total number of
vertices of `r` independent BGW trees satisfies `a n · P(|F_r| ≥ n) → r α g(-y)` as `n → ∞`, along
all `n`: the factor `d` of the point probabilities `n · a n · P(|F_r| = n) → d r g(-y)`, along
`n ≡ r (mod d)`, is compensated by the density `1 / d` of this residue class. For the centering
`b n = n`, `y = 0`. (The law `ν` is then critical by
`offspringMean_eq_one_of_tendstoInDistribution`, so the trees are finite almost surely.) -/
theorem tendsto_mul_bgwForestLaw_real_setOf_le_sum_vertexCount_of_tendstoInDistribution
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P) (hmean : ν.offspringMean < ∞)
    (ha : ∀ᶠ n in atTop, 0 < a n) {α : ℝ} (hμ : IsStableLawWithIndex α μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) μ) {y : ℝ} (hb : Tendsto (fun n ↦ (b n - n) / a n) atTop (𝓝 y))
    (r : ℕ) :
    Tendsto (fun n : ℕ ↦ a n * (bgwForestLaw ν r).real {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount})
      atTop (𝓝 (r * (α * μ.charFunDensity (-y)))) := by
  have : IsProbabilityMeasure ν := (hlaw 0).isProbabilityMeasure_iff.1 inferInstance
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  have hα : 0 < α := hμ.index_pos
  have hd := offspringSpan_ne_zero_of_tendstoInDistribution hlaw hμ.not_isDegenerate hconv
  -- The law `ν` is critical and not `δ₁`, so the trees are finite almost surely.
  have hcrit := hindep.offspringMean_eq_one_of_tendstoInDistribution hlaw hmean ha
    hμ.not_isDegenerate hconv hb
  have h1 : ν {1} ≠ 1 := fun h1 ↦ not_isDegenerate_of_tendstoInDistribution hlaw
    hμ.not_isDegenerate hconv (isDegenerate_iff.2 ⟨1, eq_dirac_of_measure_singleton_eq_one h1⟩)
  have hfin : ∀ᵐ T ∂bgwLaw ν, T.vertexCount ≠ ⊤ :=
    ((ae_isFinite_bgwLaw_iff ν).2 ⟨hcrit.le, h1⟩).mono fun _ hT ↦
      LocallyFiniteTree.vertexCount_ne_top_iff.2 hT
  -- The point probabilities are regularly varying along the residue class of `r` modulo `d`.
  set e : ℕ → ℝ := fun k ↦ (k * a k)⁻¹
  have he : IsRegularlyVarying (-(1 + α⁻¹)) fun x ↦ e ⌈x⌉₊ := by
    simpa only [Real.rpow_one] using ((isRegularlyVarying_natCeil_rpow 1).mul
      ((hindep.comp _ fun _ ↦ hcast).isRegularlyVarying_norming
        (fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hcast) ha hμ hconv)).inv
  set p : ℕ → ℝ := fun k ↦ (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = k}
  have hp0 (k : ℕ) (hk : ¬k ≡ r [MOD ν.offspringSpan]) : p k = 0 := by
    simp only [p, measureReal_def]
    rw [not_not.1 (mt modEq_offspringSpan_of_bgwForestLaw_sum_vertexCount_ne_zero hk),
      ENNReal.toReal_zero]
  have hpe : Tendsto (fun k ↦ p k / e k) (atTop ⊓ 𝓟 {k | k ≡ r [MOD ν.offspringSpan]})
      (𝓝 (ν.offspringSpan * r * μ.charFunDensity (-y))) :=
    (hindep.tendsto_mul_bgwForestLaw_sum_vertexCount_of_tendstoInDistribution hlaw ha
      hμ.not_isDegenerate hconv hb r).congr fun k ↦ by simp only [p, e, div_inv_eq_mul, mul_comm]
  -- Karamata's theorem along the residue class gives the tail.
  have hlim := he.tendsto_tsum_nat_add_div_of_modEq_of_natCeil
    (by linarith [inv_pos.2 hα]) hp0 hpe
  rw [show (ν.offspringSpan * r * μ.charFunDensity (-y)) / ν.offspringSpan *
      (-(-(1 + α⁻¹) + 1))⁻¹ = r * (α * μ.charFunDensity (-y)) by
    field_simp [Nat.cast_ne_zero.2 hd]
    ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [ha, eventually_ge_atTop 1] with n han hn
  rw [bgwForestLaw_real_setOf_le_sum_vertexCount_eq_tsum ν hfin r n]
  simp only [p, e]
  field_simp

/-! ### One tree -/

/-- **The size of a BGW tree in a stable domain of attraction.** Let `ν` be an offspring law of span
`d`, let `ξ 0, ξ 1, …` be independent of law `ν`, and let `a n > 0` for large `n`. Suppose that
`(ξ 0 + ⋯ + ξ (n - 1) - b n) / a n` converges in distribution to a law `μ` that is not a point mass,
with continuous density `g`, and that `(b n - n) / a n → y`. Then the number of vertices of the BGW
tree satisfies `n · a n · P(|T| = n) → d g(-y)` as `n → ∞` along `n ≡ 1 (mod d)`. For the centering
`b n = n`, `y = 0`. The variance of `ν` may be infinite, and criticality need not be assumed. -/
theorem tendsto_mul_bgwLaw_vertexCount_of_tendstoInDistribution (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n) (hμ : ¬ IsDegenerate μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) μ) {y : ℝ} (hb : Tendsto (fun n ↦ (b n - n) / a n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ ↦ n * a n * (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = n})
      (atTop ⊓ 𝓟 {n | n ≡ 1 [MOD ν.offspringSpan]})
      (𝓝 (ν.offspringSpan * μ.charFunDensity (-y))) := by
  have h := hindep.tendsto_mul_bgwForestLaw_sum_vertexCount_of_tendstoInDistribution hlaw ha hμ
    hconv hb 1
  rw [Nat.cast_one, mul_one] at h
  refine h.congr fun n ↦ ?_
  rw [measureReal_def, measureReal_def, ← bgwForestLaw_one_preimage]
  simp

/-- **The size of a BGW tree in a stable domain of attraction**, as an asymptotic equivalence. Let
`ν` be an offspring law of span `d`, let `ξ 0, ξ 1, …` be independent of law `ν`, and let `a n > 0`
for large `n`. If `(ξ 0 + ⋯ + ξ (n - 1) - n) / a n` converges in distribution to a stable law `μ` of
index `α ≥ 1`, with continuous density `g`, then `P(|T| = n) ∼ d g(0) / (n · a n)` as `n → ∞` along
`n ≡ 1 (mod d)`. Here `g(0) > 0`, by `TauCeti.IsStableLawWithIndex.charFunDensity_pos`. For `α < 1`
the limit law is carried by `[0, ∞)`, so `g(0) = 0`, and the equivalence can fail. -/
theorem isEquivalent_bgwLaw_vertexCount_of_tendstoInDistribution (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n) {α : ℝ}
    (hμ : IsStableLawWithIndex α μ) (hα : 1 ≤ α)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n)
      atTop id (fun _ ↦ P) μ) :
    (fun n : ℕ ↦ (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = n})
      ~[atTop ⊓ 𝓟 {n | n ≡ 1 [MOD ν.offspringSpan]}]
      fun n ↦ ν.offspringSpan * μ.charFunDensity 0 / (n * a n) := by
  have hd := offspringSpan_ne_zero_of_tendstoInDistribution hlaw hμ.not_isDegenerate hconv
  have hc : ν.offspringSpan * μ.charFunDensity 0 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hd) (hμ.charFunDensity_pos hα 0).ne'
  have hlim := hindep.tendsto_mul_bgwLaw_vertexCount_of_tendstoInDistribution hlaw ha
    hμ.not_isDegenerate hconv (y := 0) (by simp)
  rw [neg_zero] at hlim
  refine (((isEquivalent_const_iff_tendsto hc).2 hlim).div
    (.refl (u := fun n : ℕ ↦ n * a n))).congr_left (mem_inf_of_left ?_)
  filter_upwards [ha, eventually_gt_atTop 0] with n hn hn0
  exact mul_div_cancel_left₀ _ (by positivity)

/-- **The size of a BGW tree in a stable domain of attraction**, with the order of the norming
constants. Let `ξ 0, ξ 1, …` be independent of law `ν`, an offspring law of span `d`, and suppose
that `(ξ 0 + ⋯ + ξ (n - 1) - n) / a n` converges in distribution to a stable law `μ` of index
`α ≥ 1`, with continuous density `g`, where `a n > 0` for large `n`. Then `a n = n ^ (1 / α) L(n)`
for `n ≥ 1`, with `L` measurable and slowly varying, and
`P(|T| = n) ∼ d g(0) / (n ^ (1 + 1 / α) L(n))` as `n → ∞` along `n ≡ 1 (mod d)`. -/
theorem exists_isRegularlyVarying_zero_isEquivalent_bgwLaw_vertexCount (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n) {α : ℝ}
    (hμ : IsStableLawWithIndex α μ) (hα : 1 ≤ α)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n)
      atTop id (fun _ ↦ P) μ) :
    ∃ L : ℝ → ℝ, Measurable L ∧ IsRegularlyVarying 0 L ∧
      (∀ n : ℕ, 1 ≤ n → a n = (n : ℝ) ^ α⁻¹ * L n) ∧
      (fun n : ℕ ↦ (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = n})
        ~[atTop ⊓ 𝓟 {n | n ≡ 1 [MOD ν.offspringSpan]}]
        fun n ↦ ν.offspringSpan * μ.charFunDensity 0 / ((n : ℝ) ^ (1 + α⁻¹) * L n) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  obtain ⟨L, hL, hL0, haL⟩ := (hindep.comp _ fun _ ↦ hcast).exists_isRegularlyVarying_zero_norming
    (fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hcast) ha hμ hconv
  refine ⟨L, hL, hL0, haL, (hindep.isEquivalent_bgwLaw_vertexCount_of_tendstoInDistribution hlaw ha
    hμ hα hconv).congr_right (mem_inf_of_left ?_)⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [haL n hn, add_comm 1, Real.rpow_add_one (by positivity)]
  ring

/-- **The tail of the size of a BGW tree in a stable domain of attraction.** Let `ν` be an
offspring law of finite mean, let `ξ 0, ξ 1, …` be independent of law `ν`, and let `a n > 0` for
large `n`. Suppose that `(ξ 0 + ⋯ + ξ (n - 1) - b n) / a n` converges in distribution to a stable
law `μ` of index `α`, with continuous density `g`, and that `(b n - n) / a n → y`. Then the
number of vertices of the BGW tree satisfies `a n · P(|T| ≥ n) → α g(-y)` as `n → ∞`, along all
`n`: the factor `d` of the point probabilities `n · a n · P(|T| = n) → d g(-y)`, along
`n ≡ 1 (mod d)`, is compensated by the density `1 / d` of this residue class. For the centering
`b n = n`, `y = 0`. (The law `ν` is then critical by
`offspringMean_eq_one_of_tendstoInDistribution`, so the tree is finite almost surely.) -/
theorem tendsto_mul_bgwLaw_real_setOf_le_vertexCount_of_tendstoInDistribution
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P) (hmean : ν.offspringMean < ∞)
    (ha : ∀ᶠ n in atTop, 0 < a n) {α : ℝ} (hμ : IsStableLawWithIndex α μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) μ) {y : ℝ} (hb : Tendsto (fun n ↦ (b n - n) / a n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ ↦ a n * (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}) atTop
      (𝓝 (α * μ.charFunDensity (-y))) := by
  have h := hindep.tendsto_mul_bgwForestLaw_real_setOf_le_sum_vertexCount_of_tendstoInDistribution
    hlaw hmean ha hμ hconv hb 1
  rw [Nat.cast_one, one_mul] at h
  refine h.congr fun n ↦ ?_
  rw [measureReal_def, measureReal_def, ← bgwForestLaw_one_preimage]
  simp

/-- **The tail of the size of a BGW tree in the domain of the spectrally positive stable law.** Let
`ξ 0, ξ 1, …` be independent of law `ν`, and let `a n > 0` for large `n`. Suppose that
`(ξ 0 + ⋯ + ξ (n - 1) - n) / a n` converges in distribution to the spectrally positive stable law
`μ = stableMeasure α 1 (stableScale α) (stableLocation α)`, `1 < α ≤ 2`, with Laplace exponent
`l ^ α`. Then `a n · P(|T| ≥ n) → 1 / Γ(1 - 1/α)`, which is `α p₁(0)` for the density `p₁` of `μ`.
No assumption on the mean of `ν` is needed: as `α > 1`, the convergence makes it finite, and then
equal to `1`. -/
theorem tendsto_mul_bgwLaw_real_setOf_le_vertexCount_of_eq_stableMeasure (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n)
    {α : ℝ} (hα : α ∈ Set.Ioc 1 2) (hμ : μ = stableMeasure α 1 (stableScale α) (stableLocation α))
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n)
      atTop id (fun _ ↦ P) μ) :
    Tendsto (fun n : ℕ ↦ a n * (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}) atTop
      (𝓝 (Real.Gamma (1 - 1 / α))⁻¹) := by
  subst hμ
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  have hstable : IsStableLawWithIndex α (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    isStableLawWithIndex_stableMeasure ⟨by linarith [hα.1], hα.2⟩ (by simp) (stableScale_pos hα) _
  -- The offspring numbers have moments of every order below `α`, so a finite mean.
  have hmean : ν.offspringMean < ∞ := by
    have h := (hindep.comp _ fun _ ↦ hcast).memLp_of_tendstoInDistribution
      (fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hcast) hstable hconv hα.1 0
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable] at h
    exact offspringMean_lt_top_iff.2 (((hlaw 0).integrable_comp_iff hcast.aestronglyMeasurable).1 h)
  have h := tendsto_mul_bgwLaw_real_setOf_le_vertexCount_of_tendstoInDistribution hindep hlaw
    hmean ha hstable hconv (y := 0) (by simp)
  have hα0 : α ≠ 0 := by linarith [hα.1]
  rwa [neg_zero, ← stablePDFReal_def, ← stableDensity_one, stableDensity_one_zero hα,
    mul_one_div, div_mul_cancel_left₀ hα0] at h

/-! ### Critical laws -/

/-- **The size of a BGW tree with offspring numbers of finite mean.** Let `ν` be an offspring law of
finite mean and of span `d`, let `ξ 0, ξ 1, …` be independent of law `ν`, and let `a n > 0` for
large `n`. Suppose that `(ξ 0 + ⋯ + ξ (n - 1) - n) / a n` converges in distribution to a law `μ`
that is not a point mass. Then `μ` is stable with an index `1 < α ≤ 2`, there is `t > 0` with
`log ∫ e^{-l x} dμ(x) = t l ^ α` for `l ≥ 0`, and as `n → ∞` along `n ≡ 1 (mod d)`
`P(|T| = n) ∼ d t ^ (-1/α) / (α Γ(1 - 1/α)) / (n · a n)`. The hypotheses imply that `ν` is critical.
If `ν` has infinite mean, the index can be less than `1`. -/
theorem exists_isEquivalent_bgwLaw_vertexCount_of_offspringMean_lt_top (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (hmean : ν.offspringMean < ∞) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hμ : ¬ IsDegenerate μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n)
      atTop id (fun _ ↦ P) μ) :
    ∃ α ∈ Set.Ioc (1 : ℝ) 2, IsStableLawWithIndex α μ ∧ ∃ t : ℝ, 0 < t ∧
      (∀ l, 0 ≤ l → cgf id μ (-l) = t * l ^ α) ∧
      (fun n : ℕ ↦ (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = n})
        ~[atTop ⊓ 𝓟 {n | n ≡ 1 [MOD ν.offspringSpan]}]
        fun n ↦ ν.offspringSpan * (t ^ (-1 / α) / (α * Real.Gamma (1 - 1 / α))) / (n * a n) := by
  have hstep : Measurable fun k : ℕ ↦ (k : ℝ) - 1 := .of_discrete
  have hint : Integrable (fun ω ↦ (ξ 0 ω : ℝ) - 1) P :=
    ((hlaw 0).integrable_comp (offspringMean_lt_top_iff.1 hmean)).sub (integrable_const 1)
  have hleft := measureReal_lt_neg_eventuallyEq_zero (μ := P) (Y := fun ω ↦ (ξ 0 ω : ℝ) - 1)
    (c := -1) (.of_forall fun ω ↦ by simp)
  obtain ⟨α, hα, hstable, t, ht, hcgf, hdens⟩ := (hindep.comp _ fun _ ↦
    hstep).exists_cgf_eq_and_charFunDensity_eq_stableDensity_of_integrable
      (fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hstep) hint ha hμ
      (by simpa [Finset.sum_sub_distrib] using hconv) (hleft.trans_isLittleO (isLittleO_zero _ _))
  refine ⟨α, hα, hstable, t, ht, hcgf, ?_⟩
  have h := hindep.isEquivalent_bgwLaw_vertexCount_of_tendstoInDistribution hlaw ha hstable hα.1.le
    hconv
  rwa [hdens, stableDensity_zero_right hα] at h

/-- **The size of a critical BGW tree in a stable domain of attraction.** Let `ν` be a critical
offspring law of span `d` in the domain of attraction of a stable law with index `α > 1`, and let
`ξ 0, ξ 1, …` be independent of law `ν`. Then there are norming constants `a n > 0` such that
`(ξ 0 + ⋯ + ξ (n - 1) - n) / a n` converges in distribution to the spectrally positive stable law
`stableMeasure α 1 (stableScale α) (stableLocation α)`, with Laplace exponent `l ^ α`. They are of
the form `a n = n ^ (1 / α) L(n)` for `n ≥ 1`, with `L` measurable and slowly varying, and
`P(|T| = n) ∼ d / (α Γ(1 - 1/α)) / (n ^ (1 + 1 / α) L(n))` as `n → ∞` along `n ≡ 1 (mod d)`. For
`α = 2` the constant is `d / (2 √π)`. The variance of `ν` may be infinite also when `α = 2`. -/
theorem exists_isEquivalent_bgwLaw_vertexCount_of_isInDomainOfAttraction [IsProbabilityMeasure ν]
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P) (hcrit : ν.offspringMean = 1) {α : ℝ}
    (hμ : IsStableLawWithIndex α μ) (hα : 1 < α)
    (hattr : IsInDomainOfAttraction (ν.map fun k : ℕ ↦ (k : ℝ)) μ) :
    ∃ (_ : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)))
      (a : ℕ → ℝ), (∀ n, 0 < a n) ∧
      TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n) atTop id
        (fun _ ↦ P) (stableMeasure α 1 (stableScale α) (stableLocation α)) ∧
      ∃ L : ℝ → ℝ, Measurable L ∧ IsRegularlyVarying 0 L ∧
        (∀ n : ℕ, 1 ≤ n → a n = (n : ℝ) ^ α⁻¹ * L n) ∧
        (fun n : ℕ ↦ (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = n})
          ~[atTop ⊓ 𝓟 {n | n ≡ 1 [MOD ν.offspringSpan]}]
          fun n ↦ ν.offspringSpan * (1 / (α * Real.Gamma (1 - 1 / α))) /
            ((n : ℝ) ^ (1 + α⁻¹) * L n) := by
  have hα' : α ∈ Set.Ioc 1 2 := ⟨hα, hμ.index_le_two⟩
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  have hleft := measureReal_lt_neg_eventuallyEq_zero (μ := ν) (Y := fun k ↦ (k : ℝ)) (c := 0)
    (.of_forall fun k ↦ k.cast_nonneg)
  obtain ⟨hprob, hstable, a, ha, hconv⟩ :=
    hattr.exists_tendstoInDistribution_stableScale hμ hα fun _ ↦
      (hleft.trans_isLittleO (isLittleO_zero _ _)).congr
        (fun x ↦ (map_measureReal_apply hcast measurableSet_Iio).symm)
        fun x ↦ (map_measureReal_apply hcast measurableSet_Ioi).symm
  have hmean : ∫ y, y ∂ν.map (fun k : ℕ ↦ (k : ℝ)) = 1 :=
    (integral_map .of_discrete (by fun_prop)).trans
      (integral_natCast_eq_one_of_offspringMean_eq_one hcrit)
  have hconv' : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n)
      atTop id (fun _ ↦ P) (stableMeasure α 1 (stableScale α) (stableLocation α)) := by
    refine ((hindep.comp _ fun _ ↦ hcast).tendstoInDistribution_pi_sum_sub_div_iff fun i ↦
      (HasLaw.mk hcast.aemeasurable rfl).comp (hlaw i)).1 ?_
    simpa [hmean] using hconv
  obtain ⟨L, hL, hL0, haL, hequiv⟩ :=
    hindep.exists_isRegularlyVarying_zero_isEquivalent_bgwLaw_vertexCount hlaw (.of_forall ha)
      hstable hα.le hconv'
  refine ⟨hprob, a, ha, hconv', L, hL, hL0, haL, ?_⟩
  rwa [← stablePDFReal_def, ← stableDensity_one, stableDensity_one_zero hα'] at hequiv

end ProbabilityTheory.iIndepFun
