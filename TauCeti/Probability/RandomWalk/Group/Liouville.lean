/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
import TauCeti.InformationTheory.ConditionalLabelEntropy.Countable
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Comparable
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.InformationTheory.PartitionEntropy.RelativeEntropy
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.MarkovChain.Lazy
import TauCeti.Probability.MarkovChain.Liouville
import TauCeti.Probability.RandomWalk.Group.Irreducible
import TauCeti.Probability.RandomWalk.Group.Lazy

/-!
# The entropy criterion for the Liouville property of a random walk

Let `μ` be a probability measure on a countable group `G`. The random walk with step law `μ` moves
from `x` to `x * g` with `g ∼ μ`; it has the Liouville property when every bounded harmonic
function, `u x = ∫ u (x * g) dμ(g)`, is constant. Kaimanovich, Vershik and Derriennic proved that
for an irreducible walk with `H(μ) < ∞` this happens exactly when the Avez entropy
`h(μ) = lim H(μ^{*n}) / n` vanishes. This file proves the criterion directly on the laws `μ^{*n}`,
without the tail σ-algebra of the walk.

The link is the identity

`H(μ^{*(n+1)}) - H(μ^{*n}) = ∫ klDiv (g μ^{*n}) μ^{*(n+1)} dμ(g)`,

where `g μ^{*n}` is the left translate of `μ^{*n}` by `g`
(`MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_succ_eq_add_lintegral_klDiv`).
When `H(μ) < ∞` the left side tends to `h(μ)`.

* If `h(μ) = 0`, then for every `g` charged by `μ` the relative entropy of `g μ^{*n}` with respect
  to `μ^{*(n+1)}` tends to `0`. For a bounded harmonic `u`, the numbers `u (x * g)` and `u x` are
  the integrals of `y ↦ u (x * y)` against these two laws, so they agree by Pinsker's inequality.
  Hence `u` is invariant under right multiplication by the points charged by `μ`, and is constant
  if these generate `G` as a monoid.
* If the walk has the Liouville property, so does the lazy walk, with step law `ν = (δ₁ + μ) / 2`.
  Its laws from the starts `1` and `g`, and its laws at consecutive times, merge in total variation,
  so `g ν^{*n}` and `ν^{*(n+1)}` merge. As `g ν^{*n} ≤ ν{g}⁻¹ ν^{*(n+1)}`, the relative entropy of
  the first with respect to the second tends to `0` for each `g` and is at most `-log ν{g}`, whose
  mean is `H(ν) < ∞`. By dominated convergence `h(ν) = 0`, and `h(ν) = h(μ) / 2`.

The second implication does not use irreducibility and the first one does not use `H(μ) < ∞`,
which follows from `h(μ) = 0`. Irreducibility cannot be dropped from the first: the point mass
at `1` has Avez entropy `0`, and every function is harmonic for the walk that never moves.

## Main results

* `MeasureTheory.Measure.tendsto_lintegral_klDiv_mconvolutionPower_succ`: the mean relative entropy
  of `g μ^{*n}` with respect to `μ^{*(n+1)}` tends to the Avez entropy.
* `ProbabilityTheory.Kernel.IsHarmonic.apply_mul_eq_of_avezEntropy_eq_zero`: if the Avez entropy
  vanishes, bounded harmonic functions are invariant under the points charged by `μ`.
* `MeasureTheory.Measure.hasLiouvilleProperty_of_avezEntropy_eq_zero` and
  `MeasureTheory.Measure.avezEntropy_eq_zero_of_hasLiouvilleProperty`: the two implications.
* `MeasureTheory.Measure.hasLiouvilleProperty_iff_avezEntropy_eq_zero`: the entropy criterion, and
  `MeasureTheory.Measure.invariants_trivial_iff_avezEntropy_eq_zero`: its form for the
  shift-invariant σ-algebra of the path space.

## References

* V. A. Kaimanovich and A. M. Vershik, Random walks on discrete groups: boundary and entropy,
  *Ann. Probab.* 11 (1983), 457–490.
* Y. Derriennic, Quelques applications du théorème ergodique sous-additif, *Astérisque* 74
  (1980), 183–201.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 14.20, p. 481.
* I. Benjamini, H. Duminil-Copin, G. Kozma and A. Yadin, Disorder, entropy and harmonic functions,
  *Ann. Probab.* 43 (2015), 2332–2373: harmonic functions controlled by entropy increments through
  Pinsker-type inequalities.
-/

public section

open TauCeti TauCeti.Probability ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

section Monoid

variable {M : Type*} [Monoid M] [MeasurableSpace M] [Countable M] [MeasurableSingletonClass M]
  [IsLeftCancelMul M]

/-- **Entropy increments are mean relative entropies.** For a probability measure `μ` on a
countable discrete left-cancellative monoid,
`H(μ^{*(n+1)}) = H(μ^{*n}) + ∫ klDiv (g μ^{*n}) μ^{*(n+1)} dμ(g)`, where `g μ^{*n}` is the left
translate of `μ^{*n}` by `g`. -/
theorem countablePartitionEntropy_mconvolutionPower_succ_eq_add_lintegral_klDiv (μ : Measure M)
    [IsProbabilityMeasure μ] (n : ℕ) :
    countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id =
      countablePartitionEntropy (μ.mconvolutionPower n) id +
        ∫⁻ g, klDiv ((μ.mconvolutionPower n).map (g * ·)) (μ.mconvolutionPower (n + 1)) ∂μ := by
  rw [mconvolutionPower_succ']
  exact countablePartitionEntropy_mconv_eq_add_lintegral_klDiv μ _

/-- For a probability measure `μ` of finite entropy on a countable discrete left-cancellative
monoid, the mean over `g ∼ μ` of the relative entropy of the left translate `g μ^{*n}` with respect
to `μ^{*(n+1)}` tends to the Avez entropy `h(μ)`. -/
theorem tendsto_lintegral_klDiv_mconvolutionPower_succ (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : countablePartitionEntropy μ id ≠ ∞) :
    Tendsto (fun n : ℕ ↦ ∫⁻ g, klDiv ((μ.mconvolutionPower n).map (g * ·))
      (μ.mconvolutionPower (n + 1)) ∂μ) atTop (𝓝 μ.avezEntropy) := by
  refine (tendsto_countablePartitionEntropy_mconvolutionPower_succ_sub μ hμ).congr fun n ↦ ?_
  rw [countablePartitionEntropy_mconvolutionPower_succ_eq_add_lintegral_klDiv,
    ENNReal.add_sub_cancel_left (countablePartitionEntropy_mconvolutionPower_ne_top μ hμ n)]

/-- If the Avez entropy of `μ` vanishes, then for every `g` charged by `μ` the relative entropy of
the left translate `g μ^{*n}` with respect to `μ^{*(n+1)}` tends to `0`. -/
theorem tendsto_klDiv_mconvolutionPower_succ_of_avezEntropy_eq_zero {μ : Measure M}
    [IsProbabilityMeasure μ] (hh : μ.avezEntropy = 0) {g : M} (hg : μ {g} ≠ 0) :
    Tendsto (fun n : ℕ ↦ klDiv ((μ.mconvolutionPower n).map (g * ·)) (μ.mconvolutionPower (n + 1)))
      atTop (𝓝 0) := by
  have hμ : countablePartitionEntropy μ id ≠ ∞ := fun h ↦ by
    simp [avezEntropy_eq_top_iff.2 h] at hh
  -- The point `g` contributes `μ{g}` times its relative entropy to the mean.
  have h := ENNReal.Tendsto.div_const (tendsto_lintegral_klDiv_mconvolutionPower_succ μ hμ)
    (Or.inr hg)
  rw [hh, ENNReal.zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun n ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (.inl hg) (.inl (measure_ne_top _ _)), lintegral_countable']
  exact le_tsum (fun a ↦ klDiv ((μ.mconvolutionPower n).map (a * ·))
    (μ.mconvolutionPower (n + 1)) * μ {a}) g

omit [IsLeftCancelMul M] in
/-- The left translate of `μ^{*n}` by a point `g` charged by `μ` is at most
`(μ {g})⁻¹ • μ^{*(n+1)}`, since the first of `n + 1` steps is `g` with probability `μ {g}`. -/
private theorem map_mul_left_mconvolutionPower_le (μ : Measure M) [IsProbabilityMeasure μ]
    {g : M} (hg : μ {g} ≠ 0) (n : ℕ) :
    (μ.mconvolutionPower n).map (g * ·) ≤
      (μ {g}).toNNReal⁻¹ • μ.mconvolutionPower (n + 1) := by
  refine Measure.le_iff.2 fun s _ ↦ ?_
  have hle : μ {g} * (μ.mconvolutionPower n).map (g * ·) s ≤ μ.mconvolutionPower (n + 1) s := by
    rw [mconvolutionPower_succ', ← bind_multiplicativeWalk, ← multiplicativeWalk_apply]
    exact singleton_mul_apply_le_bind_apply μ (Kernel.aemeasurable _) g
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.2 ⟨hg, measure_ne_top _ _⟩),
    ENNReal.coe_toNNReal (measure_ne_top _ _), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl hg) (.inl (measure_ne_top _ _)), mul_comm]
  exact hle

/-- If, for every `g` charged by `μ`, the left translate `g μ^{*n}` and `μ^{*(n+1)}` merge in total
variation, and `μ` has finite entropy, then the Avez entropy of `μ` vanishes. -/
theorem avezEntropy_eq_zero_of_tendsto_tvDist {μ : Measure M} [IsProbabilityMeasure μ]
    (hμ : countablePartitionEntropy μ id ≠ ∞)
    (h : ∀ g, μ {g} ≠ 0 → Tendsto (fun n : ℕ ↦ tvDist ((μ.mconvolutionPower n).map (g * ·))
      (μ.mconvolutionPower (n + 1))) atTop (𝓝 0)) :
    μ.avezEntropy = 0 := by
  refine tendsto_nhds_unique (tendsto_lintegral_klDiv_mconvolutionPower_succ μ hμ) ?_
  have hae : ∀ᵐ g ∂μ, μ {g} ≠ 0 := by
    rw [ae_iff_of_countable]
    exact fun g hg ↦ hg
  -- The information `-log μ{g}` dominates the relative entropies, and its mean is `H(μ)`.
  rw [← lintegral_zero (μ := μ)]
  refine tendsto_lintegral_of_dominated_convergence (fun g ↦ atomInformation (μ {g}))
    (fun n ↦ measurable_of_countable _) (fun n ↦ ?_) ?_ ?_
  · filter_upwards [hae] with g hg
    refine (klDiv_le_ofReal_log_of_le_smul (map_mul_left_mconvolutionPower_le μ hg n)).trans_eq ?_
    rw [atomInformation_of_ne_zero hg, NNReal.coe_inv, Real.log_inv, ENNReal.coe_toNNReal_eq_toReal]
  · have := lintegral_atomInformation_eq_countablePartitionEntropy (μ := μ) measurable_id
    simp only [Set.preimage_id, id_eq] at this
    rwa [this]
  · filter_upwards [hae] with g hg
    have hlim := ENNReal.tendsto_ofReal ((h g hg).const_mul
      (max 1 (((μ {g}).toNNReal⁻¹ : ℝ≥0) : ℝ)))
    rw [mul_zero, ENNReal.ofReal_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ klDiv_le_ofReal_max_mul_tvDist_of_le_smul (map_mul_left_mconvolutionPower_le μ hg n)

/-- **The Liouville property forces zero entropy.** If `μ` is a probability measure of finite
entropy on a countable discrete left-cancellative monoid and the random walk with step law `μ` has
the Liouville property, then the Avez entropy of `μ` is `0`. -/
theorem avezEntropy_eq_zero_of_hasLiouvilleProperty {μ : Measure M} [IsProbabilityMeasure μ]
    (hμ : countablePartitionEntropy μ id ≠ ∞)
    (hL : (multiplicativeWalk μ).HasLiouvilleProperty) : μ.avezEntropy = 0 := by
  -- It is enough to treat the lazy step law `ν`, as `h(ν) = h(μ) / 2`.
  suffices h : μ.lazyStep.avezEntropy = 0 by simpa using h
  have hν : countablePartitionEntropy μ.lazyStep id ≠ ∞ := by
    rw [Ne, ← avezEntropy_eq_top_iff, avezEntropy_lazyStep]
    exact (ENNReal.div_lt_top (mt avezEntropy_eq_top_iff.1 hμ) two_ne_zero).ne
  have hlazy (x : M) : 2⁻¹ ≤ multiplicativeWalk μ.lazyStep x {x} := by
    rw [multiplicativeWalk_lazyStep]
    exact Kernel.inv_two_le_lazyKernel_apply_of_mem _ rfl
  -- A bounded function harmonic for the lazy walk is harmonic for the walk, hence constant.
  have hLν : (multiplicativeWalk μ.lazyStep).HasLiouvilleProperty := by
    refine Kernel.hasLiouvilleProperty_iff.2 fun u hum ⟨C, hC⟩ hu ↦
      Kernel.hasLiouvilleProperty_iff.1 hL u hum ⟨C, hC⟩ (Kernel.isHarmonic_iff.2 fun x ↦ ?_)
    have hint (ρ : Measure M) [IsFiniteMeasure ρ] : Integrable u ρ :=
      .of_bound hum.aestronglyMeasurable C (.of_forall hC)
    have hx := Kernel.isHarmonic_iff.1 hu x
    rw [multiplicativeWalk_lazyStep, Kernel.lazyKernel_apply, integral_smul_measure,
      integral_add_measure (hint _) (hint _), integral_dirac] at hx
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul] at hx
    linarith
  refine avezEntropy_eq_zero_of_tendsto_tvDist hν fun g _ ↦ ?_
  -- Compare `g ν^{*n}` with `ν^{*n}` (another start) and `ν^{*n}` with `ν^{*(n+1)}` (another time).
  have hlaw (n : ℕ) : (multiplicativeWalk μ.lazyStep ^ n) 1 = μ.lazyStep.mconvolutionPower n := by
    simp [multiplicativeWalk_pow_apply]
  have hstart := (Kernel.hasLiouvilleProperty_iff_tendsto_tvDist_of_lazy hlazy).1 hLν g 1
  have htime := Kernel.tendsto_tvDist_pow_apply_pow_succ_apply_of_lazy hlazy 1
  simp only [hlaw, multiplicativeWalk_pow_apply _ _ g] at hstart htime
  exact squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ tvDist_triangle _ _ _)
    (by simpa using hstart.add htime)

end Monoid

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

open MeasureTheory MeasureTheory.Measure

/-- **Zero entropy makes bounded harmonic functions invariant under the steps.** Let `μ` be a
probability measure with Avez entropy `0` on a countable discrete left-cancellative monoid. A
bounded function `u` harmonic for the random walk with step law `μ` satisfies `u (x * g) = u x` for
every `x` and every `g` charged by `μ`. -/
theorem IsHarmonic.apply_mul_eq_of_avezEntropy_eq_zero {M : Type*} [Monoid M] [MeasurableSpace M]
    [Countable M] [MeasurableSingletonClass M] [IsLeftCancelMul M] {μ : Measure M}
    [IsProbabilityMeasure μ] {u : M → ℝ} (hu : (multiplicativeWalk μ).IsHarmonic u)
    (hub : ∃ C, ∀ x, |u x| ≤ C) (hh : μ.avezEntropy = 0) {g : M} (hg : μ {g} ≠ 0) (x : M) :
    u (x * g) = u x := by
  obtain ⟨C, hC⟩ := hub
  have hum : Measurable u := measurable_of_countable u
  have hval (n : ℕ) (z : M) : u z = ∫ y, u (z * y) ∂μ.mconvolutionPower n := by
    rw [← hu.integral_pow_apply hum
      (fun n ↦ .of_bound hum.aestronglyMeasurable C (.of_forall hC)) n,
      multiplicativeWalk_pow_apply, integral_map (by fun_prop) hum.aestronglyMeasurable]
  -- `u (x * g)` and `u x` integrate `y ↦ u (x * y)` against `g μ^{*n}` and `μ^{*(n+1)}`.
  have hkl := tendsto_klDiv_mconvolutionPower_succ_of_avezEntropy_eq_zero hh hg
  have hlim : Tendsto (fun n : ℕ ↦ C * √(2 * (klDiv ((μ.mconvolutionPower n).map (g * ·))
      (μ.mconvolutionPower (n + 1))).toReal)) atTop (𝓝 0) := by
    simpa using
      (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hkl).const_mul 2).sqrt.const_mul C
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto hlim ?_))
  filter_upwards [hkl.eventually_lt_const ENNReal.zero_lt_top] with n hn
  have hleft : u (x * g) = ∫ y, u (x * y) ∂(μ.mconvolutionPower n).map (g * ·) := by
    rw [hval n, integral_map (by fun_prop) (measurable_of_countable _).aestronglyMeasurable]
    simp only [mul_assoc]
  rw [hleft, hval (n + 1) x, ← Real.norm_eq_abs]
  exact norm_integral_sub_integral_le_mul_sqrt_of_klDiv_le
    (measurable_of_countable _).aestronglyMeasurable (.of_forall fun y ↦ hC _)
    (ENNReal.ofReal_toReal hn.ne).ge

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

section Group

variable {G : Type*} [Group G] [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G]
  {μ : Measure G} [IsProbabilityMeasure μ] [(multiplicativeWalk μ).IsIrreducible count]

/-- **Zero entropy gives the Liouville property.** If the random walk with step law `μ` on a
countable group is irreducible and the Avez entropy of `μ` is `0`, then every bounded harmonic
function of the walk is constant. -/
theorem hasLiouvilleProperty_of_avezEntropy_eq_zero (hh : μ.avezEntropy = 0) :
    (multiplicativeWalk μ).HasLiouvilleProperty := by
  refine Kernel.hasLiouvilleProperty_iff.2 fun u _ hub hu x y ↦ ?_
  -- The elements that leave `u` invariant form a submonoid containing the points charged by `μ`.
  have hinv (s : G) : ∀ z, u (z * s) = u z := by
    have hs : s ∈ Submonoid.closure {g | μ {g} ≠ 0} := by
      rw [(isIrreducible_count_multiplicativeWalk_iff μ).1 ‹_›]
      exact Submonoid.mem_top s
    induction hs using Submonoid.closure_induction with
    | mem g hg => exact hu.apply_mul_eq_of_avezEntropy_eq_zero hub hh hg
    | one => simp
    | mul a b _ _ ha hb => exact fun z ↦ by rw [← mul_assoc, hb, ha]
  simpa using hinv (y⁻¹ * x) y

/-- **The entropy criterion of Kaimanovich, Vershik and Derriennic.** An irreducible random walk on
a countable group whose step law `μ` has finite entropy has the Liouville property exactly when the
Avez entropy of `μ` is `0`. -/
theorem hasLiouvilleProperty_iff_avezEntropy_eq_zero (hμ : countablePartitionEntropy μ id ≠ ∞) :
    (multiplicativeWalk μ).HasLiouvilleProperty ↔ μ.avezEntropy = 0 :=
  ⟨avezEntropy_eq_zero_of_hasLiouvilleProperty hμ, hasLiouvilleProperty_of_avezEntropy_eq_zero⟩

/-- **The entropy criterion for the invariant σ-algebra.** For an irreducible random walk on a
countable group whose step law `μ` has finite entropy, and any start `x`, every shift-invariant
event has probability `0` or `1` exactly when the Avez entropy of `μ` is `0`. -/
theorem invariants_trivial_iff_avezEntropy_eq_zero (hμ : countablePartitionEntropy μ id ≠ ∞)
    (x : G) :
    (∀ A : Set (ℕ → G), MeasurableSet[MeasurableSpace.invariants (shift G)] A →
      markovChainLaw (dirac x) (multiplicativeWalk μ) A = 0 ∨
        markovChainLaw (dirac x) (multiplicativeWalk μ) A = 1) ↔ μ.avezEntropy = 0 :=
  (Kernel.hasLiouvilleProperty_iff_invariants_trivial x).symm.trans
    (hasLiouvilleProperty_iff_avezEntropy_eq_zero hμ)

end Group

end MeasureTheory.Measure
