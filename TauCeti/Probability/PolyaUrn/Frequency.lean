/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.PolyaUrn.Basic
public import TauCeti.Probability.Process.Tail.ShiftInvariant
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Exchangeability.Contractability
import TauCeti.Probability.Exchangeability.Frequency
import TauCeti.Probability.Exchangeability.PathSpace.HewittSavage
import TauCeti.Probability.PolyaUrn.TwoColours

/-!
# Pólya urns: limiting frequencies and the failure of the zero-one law

Let `s` be a set of colours of a Pólya urn with initial weights `a`, such that `s` and its
complement are nonempty. The frequency `#{i < n | X i ∈ s} / n` of draws with colour in `s`
converges almost surely, and its limit has the law `Beta(∑ c ∈ s, a c, ∑ c ∈ sᶜ, a c)`.

The upper limit of these frequencies is a shift-invariant function of the sequence of draws, so it
does not change when finitely many draws are permuted. Since it has a continuous law, an urn with at
least two colours has shift-invariant, hence exchangeable, events of every probability in `[0, 1]`.
The Hewitt–Savage zero-one law, by which the exchangeable events of an i.i.d. sequence have
probability `0` or `1`, therefore fails for the draws of the urn, although these are exchangeable
and hence identically distributed. In particular the draws are not independent.

## Main results

* `TauCeti.Probability.IsPolyaUrn.ae_tendsto_card_filter_mem_div`: the frequency of the draws with
  colour in `s` converges almost surely to its upper limit.
* `TauCeti.Probability.IsPolyaUrn.hasLaw_limsup_card_filter_mem_div`: the limit has a Beta law.
* `TauCeti.Probability.IsPolyaUrn.measureReal_pathLaw_limsup_card_filter_mem_div_le`: the
  distribution function of the limit, as the probability of a shift-invariant set of paths.
* `TauCeti.Probability.IsPolyaUrn.exists_measurableSet_invariants_shift_measureReal_eq`: for an urn
  with at least two colours, every `p ∈ [0, 1]` is the probability of a shift-invariant event.
* `TauCeti.Probability.IsPolyaUrn.not_iIndepFun`: the draws of an urn with at least two colours are
  not independent.

## References

* R. Pemantle, *A survey of random processes with reinforcement*, Probability Surveys 4 (2007),
  §2.1, Theorem 2.1, and §2.2.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press,
  2019, §4.3.2.
* E. Hewitt and L. J. Savage, *Symmetric measures on Cartesian products*, Transactions of the
  American Mathematical Society 80 (1955), 470–501.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ι} {a : ι → ℝ}

/-! ### The limiting frequency of a set of colours -/

/-- **The frequency of a set of colours converges.** For a Pólya urn and a set `s` of colours, the
frequency `#{i < n | X i ∈ s} / n` of the draws with colour in `s` converges almost surely. The
limit is written as the upper limit of the frequencies, which is a function of the draws. -/
theorem IsPolyaUrn.ae_tendsto_card_filter_mem_div (h : IsPolyaUrn μ X a) (s : Finset ι) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (#{i ∈ range n | X i ω ∈ s} : ℝ) / n) atTop
      (𝓝 (limsup (fun n : ℕ => (#{i ∈ range n | X i ω ∈ s} : ℝ) / n) atTop)) := by
  have := h.isProbabilityMeasure
  exact h.exchangeable.ae_tendsto_card_filter_mem_div (fun i => (h.measurable i).aemeasurable)
    (s := (s : Set ι)) s.measurableSet

/-- **The Beta law of the limiting frequency of a set of colours.** For a Pólya urn with initial
weights `a` and a nonempty set `s` of colours with nonempty complement, the limit of the frequency
`#{i < n | X i ∈ s} / n` of the draws with colour in `s` has the law
`Beta(∑ c ∈ s, a c, ∑ c ∈ sᶜ, a c)`. Both conditions on `s` are needed: for `s = ∅` the limit is
`0`, while the Beta measure with a vanishing shape is the zero measure. -/
theorem IsPolyaUrn.hasLaw_limsup_card_filter_mem_div (h : IsPolyaUrn μ X a) {s : Finset ι}
    (hs : s.Nonempty) (hsc : sᶜ.Nonempty) :
    HasLaw (fun ω => limsup (fun n : ℕ => (#{i ∈ range n | X i ω ∈ s} : ℝ) / n) atTop)
      (betaMeasure (∑ c ∈ s, a c) (∑ c ∈ sᶜ, a c)) μ := by
  -- Group the colours into `s` and its complement.
  have hf : Function.Surjective fun c => decide (c ∈ s) := by
    rintro (_ | _)
    · exact hsc.imp fun c hc => by simpa using hc
    · exact hs.imp fun c hc => by simpa using hc
  obtain ⟨Θ, hΘ, -, hfreq, hlaw, -⟩ := (h.comp_surjective hf).exists_tendsto_betaMeasure
  have hθ : HasLaw (fun ω => (Θ ω : ℝ)) (betaMeasure (∑ c ∈ s, a c) (∑ c ∈ sᶜ, a c)) μ := by
    refine ⟨(measurable_subtypeVal.comp hΘ).aemeasurable, hlaw.trans ?_⟩
    congr 2 <;> ext c <;> simp
  simp only [decide_eq_true_eq] at hfreq
  exact hθ.congr (hfreq.mono fun ω hω => hω.limsup_eq)

/-- **The distribution function of the limiting frequency, on path space.** For a Pólya urn with
initial weights `a`, a set `s` of colours with nonempty complement, and a real number `t`, the path
of the draws has upper limiting frequency of `s` at most `t` with probability
`I_t(∑ c ∈ s, a c, ∑ c ∈ sᶜ, a c)`, the regularized incomplete beta function. This event is
shift-invariant, by `MeasurableSet.measurableSet_invariants_shift_setOf_limsup_card_filter_div_le`.
For `s = ∅` the limit is `0`, in accordance with the convention `I_t(0, b) = 1` for `t ≥ 0`. -/
theorem IsPolyaUrn.measureReal_pathLaw_limsup_card_filter_mem_div_le (h : IsPolyaUrn μ X a)
    {s : Finset ι} (hsc : sᶜ.Nonempty) (t : ℝ) :
    (pathLaw μ X).real
        {x | limsup (fun n : ℕ => (#{i ∈ range n | x i ∈ s} : ℝ) / n) atTop ≤ t} =
      regularizedIncompleteBeta (∑ c ∈ s, a c) (∑ c ∈ sᶜ, a c) t := by
  have hX := AEMeasurable.of_eval fun i => (h.measurable i).aemeasurable (μ := μ)
  have hβ := sum_pos (fun c _ => h.pos c) hsc
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have := h.isProbabilityMeasure
    have : IsProbabilityMeasure (pathLaw μ X) := by
      rw [pathLaw_def]
      infer_instance
    rcases lt_or_ge t 0 with ht | ht
    · simp [regularizedIncompleteBeta_eq_zero_of_neg _ _ ht, ht.not_ge]
    · rw [sum_empty, regularizedIncompleteBeta_zero_left hβ ht]
      simp [ht]
  have hE := MeasurableSpace.invariants_le _ _ <|
    s.measurableSet.measurableSet_invariants_shift_setOf_limsup_card_filter_div_le t
  simp only [mem_coe] at hE
  rw [pathLaw_def, map_measureReal_apply_of_aemeasurable hX hE]
  exact measureReal_le_of_hasLaw_betaMeasure (sum_pos (fun c _ => h.pos c) hs) hβ
    (h.hasLaw_limsup_card_filter_mem_div hs hsc) t

/-! ### The zero-one law fails -/

/-- **A Pólya urn has shift-invariant events of every probability.** For a Pólya urn with at least
two colours, every `p ∈ [0, 1]` is the probability that the sequence of draws lies in some
shift-invariant set of paths. Such a set is invariant under finite permutations of the draws
(`invariants_shift_le_exchangeableSigma`), so the conclusion of the Hewitt–Savage zero-one law
fails for the exchangeable sequence of draws. With a single colour the sequence of draws is
constant, and only the probabilities `0` and `1` occur. -/
theorem IsPolyaUrn.exists_measurableSet_invariants_shift_measureReal_eq [Nontrivial ι]
    (h : IsPolyaUrn μ X a) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∃ E : Set (ℕ → ι), MeasurableSet[MeasurableSpace.invariants (shift ι)] E ∧
      (pathLaw μ X).real E = p := by
  obtain ⟨c, d, hcd⟩ := exists_pair_ne ι
  have hs : ({c} : Finset ι).Nonempty := singleton_nonempty c
  have hsc : ({c} : Finset ι)ᶜ.Nonempty := ⟨d, by simpa using hcd.symm⟩
  have hα := sum_pos (fun j _ => h.pos j) hs
  have hβ := sum_pos (fun j _ => h.pos j) hsc
  -- The distribution function of the limiting frequency of the colour `c` takes the value `p`.
  obtain ⟨t, -, ht⟩ : p ∈ regularizedIncompleteBeta (∑ j ∈ {c}, a j) (∑ j ∈ {c}ᶜ, a j) ''
      Set.Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one
      (continuous_regularizedIncompleteBeta hα.ne' _).continuousOn ?_
    rwa [regularizedIncompleteBeta_eq_zero_of_nonpos hα.ne' _ le_rfl,
      regularizedIncompleteBeta_eq_one_of_one_le hα.le hβ le_rfl]
  refine ⟨_, ?_, (h.measureReal_pathLaw_limsup_card_filter_mem_div_le hsc t).trans ht⟩
  simpa only [mem_coe] using
    ({c} : Finset ι).measurableSet.measurableSet_invariants_shift_setOf_limsup_card_filter_div_le t

/-- **The draws of a Pólya urn with at least two colours are not independent**, although they are
identically distributed: by the Hewitt–Savage zero-one law, independence would force every
exchangeable event to have probability `0` or `1`. -/
theorem IsPolyaUrn.not_iIndepFun [Nontrivial ι] (h : IsPolyaUrn μ X a) : ¬ iIndepFun X μ := by
  intro hind
  have := h.isProbabilityMeasure
  have hX (i : ℕ) : AEMeasurable (X i) μ := (h.measurable i).aemeasurable
  obtain ⟨E, hE, hp⟩ := h.exists_measurableSet_invariants_shift_measureReal_eq
    (p := 1 / 2) (by norm_num)
  have hzeroOne := hewittSavage_trivial_of_iIndep hind
    (fun i => (h.exchangeable.contractable hX).identDistrib_coord (hX i) (hX 0))
    (invariants_shift_le_exchangeableSigma E hE)
  rw [measureReal_def] at hp
  rcases hzeroOne with h0 | h1
  · rw [h0] at hp
    norm_num at hp
  · rw [h1] at hp
    norm_num at hp

end TauCeti.Probability
