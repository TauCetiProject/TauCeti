/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.MeasureTheory.Group.Convolution.Power
import Mathlib.Probability.IdentDistribIndep
import TauCeti.Combinatorics.Enumerative.FirstHit
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# First hitting times of skip-free walks are sums of independent copies

Let `Y 0, Y 1, …` be independent identically distributed integer random variables with `Y 0 ≥ -1`
almost surely. The walk `k + Y 0 + ⋯ + Y (s - 1)` started at `k ∈ ℕ` goes down one unit at a time,
so on its way to `0` it visits `k - 1, k - 2, …`. By independence, the first hitting time of `0`
from `j + k` has the law of the sum of two independent hitting times, from `j` and from `k`:

`P(τ_{j+k} = t) = ∑_{l + r = t} P(τ_j = l) P(τ_k = r)`.

Hence `τ_k` has the law of a sum of `k` independent copies of `τ₁`. The walk need not reach `0`
almost surely: the statements are about the masses at finite times.

The event `{τ_k = t}` is written out as `k + Y 0 + ⋯ + Y (s - 1) > 0` for all `s < t`, with equality
to `0` at `s = t`, as in `TauCeti.Probability.natCast_mul_measure_firstHit_eq`.

## Main results

* `ProbabilityTheory.iIndepFun.measure_firstHit_add`: the convolution identity above.
* `ProbabilityTheory.iIndepFun.convolutionPower_singleton_eq_measure_firstHit`: the masses of `τ_k`
  are those of the `k`-fold convolution power of the law of `τ₁`.

## Implementation notes

The path is cut at its first visit to `k` by the deterministic `TauCeti.firstHit_add_iff`. No
stopping time is needed: for each value `l` of the cutting time the two events depend on disjoint
blocks of steps.

## References

* J. H. B. Kemperman, *The Passage Problem for a Stationary Markov Chain*, 1961.
-/

public section

open Finset MeasureTheory TauCeti
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {Y : ℕ → Ω → ℤ}

/-- **Convolution identity for first hitting times.** Let the integer steps `Y i` be independent and
identically distributed with `Y 0 ≥ -1` almost surely. The probability that the walk started at
`j + k` first hits `0` at time `t` is the sum over `l + r = t` of the probability that the walk
started at `j` first hits `0` at time `l` times the probability that the walk started at `k` first
hits `0` at time `r`. -/
theorem measure_firstHit_add (hindep : iIndepFun Y μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hstep : ∀ᵐ ω ∂μ, -1 ≤ Y 0 ω) (j k t : ℕ) :
    μ {ω | (∀ s < t, 0 < ((j + k : ℕ) : ℤ) + ∑ i ∈ range s, Y i ω) ∧
        ((j + k : ℕ) : ℤ) + ∑ i ∈ range t, Y i ω = 0} =
      ∑ p ∈ antidiagonal t,
        μ {ω | (∀ s < p.1, 0 < (j : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (j : ℤ) + ∑ i ∈ range p.1, Y i ω = 0} *
        μ {ω | (∀ s < p.2, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range p.2, Y i ω = 0} := by
  have hY (i : ℕ) : AEMeasurable (Y i) μ := (hident i).aemeasurable_fst
  -- `H k t x` says that the walk from `k` with steps `x` first hits `0` at time `t`.
  let H (k t : ℕ) (x : ℕ → ℤ) : Prop :=
    (∀ s < t, 0 < (k : ℤ) + ∑ i ∈ range s, x i) ∧ (k : ℤ) + ∑ i ∈ range t, x i = 0
  have hH (k t : ℕ) (x y : ℕ → ℤ) (hxy : ∀ i < t, x i = y i) : H k t x → H k t y := by
    have hsum (s : ℕ) (hs : s ≤ t) : ∑ i ∈ range s, x i = ∑ i ∈ range s, y i :=
      sum_congr rfl fun i hi ↦ hxy i ((mem_range.1 hi).trans_le hs)
    exact fun h ↦ ⟨fun s hs ↦ hsum s hs.le ▸ h.1 s hs, hsum t le_rfl ▸ h.2⟩
  have hHm (k t : ℕ) : MeasurableSet {x | H k t x} := by
    have hsum (s : ℕ) : Measurable fun x : ℕ → ℤ ↦ (k : ℤ) + ∑ i ∈ range s, x i := by fun_prop
    simp only [H, measurableSet_setOfPred]
    exact (Measurable.forall fun s ↦ measurable_const.imp
      (measurableSet_lt measurable_const (hsum s)).mem).and
        (measurableSet_eq_fun (hsum t) measurable_const).mem
  have hshift (k t l : ℕ) : μ {ω | H k t fun i ↦ Y (l + i) ω} = μ {ω | H k t (Y · ω)} :=
    (IdentDistrib.pi (fun i ↦ (hident (l + i)).trans (hident i).symm)
      (hindep.precomp (add_right_injective l)) hindep).measure_mem_eq (hHm k t)
  let A (p : ℕ × ℕ) : Set Ω := {ω | H j p.1 (Y · ω) ∧ H k p.2 fun i ↦ Y (p.1 + i) ω}
  have hA (p : ℕ × ℕ) : μ (A p) = μ {ω | H j p.1 (Y · ω)} * μ {ω | H k p.2 (Y · ω)} := by
    rw [hindep.measure_setOf_and_shift_eq_mul hY (hH j p.1) (hH k p.2),
      hshift]
  have hunion : {ω | H (j + k) t (Y · ω)} =ᵐ[μ] ⋃ p ∈ antidiagonal t, A p := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_all_iff.2 fun i ↦
      (hident i).symm.ae_snd (p := fun y ↦ -1 ≤ y) .of_discrete hstep] with ω hω
    simpa only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, A, H] using
      firstHit_add_iff (fun i _ ↦ hω i) j k
  have hdisj : Set.PairwiseDisjoint (antidiagonal t : Set (ℕ × ℕ)) A := by
    intro p hp q hq hpq
    refine Set.disjoint_left.2 fun ω ⟨⟨hlt, heq⟩, _⟩ ⟨⟨hlt', heq'⟩, _⟩ ↦ hpq ?_
    refine (HasAntidiagonal.antidiagonal_congr hp hq).2 ?_
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact absurd heq (hlt' p.1 h).ne'
    · exact h
    · exact absurd heq' (hlt q.1 h).ne'
  have hmeas (p : ℕ × ℕ) : NullMeasurableSet (A p) μ := by
    have hpre (l : ℕ) : AEMeasurable (fun ω i ↦ Y (l + i) ω) μ := .of_eval fun i ↦ hY (l + i)
    exact ((AEMeasurable.of_eval hY).nullMeasurableSet_preimage (hHm j p.1)).inter
      ((hpre p.1).nullMeasurableSet_preimage (hHm k p.2))
  calc μ {ω | H (j + k) t (Y · ω)} = μ (⋃ p ∈ antidiagonal t, A p) := measure_congr hunion
    _ = ∑ p ∈ antidiagonal t, μ (A p) :=
      measure_biUnion_finset₀ (fun p hp q hq hpq ↦ (hdisj hp hq hpq).aedisjoint) fun p _ ↦ hmeas p
    _ = _ := sum_congr rfl fun p _ ↦ hA p

/-- **First hitting times are sums of independent copies.** Let the integer steps `Y i` be
independent and identically distributed with `Y 0 ≥ -1` almost surely, and let `ν {t}` be the
probability that the walk started at `1` first hits `0` at time `t`. Then the probability that the
walk started at `k` first hits `0` at time `t` is the mass at `t` of the `k`-fold convolution power
of `ν`. The total mass of `ν` is less than `1` if the walk may never reach `0`. -/
theorem convolutionPower_singleton_eq_measure_firstHit (hindep : iIndepFun Y μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hstep : ∀ᵐ ω ∂μ, -1 ≤ Y 0 ω)
    {ν : Measure ℕ} (hν : ∀ t : ℕ, ν {t} = μ {ω |
      (∀ s < t, 0 < (1 : ℤ) + ∑ i ∈ range s, Y i ω) ∧ (1 : ℤ) + ∑ i ∈ range t, Y i ω = 0})
    (k t : ℕ) :
    ν.convolutionPower k {t} = μ {ω | (∀ s < t, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
      (k : ℤ) + ∑ i ∈ range t, Y i ω = 0} := by
  induction k generalizing t with
  | zero =>
    have := hindep.isProbabilityMeasure
    rw [Measure.convolutionPower_zero]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · refine (by simp [ht.symm] : _ = (0 : ℝ≥0∞)).trans
        (measure_mono_null (fun ω hω ↦ ?_) measure_empty).symm
      simpa using hω.1 0 (Nat.pos_of_ne_zero ht)
  | succ k ih =>
    rw [Measure.convolutionPower_succ, Measure.conv_apply_singleton_nat,
      hindep.measure_firstHit_add hident hstep,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_congr rfl fun l _ ↦ by rw [ih, hν, Nat.cast_one]

end ProbabilityTheory.iIndepFun
