/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Martingale.Product.Basic

/-!
# The exponential martingale of a random walk

Let `Y i` be real increments with partial sums `Sₙ = ∑ i ∈ Finset.range n, Y i`, and let `ℱ` be a
filtration such that each `Y i` is `ℱ (i + 1)`-measurable and independent of `ℱ i`. If every
`exp (r Y i)` is integrable, then

  `exp (r Sₙ) / ∏ i ∈ Finset.range n, mgf (Y i) P r`

is a martingale for `ℱ`. The normalisation by the moment-generating functions is needed: without it
`exp (r Sₙ)` is a martingale only when every `mgf (Y i) P r` equals one.

For an independent family, the natural filtration of the walk, `σ(S₀, …, Sₙ) = σ(Y 0, …, Y (n - 1))`
at time `n`, satisfies these hypotheses. The natural filtration of the increments themselves,
`σ(Y 0, …, Y n)` at time `n`, does not, since it already contains `Y n`. For independent,
identically distributed increments the martingale is `exp (r Sₙ) / mgf (Y 0) P r ^ n`, and for an
adjustment coefficient `r`, with `mgf (Y 0) P r = 1`, it is `exp (r Sₙ)` itself. These are the
martingales used with the time of ruin, which is a stopping time for the same filtration, for
maximal inequalities and optional stopping in ruin theory.

## Main results

* `TauCeti.Probability.martingale_exp_mul_sum_div_prod_mgf`: the exponential martingale for a
  filtration making each increment measurable one step later and independent of the present.
* `TauCeti.Probability.indep_comap_natural_sum`: an increment of an independent family is
  independent of the natural filtration of the walk at its own index.
* `TauCeti.Probability.martingale_exp_mul_sum_div_pow_mgf`: the exponential martingale of a walk
  with independent, identically distributed increments, for the natural filtration of the walk.
* `TauCeti.Probability.martingale_exp_mul_sum`: `exp (r Sₙ)` is a martingale when
  `mgf (Y 0) P r = 1`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercise 4.8.8, p. 262: the martingale `exp (θ Sₙ)` of a random walk with `E[exp (θ Y 0)] = 1`.
* P. Kevei, *Financial mathematics and risk theory*, lecture notes, University of Szeged,
  version of 19 November 2026, Corollary 1, p. 79: the continuous-time analogue for the claim
  surplus of the Cramér–Lundberg model.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℕ → Ω → ℝ} {r : ℝ}

/-- **The exponential martingale.** If each increment `Y i` is `ℱ (i + 1)`-measurable and
independent of `ℱ i`, and every `exp (r Y i)` is integrable, then
`exp (r Sₙ) / ∏ i ∈ Finset.range n, mgf (Y i) P r` is a martingale for `ℱ`. -/
theorem martingale_exp_mul_sum_div_prod_mgf {ℱ : Filtration ℕ mΩ}
    (hY : ∀ i, StronglyMeasurable[ℱ (i + 1)] (Y i))
    (hind : ∀ i, Indep (.comap (Y i) inferInstance) (ℱ i) P)
    (hint : ∀ i, Integrable (fun ω ↦ exp (r * Y i ω)) P) :
    Martingale (fun n ω ↦ exp (r * ∑ i ∈ Finset.range n, Y i ω) /
      ∏ i ∈ Finset.range n, mgf (Y i) P r) ℱ P := by
  -- The martingale is the product of the normalised factors `exp (r Y i) / mgf (Y i) P r`.
  have hg : Measurable fun y : ℝ ↦ exp (r * y) := by fun_prop
  have hX : ∀ i, StronglyMeasurable[ℱ (i + 1)] fun ω ↦ exp (r * Y i ω) / mgf (Y i) P r :=
    fun i ↦ ((hg.comp (hY i).measurable).div_const _).stronglyMeasurable
  have hXind : ∀ i, Indep (.comap (fun ω ↦ exp (r * Y i ω) / mgf (Y i) P r) inferInstance)
      (ℱ i) P := fun i ↦ indep_of_indep_of_le_left (hind i)
    ((hg.comp (comap_measurable (Y i))).div_const _).comap_le
  have heq : (fun n ω ↦ exp (r * ∑ i ∈ Finset.range n, Y i ω) /
      ∏ i ∈ Finset.range n, mgf (Y i) P r) =
      fun n ω ↦ ∏ i ∈ Finset.range n, exp (r * Y i ω) / mgf (Y i) P r := by
    ext n ω
    rw [Finset.mul_sum, exp_sum, Finset.prod_div_distrib]
  rw [heq]
  -- For the zero measure only adaptedness has content.
  rcases eq_or_ne P 0 with rfl | hP
  · exact ⟨TauCeti.MeasureTheory.stronglyAdapted_prod_range hX,
      fun _ ↦ by rw [ae_zero]; exact Filter.eventually_bot⟩
  have hmean (i : ℕ) : P[fun ω ↦ exp (r * Y i ω) / mgf (Y i) P r] = 1 := by
    rw [integral_div, ← mgf, div_self (mgf_pos' hP (hint i)).ne']
  exact TauCeti.MeasureTheory.martingale_prod_range hX hXind hmean

/-- For an independent family of measurable increments, the increment `Y n` is independent of
the natural filtration of the walk at time `n`, which observes only `Y 0, …, Y (n - 1)`. -/
theorem indep_comap_natural_sum (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P) (n : ℕ) :
    Indep (.comap (Y n) inferInstance)
      (Filtration.natural (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω)
        (fun _ ↦ (Finset.measurable_sum _ fun i _ ↦ hY i).stronglyMeasurable) n) P := by
  have h := indep_iSup_of_disjoint (fun i ↦ (hY i).comap_le) hind.iIndep
    (S := {n}) (T := Set.Iio n) (by simp)
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h (le_iSup₂ (f := fun i
    (_ : i ∈ ({n} : Set ℕ)) ↦ MeasurableSpace.comap (Y i) inferInstance) n rfl)) ?_
  -- Every partial sum up to time `n` is measurable for the increments with index below `n`.
  refine iSup₂_le fun j hj ↦ Measurable.comap_le <| Finset.measurable_sum _ fun i hi ↦ ?_
  exact Measurable.of_comap_le (le_iSup₂ (f := fun k (_ : k ∈ Set.Iio n) ↦
    MeasurableSpace.comap (Y k) inferInstance) i
      (lt_of_lt_of_le (Finset.mem_range.1 hi) hj))

/-- For measurable increments, the increment `Y n` is measurable for the natural filtration of
the walk at time `n + 1`. -/
theorem stronglyMeasurable_natural_sum (hY : ∀ i, Measurable (Y i)) (n : ℕ) :
    StronglyMeasurable[Filtration.natural (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (fun _ ↦ (Finset.measurable_sum _ fun i _ ↦ hY i).stronglyMeasurable) (n + 1)] (Y n) := by
  have hadp := Filtration.stronglyAdapted_natural (u := fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω)
    (fun _ ↦ (Finset.measurable_sum _ fun i _ ↦ hY i).stronglyMeasurable)
  have h := (hadp (n + 1)).sub ((hadp n).mono (Filtration.mono _ n.le_succ))
  convert h using 1
  ext ω
  simp [Finset.sum_range_succ]

/-- **The exponential martingale of a random walk.** For measurable, independent, identically
distributed increments with `exp (r Y 0)` integrable, `exp (r Sₙ) / mgf (Y 0) P r ^ n` is a
martingale for the natural filtration of the walk. -/
theorem martingale_exp_mul_sum_div_pow_mgf (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hint : Integrable (fun ω ↦ exp (r * Y 0 ω)) P) :
    Martingale (fun n ω ↦ exp (r * ∑ i ∈ Finset.range n, Y i ω) / mgf (Y 0) P r ^ n)
      (Filtration.natural (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω)
        (fun _ ↦ (Finset.measurable_sum _ fun i _ ↦ hY i).stronglyMeasurable)) P := by
  have hint' (i : ℕ) : Integrable (fun ω ↦ exp (r * Y i ω)) P :=
    ((hident i).comp (measurable_exp.comp (measurable_const_mul r))).integrable_iff.2 hint
  convert martingale_exp_mul_sum_div_prod_mgf (stronglyMeasurable_natural_sum hY)
    (indep_comap_natural_sum hY hind) hint' using 3 with _ ω
  simp [mgf_congr_identDistrib (hident _)]

/-- For measurable, independent, identically distributed increments and a rate `r` with
`mgf (Y 0) P r = 1`, such as an adjustment coefficient, `exp (r Sₙ)` is a martingale for the
natural filtration of the walk. -/
theorem martingale_exp_mul_sum (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hr : mgf (Y 0) P r = 1) :
    Martingale (fun n ω ↦ exp (r * ∑ i ∈ Finset.range n, Y i ω))
      (Filtration.natural (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω)
        (fun _ ↦ (Finset.measurable_sum _ fun i _ ↦ hY i).stronglyMeasurable)) P := by
  have hint : Integrable (fun ω ↦ exp (r * Y 0 ω)) P := by
    by_contra h
    simp [mgf_undef h] at hr
  simpa [hr] using martingale_exp_mul_sum_div_pow_mgf hY hind hident hint

end TauCeti.Probability
