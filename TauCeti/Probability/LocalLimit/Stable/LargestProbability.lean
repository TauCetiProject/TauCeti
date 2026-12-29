/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Law
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
import TauCeti.Probability.LocalLimit.LargestProbability
import TauCeti.Probability.LocalLimit.RealLattice
import TauCeti.Probability.LocalLimit.Stable.Lattice
import TauCeti.Probability.LocalLimit.Stable.Nonlattice

/-!
# The largest probability of an interval in a stable domain of attraction

Let `X 0, X 1, …` be independent identically distributed random variables with sums `S n`, and
suppose that `(S n - b n) / a n` converges in distribution to a law `ν` that is not a point mass,
where `a n > 0` for large `n`. Then `ν` is a stable law with a bounded continuous density
`g = Measure.charFunDensity ν`, and `a n sup_x P(x ≤ S n ≤ x + h)` is bounded in `n`
(`ProbabilityTheory.iIndepFun.exists_abs_mul_measureReal_Icc_le`). This file computes its limit, for
every norming and centering and for `h ≥ 0`:

* `h sup g`, if the law of `X 0` is nonlattice;
* `δ (⌊h / δ⌋ + 1) sup g`, if the law of `X 0` is carried by a coset of `δℤ`, with `δ` maximal.

These limits are the sharp asymptotic constants in the uniform bound. If `C` is larger than the
limit, then `a n P(x ≤ S n ≤ x + h) ≤ C` for all large `n` and all `x`; if `C` is smaller, then this
fails for all large `n`, for some `x` depending on `n`. Since `sup g > 0`, by
`MeasureTheory.Measure.iSup_charFunDensity_pos`, the largest probability of an interval has the
exact order `1 / a n`, except that of a single point for a nonlattice law, which is `o(1 / a n)`.
For a symmetric stable law of index `α` and scale `s`, `sup g = Γ(1 / α) / (π α s)`, by
`TauCeti.Probability.iSup_stablePDFReal_zero_skew`.

The limits follow from the local limit theorems of Stone
(`ProbabilityTheory.iIndepFun.localLimit_stable_nonlattice`) and Gnedenko
(`ProbabilityTheory.iIndepFun.localLimit_stable_lattice` and
`ProbabilityTheory.iIndepFun.localLimit_stable_lattice_real`) and from the transfer theorems of
`TauCeti.Probability.LocalLimit.LargestProbability`. That file also has the case `a n = √n`, where
nothing is assumed about convergence in distribution.

## Main results

* `ProbabilityTheory.iIndepFun.tendsto_mul_iSup_measureReal_sum_mem_Icc`: nonlattice summands.
* `ProbabilityTheory.iIndepFun.tendsto_mul_iSup_measureReal_sum_mem_Icc_of_lattice`: real summands
  whose law has maximal span `δ` on a coset of `δℤ`.
* `ProbabilityTheory.iIndepFun.tendsto_mul_iSup_measureReal_intCast_sum_mem_Icc`: integer summands
  of maximal span `d`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of Mathematics
  and its Applications 27, Cambridge University Press, 1989, Theorems 8.4.1 and 8.4.2, p. 351, for
  the local limit theorems.
* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*,
  arXiv:1612.07635, (2.6) and (2.7), for the uniform bound as a consequence of the local limit
  theorems.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℕ → ℝ}
  {ν : Measure ℝ} [IsProbabilityMeasure ν] {h : ℝ}

/-- **The largest probability of an interval for nonlattice summands.** Let `X 0, X 1, …` be
independent identically distributed real random variables whose law is carried by no coset
`x₀ + rℤ`, `r > 0`, with sums `S n`, and let `a n > 0` for large `n`. Suppose that
`(S n - b n) / a n` converges in distribution to a law `ν` that is not a point mass. Then, for
`h ≥ 0`, `a n sup_x P(S n ∈ [x, x + h]) → h sup g`, where `g` is the continuous density
`Measure.charFunDensity ν` of the stable law `ν`. For `h = 0` the largest probability of a single
value is `o(1 / a n)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_mul_iSup_measureReal_sum_mem_Icc
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlattice : ¬ (P.map (X 0)).IsLatticeLaw) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hh : 0 ≤ h) :
    Tendsto (fun n ↦ a n * ⨆ x, P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)}) atTop
      (𝓝 (h * ⨆ y, ν.charFunDensity y)) :=
  tendsto_mul_iSup_measureReal_mem_Icc_of_localLimit (P' := fun _ ↦ P)
    (fun n ω ↦ ∑ i ∈ Finset.range n, X i ω) ha h fun ε hε ↦
      (hindep.localLimit_stable_nonlattice hident hlattice ha hν hconv h ε hε).mono
        fun _ hn x ↦ hn x h ⟨hh, le_rfl⟩

/-- **The largest probability of an interval for lattice summands.** Let `X 0, X 1, …` be
independent identically distributed real random variables whose law is carried by `x₀ + δℤ` and by
no `x' + δ'ℤ` with `δ' > δ` (so `δ > 0` is the maximal span), with sums `S n`, and let `a n > 0` for
large `n`. Suppose that `(S n - b n) / a n` converges in distribution to a law `ν` that is not a
point mass. Then, for `h ≥ 0`, `a n sup_x P(S n ∈ [x, x + h]) → δ (⌊h / δ⌋ + 1) sup g`, where `g` is
the continuous density `Measure.charFunDensity ν` of the stable law `ν`. For `h < δ` the limit is
that of the largest probability of a single value, `δ sup g`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_mul_iSup_measureReal_sum_mem_Icc_of_lattice
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {x₀ δ : ℝ} (hcarrier : P.map (X 0) {x : ℝ | ¬ ∃ j : ℤ, x = x₀ + δ * j} = 0)
    (hspan : ∀ x' δ' : ℝ, δ < δ' → P.map (X 0) {x : ℝ | ¬ ∃ j : ℤ, x = x' + δ' * j} ≠ 0)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hh : 0 ≤ h) :
    Tendsto (fun n ↦ a n * ⨆ x, P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)}) atTop
      (𝓝 (δ * (⌊h / δ⌋₊ + 1) * ⨆ y, ν.charFunDensity y)) :=
  tendsto_mul_iSup_measureReal_sum_mem_Icc_of_localLimit_lattice hident
    (Measure.pos_of_measure_setOf_not_exists_eq_add_mul_eq_zero hcarrier hspan)
    (ae_iff.2 hcarrier) (hindep.tendsto_norming_atTop hident ha hν hconv)
    Measure.continuous_charFunDensity ν.bddAbove_range_charFunDensity hh
    (hindep.localLimit_stable_lattice_real hident hcarrier hspan ha hν hconv)

/-- **The largest probability of an interval for integer summands.** Let `X 0, X 1, …` be
independent identically distributed integer random variables whose law has maximal span `d`, with
sums `S n`, and let `a n > 0` for large `n`. Suppose that `(S n - b n) / a n` converges in
distribution to a law `ν` that is not a point mass. Then, for `h ≥ 0`,
`a n sup_x P(S n ∈ [x, x + h]) → d (⌊h / d⌋ + 1) sup g`, where `x` ranges over the real numbers and
`g` is the continuous density `Measure.charFunDensity ν` of the stable law `ν`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_mul_iSup_measureReal_intCast_sum_mem_Icc
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) ν) (hh : 0 ≤ h) :
    Tendsto (fun n ↦ a n * ⨆ x : ℝ,
        P.real {ω | ((∑ i ∈ Finset.range n, X i ω : ℤ) : ℝ) ∈ Icc x (x + h)}) atTop
      (𝓝 (d * (⌊h / d⌋₊ + 1) * ⨆ y, ν.charFunDensity y)) := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hatop : Tendsto a atTop atTop := (hindep.comp _ fun _ ↦ hcast).tendsto_norming_atTop
    (fun i ↦ (hident i).comp hcast) ha hν hconv
  exact tendsto_mul_iSup_measureReal_intCast_sum_mem_Icc_of_localLimit hident hspan.pos.ne'
    hspan.ae_dvd_sub hatop Measure.continuous_charFunDensity ν.bddAbove_range_charFunDensity hh
    (hindep.localLimit_stable_lattice hident hspan ha hν hconv)

end TauCeti.Probability
