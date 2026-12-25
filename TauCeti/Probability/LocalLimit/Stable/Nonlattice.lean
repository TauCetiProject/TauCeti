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
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
import TauCeti.Probability.LocalLimit.Interval
import TauCeti.Probability.LocalLimit.Stable.CharFun

/-!
# Stone's local limit theorem in a stable domain of attraction

Let `X 0, X 1, …` be independent identically distributed real random variables, and let
`Sₙ = X 0 + ⋯ + X (n - 1)`. Suppose that `(Sₙ - b n) / a n` converges in distribution to a law `ν`
that is not a point mass, where `a n > 0` for large `n`. If the common law is nonlattice, that is,
not carried by any `c + dℤ` with `d > 0`, then the convergence is local: for every `H`, uniformly in
the real `x` and in `h ∈ [0, H]`,

`a n · P(Sₙ ∈ [x, x + h]) - h g((x - b n) / a n) → 0`,

where `g = Measure.charFunDensity ν` is the continuous density of `ν`. The convergence in
distribution only gives the probabilities of intervals of length comparable with `a n`, and the law
of `Sₙ` need not have a density.

The norming constants `a n` and the centering constants `b n` are arbitrary, and no property of `ν`
is assumed beyond nondegeneracy: `ν` is then a stable law of some index `0 < α ≤ 2`, by
`ProbabilityTheory.iIndepFun.exists_eq_stableMeasure_of_tendstoInDistribution`, and `g` is
`TauCeti.Probability.stablePDFReal α β s m` for its parameters. Summands of finite variance are the
case `a n = √n` (`TauCeti.Probability.localLimit_nonlattice`); summands with infinite variance in
the domain of attraction of the normal law are covered as well.

The nonlattice hypothesis cannot be dropped: if the `X i` are integers, then `Sₙ` never falls in
`[k + 1 / 4, k + 3 / 4]` for an integer `k`, while `g((x - b n) / a n)` does not tend to `0`
uniformly over the points `x = k + 1 / 4`. For integer summands the local limit theorem concerns the
probabilities `P(Sₙ = k)`; see
`ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendstoInDistribution`.

## Proof

By `TauCeti.Probability.eventually_abs_mul_measureReal_Icc_sub_charFunDensity_le` it is enough that,
for every `T > 0`, the characteristic function of `(Sₙ - b n) / a n`, cut off to `|t| ≤ T a n`,
converges in `L¹` to that of `ν`. This is
`ProbabilityTheory.iIndepFun.tendsto_integral_norm_indicator_charFun_sub`, whose condition
`‖φ(u)‖ < 1` for `0 < |u| ≤ T` on the characteristic function `φ` of `X 0` holds for every `T`
because the law is nonlattice.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_stable_nonlattice`: Stone's local limit theorem.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of Mathematics
  and its Applications 27, Cambridge University Press, 1989, Theorem 8.4.2, p. 351.
* C. Stone, *A local limit theorem for nonlattice multi-dimensional distribution functions*,
  Ann. Math. Statist. 36 (1965), 546–551.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  {a b : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **Stone's local limit theorem in a stable domain of attraction.** Let `X 0, X 1, …` be
independent identically distributed real random variables with a nonlattice law, let
`Sₙ = X 0 + ⋯ + X (n - 1)`, and let `a n > 0` for large `n`. Suppose that `(Sₙ - b n) / a n`
converges in distribution to a law `ν` that is not a point mass. Then, uniformly in the real `x` and
in `h ∈ [0, H]`, `a n · P(Sₙ ∈ [x, x + h]) - h g((x - b n) / a n) → 0`, where `g` is the continuous
density `Measure.charFunDensity ν` of the stable law `ν`. For `h = 0` this says that
`a n · P(Sₙ = x) → 0` uniformly in `x`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_stable_nonlattice (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hlattice : ¬ (P.map (X 0)).IsLatticeLaw)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |a n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * ν.charFunDensity ((x - b n) / a n)| ≤ ε := by
  intro ε hε
  obtain ⟨α, -, hνα, -⟩ :=
    hindep.exists_eq_stableMeasure_of_tendstoInDistribution hident ha hν hconv
  have hS (n : ℕ) : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).2 ‹_›
  have hmap (n : ℕ) : (P.map fun ω ↦ ∑ i ∈ Finset.range n, X i ω).map (fun x ↦ (x - b n) / a n) =
      P.map fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n :=
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hS n)
  -- The nonlattice hypothesis allows every window `|t| ≤ T a n`.
  have hlim (T : ℝ) (hT : 0 < T) : Tendsto (fun n ↦ ∫ t, ‖(Ioc (-(T * a n)) (T * a n)).indicator
      (charFun ((P.map fun ω ↦ ∑ i ∈ Finset.range n, X i ω).map fun x ↦ (x - b n) / a n)) t -
        charFun ν t‖) atTop (𝓝 0) := by
    refine (hindep.tendsto_integral_norm_indicator_charFun_sub hident hνα.isStableLaw hconv hT
      fun u hu _ ↦ Measure.norm_charFun_lt_one_of_not_isLatticeLaw hlattice hu).congr' ?_
    filter_upwards [ha] with n hn
    rw [hmap, abs_of_pos hn]
  filter_upwards [eventually_abs_mul_measureReal_Icc_sub_charFunDensity_le
    (hindep.tendsto_norming_atTop hident ha hν hconv) hνα.isStableLaw.integrable_charFun hlim H hε]
    with n hn x h hh
  have h₁ := hn x h hh
  rwa [map_measureReal_apply_of_aemeasurable (hS n) measurableSet_Icc] at h₁

end TauCeti.Probability
