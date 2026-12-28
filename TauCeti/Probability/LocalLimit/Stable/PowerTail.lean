/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Law
public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.Distributions.Stable.Tails
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.Probability.Distributions.Stable.PowerTail
import TauCeti.Probability.LocalLimit.Stable.Lattice
import TauCeti.Probability.LocalLimit.Stable.Nonlattice

/-!
# Local limit theorems for power-law tails

Let `X 0, X 1, …` be independent identically distributed real random variables, and let
`Sₙ = X 0 + ⋯ + X (n - 1)`. Suppose that the tails are asymptotic to powers of index `α ∈ (0, 2)`:
as `x → ∞`,

`x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)`

with `s > 0`, where `C_α = Γ(α) sin (π α / 2) / π` is `stableTailConstant α`. Any two limits
`c₁, c₂ ≥ 0` that are not both zero have this form, with `β = (c₁ - c₂) / (c₁ + c₂)` and
`2 C_α s ^ α = c₁ + c₂`
(`TauCeti.Probability.exists_rpow_mul_one_add_eq_and_one_sub_eq`).

This file proves the local limit theorem for `Sₙ` with explicit constants, for integer laws and for
nonlattice laws.

* *Integer variables.* If the law has maximal span `d` on `c + dℤ`, then, uniformly over the `k` in
  `n c + dℤ`, `n ^ (1 / α) / d · P(Sₙ = k) - f((k - bₙ) / n ^ (1 / α)) → 0`.
* *Nonlattice laws*, those not carried by any `c + dℤ` with `d > 0`; for instance a law with a
  density. Then for every `H`, uniformly in the real `x` and in `h ∈ [0, H]`,
  `n ^ (1 / α) · P(Sₙ ∈ [x, x + h]) - h f((x - bₙ) / n ^ (1 / α)) → 0`.

In both cases:

* for `α < 1` there is no centering, `bₙ = 0`, and `f` is the density of
  `stableMeasure α β s (β s tan (π α / 2))`;
* for `α > 1` the centering is `bₙ = n E[X 0]`, and `f` is the same density;
* for symmetric summands and every `α ∈ (0, 2)`, including `α = 1`, there is no centering, and `f`
  is the density of `stableMeasure α 0 s 0`.

The location `β s tan (π α / 2)` is the one for which the stable law is strictly stable: in Nolan's
`S₁` parametrization its location is zero. For `α = 1` this file treats symmetric laws only. Integer
variables with other tails of index one are treated in
`TauCeti.Probability.LocalLimit.Stable.TailAttraction`, with the centering expressed through
truncated means: see `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails_one`, and
`ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails` for every `α ∈ (0, 2)`. When the
two tails are not balanced, `β ≠ 0`, the centering at index one is of order `n log n`.

The convergence in distribution of `(Sₙ - bₙ) / n ^ (1 / α)` is proved in
`TauCeti.Probability.Distributions.Stable.PowerTail`. The local limit theorems are then those of
Gnedenko, `ProbabilityTheory.iIndepFun.localLimit_stable_lattice`, and Stone,
`ProbabilityTheory.iIndepFun.localLimit_stable_nonlattice`.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails_of_lt_one` and
  `ProbabilityTheory.iIndepFun.localLimit_nonlattice_of_tendsto_tails_of_lt_one`: the case `α < 1`.
* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails_of_one_lt` and
  `ProbabilityTheory.iIndepFun.localLimit_nonlattice_of_tendsto_tails_of_one_lt`: the case
  `1 < α < 2`.
* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tail_of_symmetric` and
  `ProbabilityTheory.iIndepFun.localLimit_nonlattice_of_tendsto_tail_of_symmetric`: symmetric
  summands, `0 < α < 2`.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Chapter II, §6, and Theorem 4.2.1, p. 121.
* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of Mathematics
  and its Applications 27, Cambridge University Press, 1989, Theorem 8.4.2, p. 351.
* C. Stone, *A local limit theorem for nonlattice multi-dimensional distribution functions*,
  Ann. Math. Statist. 36 (1965), 546–551.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, 1954, §35 and §50.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped NNReal Topology

namespace TauCeti.Probability

variable {α β : ℝ} {s : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Integer variables -/

section Lattice

variable {X : ℕ → Ω → ℤ}

/-- **The lattice local limit theorem for power-law tails of index `0 < α < 1`.** Let `X 0, X 1, …`
be independent identically distributed integer random variables of maximal span `d` on `c + dℤ`,
with `x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` for some
`s > 0`, where `C_α = stableTailConstant α`. Then, with `Sₙ = X 0 + ⋯ + X (n - 1)`, the difference
between `n ^ (1 / α) / d · P(Sₙ = k)` and `f (k / n ^ (1 / α))` tends to zero uniformly over the `k`
in `n c + dℤ`, where `f` is the density of the stable law `stableMeasure α β s (β s tan (π α / 2))`.
The hypotheses force `|β| ≤ 1`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails_of_lt_one
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) (hs : 0 < s) (hα0 : 0 < α)
    (hα : α < 1)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α β s (β * s * tan (π * α / 2)) (k / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hα2 : α ∈ Ioo 0 2 := ⟨hα0, by linarith⟩
  have := isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα2)
    (abs_le_one_of_tendsto_tails hα2 hs hright hleft) s (β * s * tan (π * α / 2))
  have hconv :=
    (hindep.comp _ fun _ ↦ hcast).tendstoInDistribution_stableMeasure_of_tendsto_tails_of_lt_one
      (fun i ↦ (hident i).comp hcast) hα hright hleft
  simpa only [stablePDFReal_def, sub_zero] using
    hindep.localLimit_stable_lattice (a := fun n ↦ (n : ℝ) ^ α⁻¹) (b := fun _ ↦ 0) hident
      hspan ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity)
      (not_isDegenerate_stableMeasure hs _)
      (by simpa only [Function.comp_apply, sub_zero] using hconv)

/-- **The lattice local limit theorem for power-law tails of index `1 < α < 2`.** Let `X 0, X 1, …`
be independent identically distributed integer random variables of maximal span `d` on `c + dℤ`,
with `x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` for some
`s > 0`, where `C_α = stableTailConstant α`. Then, with `Sₙ = X 0 + ⋯ + X (n - 1)`, the difference
between `n ^ (1 / α) / d · P(Sₙ = k)` and `f ((k - n E[X 0]) / n ^ (1 / α))` tends to zero uniformly
over the `k` in `n c + dℤ`, where `f` is the density of the stable law
`stableMeasure α β s (β s tan (π α / 2))`. The hypotheses force `|β| ≤ 1` and make `X 0`
integrable. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails_of_one_lt
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) (hs : 0 < s) (hα1 : 1 < α)
    (hα : α < 2)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α β s (β * s * tan (π * α / 2))
          ((k - n * ∫ ω, (X 0 ω : ℝ) ∂P) / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hα2 : α ∈ Ioo 0 2 := ⟨by linarith, hα⟩
  have := isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα2)
    (abs_le_one_of_tendsto_tails hα2 hs hright hleft) s (β * s * tan (π * α / 2))
  simp only [stablePDFReal_def]
  exact hindep.localLimit_stable_lattice hident hspan
    ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity) (not_isDegenerate_stableMeasure hs _)
    ((hindep.comp _ fun _ ↦ hcast).tendstoInDistribution_stableMeasure_of_tendsto_tails_of_one_lt
      (fun i ↦ (hident i).comp hcast) hα1 hα hright hleft)

/-- **The lattice local limit theorem for symmetric laws with power-law tails of index
`0 < α < 2`.** Let `X 0, X 1, …` be independent identically distributed integer random variables of
maximal span `d` on `c + dℤ`, such that `X 0` and `-X 0` have the same law and
`x ^ α P(X 0 > x) → C_α s ^ α` for some `s > 0`, where `C_α = stableTailConstant α`. Then, with
`Sₙ = X 0 + ⋯ + X (n - 1)`, the difference between `n ^ (1 / α) / d · P(Sₙ = k)` and
`f (k / n ^ (1 / α))` tends to zero uniformly over the `k` in `n c + dℤ`, where `f` is the density
of the symmetric stable law `stableMeasure α 0 s 0`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tail_of_symmetric
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) (hs : 0 < s) (hα : α ∈ Ioo 0 2)
    (hsymm : IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P)
    (htail : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α))) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α 0 s 0 (k / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have := isProbabilityMeasure_stableMeasure (β := 0) (Ioo_subset_Ioc_self hα) (by simp) s 0
  have hconv :=
    (hindep.comp _ fun _ ↦ hcast).tendstoInDistribution_stableMeasure_of_tendsto_tail_of_symmetric
      (fun i ↦ (hident i).comp hcast) hα.2
      (by simpa [Function.comp_def] using hsymm.comp hcast) htail
  simpa only [stablePDFReal_def, sub_zero] using
    hindep.localLimit_stable_lattice (a := fun n ↦ (n : ℝ) ^ α⁻¹) (b := fun _ ↦ 0) hident
      hspan ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity)
      (not_isDegenerate_stableMeasure hs _)
      (by simpa only [Function.comp_apply, sub_zero] using hconv)

end Lattice

/-! ### Nonlattice laws -/

section Nonlattice

variable {X : ℕ → Ω → ℝ}

/-- **Stone's local limit theorem for power-law tails of index `0 < α < 1`.** Let `X 0, X 1, …` be
independent identically distributed real random variables with a nonlattice law, with
`x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` for some
`s > 0`, where `C_α = stableTailConstant α`. Then, with `Sₙ = X 0 + ⋯ + X (n - 1)`, the difference
between `n ^ (1 / α) P(Sₙ ∈ [x, x + h])` and `h f (x / n ^ (1 / α))` tends to zero uniformly in the
real `x` and in `h ∈ [0, H]`, where `f` is the density of the stable law
`stableMeasure α β s (β s tan (π α / 2))`. The hypotheses force `|β| ≤ 1`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_nonlattice_of_tendsto_tails_of_lt_one
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlattice : ¬ (P.map (X 0)).IsLatticeLaw) (hs : 0 < s) (hα0 : 0 < α) (hα : α < 1)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |(n : ℝ) ^ α⁻¹ * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * stablePDFReal α β s (β * s * tan (π * α / 2)) (x / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hα2 : α ∈ Ioo 0 2 := ⟨hα0, by linarith⟩
  have := isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα2)
    (abs_le_one_of_tendsto_tails hα2 hs hright hleft) s (β * s * tan (π * α / 2))
  have hconv := hindep.tendstoInDistribution_stableMeasure_of_tendsto_tails_of_lt_one hident hα
    hright hleft
  simpa only [stablePDFReal_def, sub_zero] using
    hindep.localLimit_stable_nonlattice (a := fun n ↦ (n : ℝ) ^ α⁻¹) (b := fun _ ↦ 0) hident
      hlattice ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity)
      (not_isDegenerate_stableMeasure hs _)
      (by simpa only [sub_zero] using hconv) H

/-- **Stone's local limit theorem for power-law tails of index `1 < α < 2`.** Let `X 0, X 1, …` be
independent identically distributed real random variables with a nonlattice law, with
`x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` for some
`s > 0`, where `C_α = stableTailConstant α`. Then, with `Sₙ = X 0 + ⋯ + X (n - 1)`, the difference
between `n ^ (1 / α) P(Sₙ ∈ [x, x + h])` and `h f ((x - n E[X 0]) / n ^ (1 / α))` tends to zero
uniformly in the real `x` and in `h ∈ [0, H]`, where `f` is the density of the stable law
`stableMeasure α β s (β s tan (π α / 2))`. The hypotheses force `|β| ≤ 1` and make `X 0`
integrable. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_nonlattice_of_tendsto_tails_of_one_lt
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlattice : ¬ (P.map (X 0)).IsLatticeLaw) (hs : 0 < s) (hα1 : 1 < α) (hα : α < 2)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |(n : ℝ) ^ α⁻¹ * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * stablePDFReal α β s (β * s * tan (π * α / 2))
          ((x - n * P[X 0]) / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hα2 : α ∈ Ioo 0 2 := ⟨by linarith, hα⟩
  have := isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα2)
    (abs_le_one_of_tendsto_tails hα2 hs hright hleft) s (β * s * tan (π * α / 2))
  simp only [stablePDFReal_def]
  exact hindep.localLimit_stable_nonlattice hident hlattice
    ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity) (not_isDegenerate_stableMeasure hs _)
    (hindep.tendstoInDistribution_stableMeasure_of_tendsto_tails_of_one_lt hident hα1 hα hright
      hleft) H

/-- **Stone's local limit theorem for symmetric laws with power-law tails of index `0 < α < 2`.**
Let `X 0, X 1, …` be independent identically distributed real random variables with a nonlattice
law, such that `X 0` and `-X 0` have the same law and `x ^ α P(X 0 > x) → C_α s ^ α` for some
`s > 0`, where `C_α = stableTailConstant α`. Then, with `Sₙ = X 0 + ⋯ + X (n - 1)`, the difference
between `n ^ (1 / α) P(Sₙ ∈ [x, x + h])` and `h f (x / n ^ (1 / α))` tends to zero uniformly in the
real `x` and in `h ∈ [0, H]`, where `f` is the density of the symmetric stable law
`stableMeasure α 0 s 0`. For `α = 1` this is the Cauchy density of location `0` and scale `s`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_nonlattice_of_tendsto_tail_of_symmetric
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlattice : ¬ (P.map (X 0)).IsLatticeLaw) (hs : 0 < s) (hα : α ∈ Ioo 0 2)
    (hsymm : IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P)
    (htail : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α))) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |(n : ℝ) ^ α⁻¹ * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * stablePDFReal α 0 s 0 (x / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have := isProbabilityMeasure_stableMeasure (β := 0) (Ioo_subset_Ioc_self hα) (by simp) s 0
  have hconv := hindep.tendstoInDistribution_stableMeasure_of_tendsto_tail_of_symmetric hident hα.2
    hsymm htail
  simpa only [stablePDFReal_def, sub_zero] using
    hindep.localLimit_stable_nonlattice (a := fun n ↦ (n : ℝ) ^ α⁻¹) (b := fun _ ↦ 0) hident
      hlattice ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity)
      (not_isDegenerate_stableMeasure hs _)
      (by simpa only [sub_zero] using hconv) H

end Nonlattice

end TauCeti.Probability
