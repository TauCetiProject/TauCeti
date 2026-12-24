/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.LocalLimit.Norming
import TauCeti.Probability.LocalLimit.RealLattice
import TauCeti.Probability.LocalLimit.Stable.CharFun

/-!
# Gnedenko's lattice local limit theorem in a stable domain of attraction

Let `X 0, X 1, …` be independent identically distributed integer random variables whose common law
has maximal span `d` on `c + dℤ`, and let `Sₙ = X 0 + ⋯ + X (n - 1)`. Suppose that
`(Sₙ - b n) / a n` converges in distribution to a law `ν` that is not a point mass, where `a n > 0`
for large `n`. Then the convergence is local: uniformly over the integers `k` in `n c + dℤ`,

`a n / d · P(Sₙ = k) - f((k - b n) / a n) → 0`,

where `f = Measure.charFunDensity ν` is the continuous density of `ν`. Almost surely `Sₙ` takes
no value outside `n c + dℤ`.

The norming constants `a n` and the centering constants `b n` are arbitrary, and no property of `ν`
is assumed beyond nondegeneracy: `ν` is then a stable law of some index `0 < α ≤ 2`, by
`ProbabilityTheory.iIndepFun.exists_eq_stableMeasure_of_tendstoInDistribution`, and `f` is
`TauCeti.Probability.stablePDFReal α β s m` for its parameters. The theorem covers in particular
summands with infinite variance in the domain of attraction of the normal law, and norming
constants that are not of the form `n ^ (1 / α)`.

Nondegeneracy of `ν` cannot be dropped. For the simple random walk `Sₙ / n → 0` in probability, but
`n P(Sₙ = 0) → ∞` along the even `n`, while the density of `δ₀` in the above sense is `0`.

## Proof

The general theorem `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendstoInDistribution` asks
for `a n → ∞` and for an integrable bound of `‖φ(t / a n)‖ ^ n` on a window `|t| ≤ δ a n`, where `φ`
is the characteristic function of `X 0`. The first holds because the law of `X 0` has a maximal
span, so it is not a point mass. For the second, stability of `ν` gives the bound
`exp (-C |t| ^ (α / 2))` for `1 ≤ |t| ≤ δ a n`, and `‖φ‖ ≤ 1` for `|t| ≤ 1`.

Real summands whose law has maximal span `h` on a coset `x₀ + hℤ` are reduced to integer summands by
the change of variable `X i = x₀ + h Y i`.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_stable_lattice`: the local limit theorem for integer
  summands.
* `ProbabilityTheory.iIndepFun.localLimit_stable_lattice_real`: the local limit theorem for real
  summands whose law has maximal span `h` on a coset `x₀ + hℤ`.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121.
* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of Mathematics
  and its Applications 27, Cambridge University Press, 1989, Theorem 8.4.1, p. 351.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, 1954, §50.
-/

public section

open MeasureTheory ProbabilityTheory Filter

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℕ → ℝ}
  {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **Gnedenko's lattice local limit theorem in a stable domain of attraction.** Let `X 0, X 1, …`
be independent identically distributed integer random variables whose law has maximal span `d` on
`c + dℤ`, let `Sₙ = X 0 + ⋯ + X (n - 1)`, and let `a n > 0` for large `n`. Suppose that
`(Sₙ - b n) / a n` converges in distribution to a law `ν` that is not a point mass. Then, uniformly
over the integers `k` in `n c + dℤ`, `a n / d · P(Sₙ = k) - f((k - b n) / a n) → 0`, where `f` is
the continuous density `Measure.charFunDensity ν` of the stable law `ν`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_stable_lattice {X : ℕ → Ω → ℤ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c : ℤ} {d : ℕ}
    (hspan : (P.map (X 0)).HasMaximalSpan c d) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) ν) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |a n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        ν.charFunDensity ((k - b n) / a n)| ≤ ε := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hindep' : iIndepFun (fun i ω ↦ (X i ω : ℝ)) P := hindep.comp _ fun _ ↦ hcast
  have hident' (i : ℕ) : IdentDistrib (fun ω ↦ (X i ω : ℝ)) (fun ω ↦ (X 0 ω : ℝ)) P P :=
    (hident i).comp hcast
  have := (Measure.isProbabilityMeasure_map_iff (hident' 0).aemeasurable_fst).2 ‹_›
  have hX : ¬ IsDegenerate (P.map fun ω ↦ (X 0 ω : ℝ)) := by
    simpa only [AEMeasurable.map_map_of_aemeasurable hcast.aemeasurable (hident 0).aemeasurable_fst,
      Function.comp_def] using hspan.not_isDegenerate_map_intCast
  have hatTop : Tendsto a atTop atTop :=
    (hindep'.tendsto_abs_norming_atTop hident' hX (ha.mono fun _ ↦ ne_of_gt) hconv).congr'
      (ha.mono fun _ ↦ abs_of_pos)
  obtain ⟨α, hα, hνα, -⟩ :=
    hindep'.exists_eq_stableMeasure_of_tendstoInDistribution hident' ha hν hconv
  obtain ⟨δ, hδ, C, hC, hbound⟩ :=
    hindep'.exists_norm_charFun_pow_le_exp hident' hνα hconv one_half_lt_one
  have hρ : 0 < 1 / 2 * α := by linarith [hα.1]
  -- The factor `exp C` makes the bound at least `1` for `|t| ≤ 1`.
  refine hindep.localLimit_lattice_of_tendstoInDistribution hident hspan hatTop hconv hδ
    (G := fun t ↦ Real.exp C * Real.exp (-(C * |t| ^ (1 / 2 * α)))) (.const_mul ?_ _) ?_
  · simpa using (integrable_abs_rpow_mul_exp_neg_mul_abs_rpow_iff (q := 0) hρ).2
      ⟨by norm_num, hC⟩
  filter_upwards [hbound, ha] with n hn han t ht
  rcases le_total 1 |t| with h1 | h1
  · exact (hn t h1 (by rwa [abs_of_pos han])).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hC.le))
  · refine (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)).trans ?_
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [mul_le_of_le_one_right hC.le (Real.rpow_le_one (abs_nonneg t) h1 hρ.le)]

/-- **The lattice local limit theorem for real summands in a stable domain of attraction.** Let
`X 0, X 1, …` be independent identically distributed real random variables whose law is carried by
`x₀ + hℤ` and by no `x' + h'ℤ` with `h' > h` (so `h > 0` is the maximal span), let
`Sₙ = X 0 + ⋯ + X (n - 1)`, and let `a n > 0` for large `n`. Suppose that `(Sₙ - b n) / a n`
converges in distribution to a law `ν` that is not a point mass. Then, uniformly over the points
`y = n x₀ + h k` of `n x₀ + hℤ`, `a n / h · P(Sₙ = y) - f((y - b n) / a n) → 0`, where `f` is the
continuous density `Measure.charFunDensity ν` of the stable law `ν`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_stable_lattice_real {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {x₀ h : ℝ}
    (hcarrier : P.map (X 0) {x | ¬ ∃ j : ℤ, x = x₀ + h * j} = 0)
    (hspan : ∀ x' h' : ℝ, h < h' → P.map (X 0) {x | ¬ ∃ j : ℤ, x = x' + h' * j} ≠ 0)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n)
      atTop id (fun _ ↦ P) ν) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |a n / h * P.real {ω | ∑ i ∈ Finset.range n, X i ω = n * x₀ + h * k} -
        ν.charFunDensity ((n * x₀ + h * k - b n) / a n)| ≤ ε := by
  have hh := Measure.pos_of_measure_setOf_not_exists_eq_add_mul_eq_zero hcarrier hspan
  have hX (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  let f : ℝ → ℤ := fun x ↦ ⌊(x - x₀) / h⌋
  have hf : Measurable f := ((measurable_id.sub_const x₀).div_const h).floor
  -- The integer variables `Y i = ⌊(X i - x₀) / h⌋` satisfy `X i = x₀ + h Y i` almost surely.
  have hXY (i : ℕ) : X i =ᵐ[P] fun ω ↦ x₀ + h * (f ∘ X i) ω :=
    (hX i).ae_eq_add_mul_floor_sub_div ((hident i).map_eq ▸ hcarrier)
  have hspanY : (P.map (f ∘ X 0)).HasMaximalSpan 0 1 := by
    rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hX 0),
      Measure.hasMaximalSpan_one_iff]
    exact Measure.hasMaximalSpanOne_map_floor_sub_div hcarrier hspan
  -- Their sums `Tₙ` satisfy `(Tₙ - (b n - n x₀) / h) / (a n / h) = (Sₙ - b n) / a n`.
  have hscale (n : ℕ) (y : ℝ) :
      (y - (b n - n * x₀) / h) / (a n / h) = (n * x₀ + h * y - b n) / a n := by
    field_simp
    ring
  have hconvY : TendstoInDistribution (fun n ω ↦
      (∑ i ∈ Finset.range n, ((f ∘ X i) ω : ℝ) - (b n - n * x₀) / h) / (a n / h))
      atTop id (fun _ ↦ P) ν := by
    refine hconv.congr (fun n ↦ ?_) .rfl
    filter_upwards [ae_all_iff.2 hXY] with ω hω
    rw [hscale, Finset.sum_congr rfl fun i _ ↦ hω i]
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  intro ε hε
  filter_upwards [(hindep.comp _ fun _ ↦ hf).localLimit_stable_lattice
    (fun i ↦ (hident i).comp hf) hspanY (ha.mono fun _ hn ↦ div_pos hn hh) hν hconvY ε hε]
    with n hn k
  rw [measureReal_sum_eq_add_mul_eq hXY hh.ne', ← hscale]
  simpa using hn k (by simp)

end TauCeti.Probability
