/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.LocalLimit.Stable.Lattice
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.LocalLimit.RealLattice

/-!
# Examples for the lattice local limit theorem in a stable domain of attraction

* Integer summands attracted to a law that is not a point mass have a maximal span, so the theorem
  needs no assumption on the span.
* The limit density is the density `stablePDFReal α β s m` of a stable law of positive scale.
* For summands with finite variance, norming constants `√n` and centering constants `n E[X 0]`, the
  limit density is the normal density.
* The limit must not be a point mass. For centred summands with finite variance whose law has
  maximal span `d` on `dℤ`, `Sₙ / n` converges in distribution to `δ₀`, whose inversion density is
  `0`, but `n / d · P(Sₙ = 0)` does not tend to `0`.
-/

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter Real
open scoped NNReal

namespace TauCeti.Examples.LocalLimitStableLattice

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The local limit theorem without an assumption on the span: the law of `X 0` has a maximal span
`d`, on some coset `c + dℤ`, and the theorem holds for this `c` and this `d`. -/
example [IsProbabilityMeasure P] {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {a b : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) ν) :
    ∃ (c : ℤ) (d : ℕ), (P.map (X 0)).HasMaximalSpan c d ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
        |a n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
          ν.charFunDensity ((k - b n) / a n)| ≤ ε := by
  obtain ⟨c, d, hspan⟩ := hconv.exists_hasMaximalSpan hident hν
  exact ⟨c, d, hspan, hindep.localLimit_stable_lattice hident hspan ha hν hconv⟩

/-- The local limit theorem with the limit density written as that of a stable law. -/
example [IsProbabilityMeasure P] {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) ν) :
    ∃ α ∈ Set.Ioc (0 : ℝ) 2, ∃ β : ℝ, |β| ≤ 1 ∧ ∃ s : ℝ≥0, 0 < s ∧ ∃ m : ℝ,
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
        |a n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
          stablePDFReal α β s m ((k - b n) / a n)| ≤ ε := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  obtain ⟨α, hα, -, β, hβ, s, hs, m, rfl⟩ :=
    (hindep.comp _ fun _ ↦ hcast).exists_eq_stableMeasure_of_tendstoInDistribution
      (fun i ↦ (hident i).comp hcast) (.of_forall ha) hν hconv
  simp only [stablePDFReal_def]
  exact ⟨α, hα, β, hβ, s, hs, m, hindep.localLimit_stable_lattice hident hspan (.of_forall ha) hν
    hconv⟩

/-- For square-integrable summands, the theorem with `a n = √n` and `b n = n E[X 0]` is the local
limit theorem with the normal density. The variance is positive because the law of `X 0` has a
maximal span. -/
example {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d)
    (hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |√n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        gaussianPDFReal 0 (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal
          ((k - n * P[fun ω ↦ (X 0 ω : ℝ)]) / √n)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have := nullSingletonClass_gaussianReal (μ := 0) (toNNReal_pos.2 (hspan.variance_pos hX)).ne'
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ω ↦ (X i ω : ℝ)) HasLaw.id hX
    (hindep.comp _ fun _ ↦ hcast) fun i ↦ (hident i).comp hcast
  rw [← charFunDensity_gaussianReal]
  exact hindep.localLimit_stable_lattice hident hspan
    ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity)
    (Measure.not_isDegenerate_of_nullSingletonClass _) (by simpa only [div_eq_inv_mul] using hclt)

/-- The limit must not be a point mass. For centred square-integrable summands whose law has
maximal span `d` on `dℤ`, `Sₙ / n` converges in distribution to `δ₀`, but the conclusion fails for
`a n = n`, `b n = 0` and the inversion density of `δ₀`, which is `0`. -/
example [IsProbabilityMeasure P] {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan 0 d) (hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P)
    (hmean : P[fun ω ↦ (X 0 ω : ℝ)] = 0) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - 0) / n) atTop id
        (fun _ ↦ P) (Measure.dirac 0) ∧
      ¬ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * 0 →
        |n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
          (Measure.dirac 0).charFunDensity ((k - 0) / n)| ≤ ε := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  constructor
  · -- By the strong law of large numbers, `Sₙ / n → 0` almost surely.
    have hS (n : ℕ) : AEMeasurable (fun ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - 0) / n) P := by
      have (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
      fun_prop
    have hlln := strong_law_ae_real (fun i ω ↦ (X i ω : ℝ)) (hX.integrable one_le_two)
      (fun i j hij ↦ (hindep.indepFun hij).comp hcast hcast) fun i ↦ (hident i).comp hcast
    rw [hmean] at hlln
    refine (tendstoInDistribution_iff_tendsto_charFun hS aemeasurable_id).2 ?_
    have hzero := tendstoInDistribution_of_ae_tendsto hS (aemeasurable_const (b := 0))
      (by simpa using hlln)
    simpa using fun t ↦ hzero.tendsto_charFun t
  · -- `n / d · P(Sₙ = 0) ≥ √n / d · P(Sₙ = 0)`, which tends to the normal density at `0`.
    intro H
    set g := gaussianPDFReal 0 (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal 0
    have hg : 0 < g := gaussianPDFReal_pos _ _ _ (toNNReal_pos.2 (hspan.variance_pos hX)).ne'
    obtain ⟨n, h₁, h₂, hn⟩ := ((localLimit_lattice_of_hasMaximalSpan X hindep hident hspan (g / 3)
      (by positivity)).and ((H (g / 3) (by positivity)).and (eventually_ge_atTop 1))).exists
    have h₁ : g - g / 3 ≤ √n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = 0} := by
      have := (abs_le.1 (h₁ 0)).1
      simp only [hmean, Int.cast_zero, mul_zero, add_zero, sub_zero, zero_div] at this
      linarith
    have h₂ : n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = 0} ≤ g / 3 := by
      simpa using (abs_le.1 (h₂ 0 (by simp))).2
    have hsqrt : √n ≤ n := sqrt_le_self_iff.2 (Or.inr (by exact_mod_cast hn))
    have : √n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = 0} ≤
        n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = 0} := by gcongr
    linarith

end TauCeti.Examples.LocalLimitStableLattice
