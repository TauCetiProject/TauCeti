/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Independence.Integration
import Mathlib.Data.Fin.VecNotation

/-!
# Moments of independent Rademacher variables

For jointly independent variables with Rademacher law,
`iIndepFun.integral_rademacher_pair_mul_pair` computes the mixed fourth moment of two
coordinate products when the first pair has distinct indices.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.iIndepFun

open Classical in
/-- For independent Rademacher coordinates, the product of two distinct signs has mixed
moment one with a matching unordered pair and zero otherwise. -/
theorem integral_rademacher_pair_mul_pair {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : Ω → ι → ℝ} (hind : iIndepFun (fun i ω ↦ z ω i) μ)
    (hz : ∀ i, HasLaw (fun ω ↦ z ω i) TauCeti.Probability.rademacherMeasure μ)
    {i j k l : ι} (hij : i ≠ j) :
    ∫ ω, (z ω i * z ω j) * (z ω k * z ω l) ∂μ =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 1 else 0 := by
  let := hind.isProbabilityMeasure
  have hsquare (a : ι) : ∀ᵐ ω ∂μ, z ω a ^ 2 = 1 := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hz a).map_eq] with ω hω
    rcases hω with hω | hω <;> simp [hω]
  have hmatch : ∫ ω, (z ω i * z ω j) * (z ω i * z ω j) ∂μ = 1 := by
    calc
      _ = ∫ _, (1 : ℝ) ∂μ := ?_
      _ = 1 := by simp
    apply integral_congr_ae
    filter_upwards [hsquare i, hsquare j] with ω hi hj
    linear_combination z ω j ^ 2 * hi + hj
  have hzero (a b c d : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
      ∫ ω, (z ω a * z ω b) * (z ω c * z ω d) ∂μ = 0 := by
    let e : Fin 4 → ι := ![a, b, c, d]
    have hsingle (s : Fin 4) (hs : e s = e 0) : s = 0 := by
      fin_cases s <;> simp_all [e, Ne.symm]
    have hmean := (hz a).integral_rademacher_mean
    have hprod := hind.integral_fun_prod_comp_eq_zero (fun t ↦ (hz t).aemeasurable)
      (g := fun _ ↦ id) (fun _ ↦ measurable_id) hsingle hmean
    simpa [e, Fin.prod_univ_succ, mul_assoc] using hprod
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmatch
    · simpa only [mul_comm (z _ j) (z _ i)] using hmatch
  · by_cases hi : i ≠ k ∧ i ≠ l
    · exact hzero i j k l hij hi.1 hi.2
    · have hj : j ≠ k ∧ j ≠ l := by grind
      simpa only [mul_comm (z _ j) (z _ i)] using hzero j i k l hij.symm hj.1 hj.2

end ProbabilityTheory.iIndepFun
