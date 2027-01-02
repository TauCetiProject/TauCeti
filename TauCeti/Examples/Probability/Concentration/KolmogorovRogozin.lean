/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LevyConcentration
public import TauCeti.Topology.UnitInterval.Half

import TauCeti.Probability.Concentration.KolmogorovRogozin
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Examples and sharpness checks for the Kolmogorov–Rogozin inequality

These examples illustrate `TauCeti.Probability.concentration_finsetSum_le` and verify the necessity
of its positive-dispersion and independence hypotheses.

## Main results

* `TauCeti.Examples.KolmogorovRogozin.concentration_sum_bernoulliMeasure_le`: for `n > 0`
  independent fair `{0, 1}` Bernoulli random variables, `concentration_finsetSum_le` bounds the
  concentration of their sum at radius `1 / 2` by `(π² √π / 2) / √(n / 2)`.
* `TauCeti.Examples.KolmogorovRogozin.zero_dispersion_lt_concentration`: dropping `0 < D` fails for
  every constant `C`, using a single constant variable `X 0 = 0` at radius `δ = 1`.
* `TauCeti.Examples.KolmogorovRogozin.exists_div_sqrt_lt_concentration`: dropping `iIndepFun` fails
  for every constant `C`, using `n` identical copies of a fair `{0, 1}` Bernoulli variable at
  radius `δ = 1 / 2`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.KolmogorovRogozin

private lemma concentration_bernoulliMeasure_half :
    (bernoulliMeasure (1 : ℝ) 0 unitInterval.half).toProbabilityMeasure.concentration (1 / 2) =
      1 / 2 := by
  classical
  refine le_antisymm (ProbabilityMeasure.concentration_le_of_forall fun u ↦ ?_) ?_
  · rw [Measure.coe_toProbabilityMeasure,
      bernoulliMeasure_real_apply unitInterval.half measurableSet_Ioo]
    split_ifs with h1 h0
    · exfalso; linarith [h1.right, h0.left]
    all_goals norm_num [unitInterval.coe_half]
  · have hle := ProbabilityMeasure.measureReal_Ioo_le_concentration
      (bernoulliMeasure (1 : ℝ) 0 unitInterval.half).toProbabilityMeasure 0 (1 / 2)
    rw [Measure.coe_toProbabilityMeasure,
      bernoulliMeasure_real_apply unitInterval.half measurableSet_Ioo] at hle
    norm_num [unitInterval.coe_half] at hle
    exact hle

/-- Applying `concentration_finsetSum_le` to `n > 0` independent fair `{0, 1}` Bernoulli random
variables gives `Q(law (∑ X), 1 / 2) ≤ (π² √π / 2) / √(n / 2)`. -/
theorem concentration_sum_bernoulliMeasure_le {n : ℕ} (hn : 0 < n) :
    let P : Measure (Fin n → Bool) :=
      Measure.pi fun _ ↦ bernoulliMeasure true false unitInterval.half
    let X : Fin n → (Fin n → Bool) → ℝ :=
      fun j ↦ {x : Fin n → Bool | x j = true}.indicator (1 : (Fin n → Bool) → ℝ)
    (P.map (fun ω ↦ ∑ j, X j ω)).toProbabilityMeasure.concentration (1 / 2) ≤
      (Real.pi ^ 2 * Real.sqrt Real.pi / 2) / Real.sqrt ((n : ℝ) / 2) := by
  intro P X
  have hmeas : ∀ j : Fin n, AEMeasurable (X j) P :=
    fun _ ↦ (measurable_const.indicator (Set.to_countable _).measurableSet).aemeasurable
  have hindep : iIndepFun (Finset.univ.restrict X) P :=
    (TauCeti.Probability.iIndepFun_pi_bernoulliMeasure_indicator_eval
      (fun _ : Fin n ↦ unitInterval.half)).restrict _
  have hlaw (j : Fin n) : P.map (X j) = bernoulliMeasure (1 : ℝ) 0 unitInterval.half := by
    have hcomp :
        X j = (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ (fun x : Fin n → Bool ↦ x j) := by
      ext x
      cases hx : x j <;> simp [X, hx]
    rw [hcomp,
      (Measure.map_map (g := fun b : Bool ↦ if b then (1 : ℝ) else 0)
        (f := fun x : Fin n → Bool ↦ x j) Measurable.of_discrete (measurable_pi_apply j)).symm,
      (measurePreserving_eval
        (fun _ : Fin n ↦ bernoulliMeasure true false unitInterval.half) j).map_eq,
      map_bernoulliMeasure]
    simp
  have hD : ∑ j ∈ (Finset.univ : Finset (Fin n)),
      (1 - (P.map (X j)).toProbabilityMeasure.concentration (1 / 2)) = (n : ℝ) / 2 := by
    simp only [hlaw, concentration_bernoulliMeasure_half]
    simp
    ring
  have h := TauCeti.Probability.concentration_finsetSum_le (fun j _ ↦ hmeas j) hindep (1 / 2)
    (by rw [hD]; positivity)
  rwa [hD] at h

/-- Sharpness of `0 < D` in `concentration_finsetSum_le`: for a single constant random variable
`X 0 = 0` at radius `δ = 1`, `D = 0`, so `C / √D = 0 < 1 = Q(law (∑ X), 1)` for every `C`
(while `ProbabilityMeasure.concentration_le_one` provides the separate `≤ 1` bound). -/
theorem zero_dispersion_lt_concentration (C : ℝ) :
    let P : Measure Unit := Measure.dirac ()
    let X : Fin 1 → Unit → ℝ := fun _ _ ↦ 0
    ∑ j ∈ (Finset.univ : Finset (Fin 1)),
        (1 - (P.map (X j)).toProbabilityMeasure.concentration 1) = 0 ∧
      C / Real.sqrt (∑ j ∈ (Finset.univ : Finset (Fin 1)),
        (1 - (P.map (X j)).toProbabilityMeasure.concentration 1)) <
        (P.map (fun ω ↦ ∑ j ∈ (Finset.univ : Finset (Fin 1)),
          X j ω)).toProbabilityMeasure.concentration 1 := by
  intro P X
  have hdirac : (Measure.dirac (0 : ℝ)).toProbabilityMeasure = diracProba 0 :=
    ProbabilityMeasure.toMeasure_injective <| Measure.ext fun s hs ↦ by
      simp [Measure.dirac_apply' _ hs, diracProba_toMeasure_apply' _ hs]
  simp [P, X, hdirac, ProbabilityMeasure.concentration_diracProba_of_pos 0 zero_lt_one]

/-- Sharpness of independence in `kolmogorov_rogozin`: without `iIndepFun`, no constant `C` can
bound `Q(law (∑ j ∈ s, X j), δ)` by `C / √D` — taking `n` identical copies of a fair `{0, 1}`
Bernoulli random variable at radius `δ = 1 / 2` gives `D = n / 2` while the sum still has
concentration at least `1 / 2`. -/
theorem exists_div_sqrt_lt_concentration (C : ℝ) :
    ∃ (n : ℕ) (P : Measure Bool) (_ : IsProbabilityMeasure P) (X : Fin n → Bool → ℝ),
      (∀ j ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X j) P) ∧
      0 < ∑ j ∈ (Finset.univ : Finset (Fin n)),
        (1 - (P.map (X j)).toProbabilityMeasure.concentration (1 / 2)) ∧
      C / Real.sqrt (∑ j ∈ (Finset.univ : Finset (Fin n)),
        (1 - (P.map (X j)).toProbabilityMeasure.concentration (1 / 2))) <
        (P.map (fun ω ↦ ∑ j ∈ (Finset.univ : Finset (Fin n)),
          X j ω)).toProbabilityMeasure.concentration (1 / 2) := by
  let n : ℕ := Nat.floor (8 * C ^ 2) + 1
  let P : Measure Bool := bernoulliMeasure true false unitInterval.half
  let X : Fin n → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hlaw (j : Fin n) : P.map (X j) = bernoulliMeasure (1 : ℝ) 0 unitInterval.half := by
    simp [P, X, map_bernoulliMeasure]
  have hD : ∑ j ∈ (Finset.univ : Finset (Fin n)),
      (1 - (P.map (X j)).toProbabilityMeasure.concentration (1 / 2)) = (n : ℝ) / 2 := by
    simp only [hlaw, concentration_bernoulliMeasure_half]
    simp
    ring
  have hQ_ge : (1 / 2 : ℝ) ≤ (P.map
      (fun ω ↦ ∑ j ∈ (Finset.univ : Finset (Fin n)), X j ω)).toProbabilityMeasure.concentration
        (1 / 2) := by
    refine le_trans ?_ (ProbabilityMeasure.measureReal_Ioo_le_concentration _ 0 (1 / 2))
    simp only [Measure.coe_toProbabilityMeasure, Measure.real,
      Measure.map_apply Measurable.of_discrete measurableSet_Ioo]
    have hsub : ({false} : Set Bool) ⊆ (fun ω ↦ ∑ j ∈ (Finset.univ : Finset (Fin n)), X j ω) ⁻¹'
        Ioo ((0 : ℝ) - 1 / 2) (0 + 1 / 2) := fun b hb ↦ by simp [Set.mem_singleton_iff.1 hb, X]
    exact le_trans
      (by rw [show P {false} = 2⁻¹ from Bool.bernoulliMeasure_half_singleton false]; simp)
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
  refine ⟨n, P, inferInstance, X, fun _ _ ↦ Measurable.of_discrete.aemeasurable,
    by rw [hD]; positivity, ?_⟩
  rw [hD]
  have hlt : 8 * C ^ 2 < (n : ℝ) := by push_cast [n]; exact Nat.lt_floor_add_one (8 * C ^ 2)
  have hsq : C < (1 / 2) * Real.sqrt ((n : ℝ) / 2) := by
    rcases le_or_gt C 0 with hC | hC
    · exact hC.trans_lt (by positivity)
    · rw [← Real.sqrt_sq hC.le, show (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) / 2) =
        Real.sqrt ((n : ℝ) / 8) by
          rw [show (n : ℝ) / 8 = (1 / 2) ^ 2 * ((n : ℝ) / 2) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (sq_nonneg C) (by linarith)
  exact ((div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))).2 hsq).trans_le hQ_ge

end TauCeti.Examples.KolmogorovRogozin
