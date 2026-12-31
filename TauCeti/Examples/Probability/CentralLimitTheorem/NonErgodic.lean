/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.CentralLimitTheorem.BillingsleyIbragimov
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Examples.Probability.Process.SkorokhodSpace.MartingaleArray
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Bernoulli.Uniform
import TauCeti.Probability.Process.Filtration.Measurable
import TauCeti.Probability.Process.Filtration.Natural

/-!
# Ergodicity is needed in the Billingsley–Ibragimov theorem

The Billingsley–Ibragimov theorem,
`TauCeti.MeasureTheory.tendstoInDistribution_inv_sqrt_mul_sum_of_ergodic`, says that if a
martingale difference sequence `X 0, X 1, …` with `X 0` square integrable is stationary and
ergodic, in the sense that the shift of `ℕ → ℝ` is ergodic for the law of `(X j)ⱼ`, then the
normalized sums `n^(-1/2) (X 0 + ⋯ + X (n - 1))` converge in law to `N(0, E[(X 0)²])`. This file
shows that ergodicity cannot be weakened to stationarity.

Let `ξ 0` take the values `1` and `2`, both with positive probability, and let `ξ 1, ξ 2, …` be
identically distributed centred signs, all independent. The sequence `X j = ξ 0 * ξ (j + 1)` is a
stationary sequence of bounded martingale differences for the natural filtration
`σ(ξ 0, …, ξ j)` of `ξ`. Its normalized sums are `ξ 0` times the normalized sums of the independent
signs, whose characteristic functions converge to those of the mixture of `N(0, 1)` and `N(0, 4)`
with the weights `P(ξ 0 = 1)` and `P(ξ 0 = 2)`, a law which is not Gaussian. So the normalized sums
converge in law to no centred Gaussian law, and by the Billingsley–Ibragimov theorem the shift is
not ergodic for the law of `X`. With `P(ξ 0 = 1) = 1/2`, the second moment `E[(X 0)²]` is `5/2`.

## Main results

* `TauCeti.Examples.NonErgodic.condExp_mul_succ_ae_eq_zero`: the terms `ξ 0 * ξ (j + 1)` have
  conditional expectation zero for the natural filtration of `ξ`, so they are martingale
  differences when `ξ 0` is integrable.
* `TauCeti.Examples.NonErgodic.measurePreserving_shift_pathLaw_mul_succ`: the sequence
  `ξ 0 * ξ (j + 1)` is stationary when `ξ` is independent and `ξ 1, ξ 2, …` are identically
  distributed.
* `TauCeti.Examples.NonErgodic.not_ergodic_shift_pathLaw_mul_succ`: for a random scale `ξ 0` with
  values `1` and `2` and independent centred signs `ξ (j + 1)`, the shift is not ergodic for the
  law of `ξ 0 * ξ (j + 1)`.
* `TauCeti.Examples.NonErgodic.exists_measurePreserving_shift_not_tendstoInDistribution`:
  ergodicity cannot be dropped from the Billingsley–Ibragimov theorem, even for a stationary
  sequence of bounded martingale differences.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press, 2019,
  Theorem 8.3.1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti.MeasureTheory TauCeti.Probability
open TauCeti.Examples.SkorokhodMartingaleArray (not_tendstoInDistribution_mul_inv_sqrt_mul_sum)
open scoped NNReal ENNReal unitInterval

namespace TauCeti.Examples.NonErgodic

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}

/-! ### A stationary martingale difference sequence -/

/-- The terms `ξ 0 * ξ (j + 1)` are adapted to the natural filtration `σ(ξ 0, …, ξ j)` of `ξ`,
shifted by one. -/
theorem stronglyMeasurable_mul_succ (hm : ∀ j, StronglyMeasurable (ξ j)) (j : ℕ) :
    StronglyMeasurable[Filtration.natural ξ hm (j + 1)] fun ω ↦ ξ 0 ω * ξ (j + 1) ω :=
  ((Filtration.stronglyAdapted_natural hm 0).mono
    ((Filtration.natural ξ hm).mono (j + 1).zero_le)).mul
    (Filtration.stronglyAdapted_natural hm (j + 1))

/-- **The terms `ξ 0 * ξ (j + 1)` are conditionally centred**: their conditional expectation given
`σ(ξ 0, …, ξ j)` is zero, for an independent sequence `ξ` whose terms `ξ 1, ξ 2, …` are integrable
and centred. When `ξ 0` is integrable, so are the products, and they are martingale differences for
the natural filtration of `ξ`. When a product is not integrable, the statement holds only because
Mathlib defines the conditional expectation of a non-integrable function to be zero. -/
theorem condExp_mul_succ_ae_eq_zero (hm : ∀ j, StronglyMeasurable (ξ j)) (hind : iIndepFun ξ μ)
    (hint : ∀ j, Integrable (ξ (j + 1)) μ) (hmean : ∀ j, ∫ ω, ξ (j + 1) ω ∂μ = 0) (j : ℕ) :
    μ[fun ω ↦ ξ 0 ω * ξ (j + 1) ω | Filtration.natural ξ hm j] =ᵐ[μ] 0 := by
  by_cases hprod : Integrable (fun ω ↦ ξ 0 ω * ξ (j + 1) ω) μ
  · -- Pull out the `σ(ξ 0, …, ξ j)`-measurable factor `ξ 0`; the other factor is independent of
    -- `σ(ξ 0, …, ξ j)`, so its conditional expectation is its mean `0`.
    have hsucc : μ[ξ (j + 1) | Filtration.natural ξ hm j] =ᵐ[μ] 0 := by
      rw [Filtration.natural_eq_naturalOfMeasurable]
      refine (hind.condExp_comp_naturalOfMeasurable_ae_eq_of_lt (φ := id)
        (fun i ↦ (hm i).measurable) j.lt_succ_self aestronglyMeasurable_id).trans ?_
      exact .of_forall fun _ ↦ hmean j
    exact condExp_smul_eq_zero_of_condExp_eq_zero
      ((Filtration.stronglyAdapted_natural hm 0).mono
        ((Filtration.natural ξ hm).mono j.zero_le)).aestronglyMeasurable hprod (hint j) hsucc
  · rw [condExp_of_not_integrable hprod]

/-- Skip the index `1`: the injective map `0, 1, 2, … ↦ 0, 2, 3, …`. -/
private def skipOne : ℕ → ℕ
  | 0 => 0
  | i + 1 => i + 2

private lemma skipOne_injective : skipOne.Injective := by
  rintro (_ | a) (_ | b) h <;> simp_all [skipOne]

/-- **The sequence `ξ 0 * ξ (j + 1)` is stationary**: the shift of path space preserves its law,
when `ξ` is independent and `ξ 1, ξ 2, …` are identically distributed. The law of `ξ 0` does not
matter. -/
theorem measurePreserving_shift_pathLaw_mul_succ (hm : ∀ j, AEMeasurable (ξ j) μ)
    (hind : iIndepFun ξ μ) (hid : ∀ j, IdentDistrib (ξ (j + 1)) (ξ 1) μ μ) :
    MeasurePreserving (shift ℝ) (pathLaw μ fun j ω ↦ ξ 0 ω * ξ (j + 1) ω)
      (pathLaw μ fun j ω ↦ ξ 0 ω * ξ (j + 1) ω) := by
  refine ⟨measurable_shift, ?_⟩
  -- The sequences `ξ` and `ξ 0, ξ 2, ξ 3, …` have the same law, a product law.
  have hlaw : μ.map (fun ω i ↦ ξ (skipOne i) ω) = μ.map (fun ω i ↦ ξ i ω) := by
    rw [(hind.precomp skipOne_injective).map_fun_eq_infinitePi_map₀' (fun i ↦ hm (skipOne i)),
      hind.map_fun_eq_infinitePi_map₀' hm]
    congr 1
    funext i
    rcases i with _ | i
    · rfl
    · exact (hid (i + 1)).map_eq.trans (hid i).map_eq.symm
  -- Both the law of `ξ 0 * ξ (j + 1)` and its shift are images of these laws under one map.
  have hF : Measurable fun (y : ℕ → ℝ) (j : ℕ) ↦ y 0 * y (j + 1) := by fun_prop
  have hX : AEMeasurable (fun ω (j : ℕ) ↦ ξ 0 ω * ξ (j + 1) ω) μ :=
    aemeasurable_pi_iff.2 fun j ↦ (hm 0).mul (hm (j + 1))
  rw [pathLaw_def, AEMeasurable.map_map_of_aemeasurable measurable_shift.aemeasurable hX]
  calc μ.map (shift ℝ ∘ fun ω j ↦ ξ 0 ω * ξ (j + 1) ω)
      = (μ.map fun ω i ↦ ξ (skipOne i) ω).map fun y j ↦ y 0 * y (j + 1) := by
        rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable
          (aemeasurable_pi_iff.2 fun i ↦ hm (skipOne i))]
        refine congrArg (μ.map ·) (funext₂ fun ω j ↦ ?_)
        simp [skipOne]
    _ = μ.map fun ω j ↦ ξ 0 ω * ξ (j + 1) ω := by
        rw [hlaw, AEMeasurable.map_map_of_aemeasurable hF.aemeasurable (aemeasurable_pi_iff.2 hm)]
        rfl

/-! ### The random scale `ξ 0` -/

section RandomScale

variable (hm : ∀ j, StronglyMeasurable (ξ j)) (hind : iIndepFun ξ μ)
  (h0 : ∀ ω, ξ 0 ω = 1 ∨ ξ 0 ω = 2) (hsign : ∀ j ω, |ξ (j + 1) ω| = 1)
  (hid : ∀ j, IdentDistrib (ξ (j + 1)) (ξ 1) μ μ) (hmean : ∫ ω, ξ 1 ω ∂μ = 0)

include hsign in
/-- The terms `ξ 0 * ξ (j + 1)` with `ξ (j + 1) = ±1` are bounded by `2` when `ξ 0` takes only the
values `1` and `2`. -/
private lemma abs_mul_succ_le (h0 : ∀ ω, ξ 0 ω = 1 ∨ ξ 0 ω = 2) (j : ℕ) (ω : Ω) :
    |ξ 0 ω * ξ (j + 1) ω| ≤ 2 := by
  rw [abs_mul, hsign, mul_one]
  rcases h0 ω with h | h <;> norm_num [h]

include hm hind h0 hsign hid hmean in
/-- **The shift is not ergodic for the law of `ξ 0 * ξ (j + 1)`** when the random scale `ξ 0`
takes the values `1` and `2`, both with positive probability, and is independent of the
identically distributed centred signs `ξ 1, ξ 2, …`. Otherwise the Billingsley–Ibragimov theorem
would make the normalized sums asymptotically Gaussian. -/
theorem not_ergodic_shift_pathLaw_mul_succ (h1 : μ {ω | ξ 0 ω = 1} ≠ 0)
    (h2 : μ {ω | ξ 0 ω = 2} ≠ 0) :
    ¬ Ergodic (shift ℝ) (pathLaw μ fun j ω ↦ ξ 0 ω * ξ (j + 1) ω) := by
  intro herg
  have := hind.isProbabilityMeasure
  have hL2 : MemLp (fun ω ↦ ξ 0 ω * ξ 1 ω) 2 μ :=
    .of_bound (stronglyMeasurable_mul_succ hm 0 |>.mono
      ((Filtration.natural ξ hm).le 1)).aestronglyMeasurable 2
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (abs_mul_succ_le hsign h0 0 ω))
  have hint (j : ℕ) : Integrable (ξ (j + 1)) μ :=
    .of_bound (hm (j + 1)).aestronglyMeasurable 1 (.of_forall fun ω ↦ (hsign j ω).le)
  have h := tendstoInDistribution_inv_sqrt_mul_sum_of_ergodic (stronglyMeasurable_mul_succ hm)
    hL2 (condExp_mul_succ_ae_eq_zero hm hind hint fun j ↦ (hid j).integral_eq.trans hmean) herg
    (HasLaw.id (μ := gaussianReal 0 (∫ ω, (ξ 0 ω * ξ 1 ω) ^ 2 ∂μ).toNNReal))
  refine not_tendstoInDistribution_mul_inv_sqrt_mul_sum hm hind h0 hsign hid hmean h1 h2 _
    (h.congr (fun n ↦ .of_forall fun ω ↦ ?_) .rfl)
  rw [← mul_sum]
  ring

end RandomScale

/-! ### A concrete random scale -/

/-- The thresholds which turn uniform variables into the random scale `ξ 0` and the signs
`ξ (j + 1)`: `x ↦ 1` below `1/2`, and `x ↦ 2` (for `j = 0`) or `x ↦ -1` (for `j ≥ 1`) above. -/
private noncomputable def scaleOrSign (j : ℕ) (x : ℝ) : ℝ :=
  if x < 1 / 2 then 1 else if j = 0 then 2 else -1

private lemma measurable_scaleOrSign (j : ℕ) : Measurable (scaleOrSign j) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma hasLaw_scaleOrSign {U : Ω → ℝ} (j : ℕ)
    (hU : HasLaw U (volume.restrict (Set.Icc 0 1)) μ) :
    HasLaw (scaleOrSign j ∘ U)
      Ber(1, if j = 0 then 2 else -1, ⟨1 / 2, by norm_num, by norm_num⟩) μ :=
  HasLaw.comp ⟨(measurable_scaleOrSign j).aemeasurable,
    map_volume_restrict_Icc_ite_lt_eq_bernoulliMeasure (1 : ℝ) (if j = 0 then 2 else -1)
      ⟨1 / 2, by norm_num, by norm_num⟩⟩ hU

/-- **Ergodicity cannot be dropped from the Billingsley–Ibragimov theorem.** There is a stationary
sequence `X 0, X 1, …` of bounded martingale differences for a filtration `ℱ`, with
`E[(X 0)²] = 5/2`, whose normalized sums `n^(-1/2) (X 0 + ⋯ + X (n - 1))` converge in law to no
centred Gaussian law, in particular not to `N(0, 5/2)`. The shift is measure preserving but not
ergodic for its law. -/
theorem exists_measurePreserving_shift_not_tendstoInDistribution :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ),
      (∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) ∧ (∀ j ω, |X j ω| ≤ 2) ∧
      (∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) ∧ MeasurePreserving (shift ℝ) (pathLaw μ X) (pathLaw μ X) ∧
      ¬ Ergodic (shift ℝ) (pathLaw μ X) ∧ ∫ ω, X 0 ω ^ 2 ∂μ = 5 / 2 ∧
      ∀ σ2 : ℝ≥0, ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ * ∑ j ∈ range n, X j ω) atTop
        id (fun _ ↦ μ) (gaussianReal 0 σ2) := by
  obtain ⟨Ω, _, μ, U, hU, hUlaw, hUind, _⟩ := exists_iid ℕ (volume.restrict (Set.Icc (0 : ℝ) 1))
  set ξ : ℕ → Ω → ℝ := fun j ↦ scaleOrSign j ∘ U j with hξ
  have hm (j : ℕ) : StronglyMeasurable (ξ j) :=
    ((measurable_scaleOrSign j).comp (hU j)).stronglyMeasurable
  have hind : iIndepFun ξ μ := hUind.comp scaleOrSign measurable_scaleOrSign
  have h0 (ω : Ω) : ξ 0 ω = 1 ∨ ξ 0 ω = 2 := by
    simp only [hξ, Function.comp_apply, scaleOrSign]
    split_ifs <;> simp
  have hsign (j : ℕ) (ω : Ω) : |ξ (j + 1) ω| = 1 := by
    simp only [hξ, Function.comp_apply, scaleOrSign, Nat.add_one_ne_zero, ite_false]
    split_ifs <;> simp
  have hlaw (j : ℕ) : HasLaw (ξ (j + 1)) Ber(1, -1, ⟨1 / 2, by norm_num, by norm_num⟩) μ := by
    simpa using hasLaw_scaleOrSign (j + 1) (hUlaw (j + 1))
  have hlaw0 : HasLaw (ξ 0) Ber(1, 2, ⟨1 / 2, by norm_num, by norm_num⟩) μ := by
    simpa using hasLaw_scaleOrSign 0 (hUlaw 0)
  have hid (j : ℕ) : IdentDistrib (ξ (j + 1)) (ξ 1) μ μ := (hlaw j).identDistrib (hlaw 0)
  have hmean : ∫ ω, ξ 1 ω ∂μ = 0 := by
    rw [(hlaw 0).integral_eq, integral_bernoulliMeasure]
    norm_num
  have hval (a : ℝ) : μ {ω | ξ 0 ω = a} = Ber(1, 2, ⟨1 / 2, by norm_num, by norm_num⟩) {a} :=
    hlaw0.measure_eq (p := (· = a)) (measurableSet_singleton a)
  have h1 : μ {ω | ξ 0 ω = 1} ≠ 0 := by
    rw [hval, bernoulliMeasure_apply_singleton_left _ (by norm_num)]
    simp
  have h2 : μ {ω | ξ 0 ω = 2} ≠ 0 := by
    rw [hval, bernoulliMeasure_apply_singleton_right _ (by norm_num)]
    norm_num [← NNReal.coe_eq_zero]
  have hint (j : ℕ) : Integrable (ξ (j + 1)) μ :=
    .of_bound (hm (j + 1)).aestronglyMeasurable 1 (.of_forall fun ω ↦ (hsign j ω).le)
  -- The second moment of `ξ 0 * ξ 1` is that of `ξ 0`, which is `(1 + 4) / 2`.
  have hsq : ∫ ω, (ξ 0 ω * ξ 1 ω) ^ 2 ∂μ = 5 / 2 := by
    have h (ω : Ω) : (ξ 0 ω * ξ 1 ω) ^ 2 = ξ 0 ω ^ 2 := by
      rw [mul_pow, ← sq_abs (ξ 1 ω), hsign 0 ω, one_pow, mul_one]
    simp_rw [h]
    rw [← Function.comp_def (fun x : ℝ ↦ x ^ 2) (ξ 0),
      hlaw0.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop), integral_bernoulliMeasure]
    norm_num
  exact ⟨Ω, inferInstance, μ, inferInstance, Filtration.natural ξ hm,
    fun j ω ↦ ξ 0 ω * ξ (j + 1) ω, stronglyMeasurable_mul_succ hm,
    fun j ω ↦ abs_mul_succ_le hsign h0 j ω,
    condExp_mul_succ_ae_eq_zero hm hind hint fun j ↦ (hid j).integral_eq.trans hmean,
    measurePreserving_shift_pathLaw_mul_succ (fun j ↦ (hm j).aemeasurable) hind hid,
    not_ergodic_shift_pathLaw_mul_succ hm hind h0 hsign hid hmean h1 h2, hsq,
    fun σ2 h ↦ not_tendstoInDistribution_mul_inv_sqrt_mul_sum hm hind h0 hsign hid hmean h1 h2 σ2
      (h.congr (fun n ↦ .of_forall fun ω ↦ by rw [← mul_sum]; ring) .rfl)⟩

end TauCeti.Examples.NonErgodic
