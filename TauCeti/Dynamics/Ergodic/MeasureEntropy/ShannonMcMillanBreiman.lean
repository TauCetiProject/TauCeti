/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Information
public import TauCeti.InformationTheory.CondExpPartitionEntropy.Information
public import TauCeti.Probability.Ergodic.Maker
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Ergodic.InvariantSigma

/-!
# The Shannon–McMillan–Breiman theorem

Let `T` be a measure-preserving map of a probability space and `a : X → ι` a measurable label with
finitely many values, the label of a finite partition `P`. Write `Pⁿ(x)` for the atom of the
length-`n` itinerary `TauCeti.iteratedPartitionLabel T a n` containing `x`. The
Shannon–McMillan–Breiman theorem says that `-log μ(Pⁿ(x)) / n` converges almost everywhere to a
nonnegative integrable function `g_P`, almost everywhere invariant under `T`, with
`∫ g_P dμ = h_μ(T, P)` (`TauCeti.ae_tendsto_neg_log_measureReal_div_informationRate`). For ergodic
`T` the limit is the constant `h_μ(T, P)`
(`TauCeti.ae_tendsto_neg_log_measureReal_div_partitionEntropyRate`).

The limit is `TauCeti.informationRate μ T a`, the conditional expectation given the
`T`-invariant σ-algebra of the conditional information of `a` given its whole future
`⨆ n, TauCeti.futureMeasurableSpace T a n`.

The proof is the martingale argument. The information `-log μ(Pⁿ(x))` telescopes almost everywhere
into the sum over `k < n` of the conditional informations of `a` given the next `n - 1 - k` steps,
evaluated at `T^[k] x` (`TauCeti.ae_atomInformation_iteratedPartitionLabel_eq_sum`). By Lévy's
upward theorem these conditional informations converge almost everywhere to the conditional
information given the whole future (`TauCeti.ae_tendsto_toReal_condInformation_iSup`), and their
supremum is an integrable dominating function (`TauCeti.integrable_toReal_iSup_condInformation`,
`TauCeti.ae_norm_toReal_condInformation_le_iSup`), so Maker's ergodic
theorem (`MeasureTheory.MeasurePreserving.ae_tendsto_inv_smul_sum_comp_iterate_condExp`) gives the
convergence. The integral of the limit is the conditional entropy given the future
(`TauCeti.integral_toReal_condInformation`), which is the entropy rate by the future formula
(`TauCeti.toReal_partitionEntropyRate_eq_condExpPartitionEntropy_future`).

Atoms of measure zero lie in a null set, so the totalized value `log 0 = 0` of the real logarithm
does not affect the statement.

## Main definitions

* `TauCeti.informationRate μ T a`: the limit function `g_P` of the theorem.

## Main results

* `TauCeti.ae_tendsto_neg_log_measureReal_div_informationRate`: the Shannon–McMillan–Breiman
  theorem for a finite partition.
* `TauCeti.integrable_informationRate`, `TauCeti.informationRate_nonneg`,
  `TauCeti.informationRate_comp`, `TauCeti.integral_informationRate`: the limit is integrable,
  almost everywhere nonnegative, invariant under `T`, and integrates to the entropy rate.
* `TauCeti.informationRate_ae_eq_partitionEntropyRate`: for ergodic `T`, the limit is almost
  everywhere the constant `h_μ(T, P)`.
* `TauCeti.ae_tendsto_neg_log_measureReal_div_partitionEntropyRate`: the ergodic form, with the
  constant limit `h_μ(T, P)`.
* `TauCeti.tendsto_eLpNorm_neg_log_measureReal_div_sub_informationRate`,
  `TauCeti.tendsto_eLpNorm_neg_log_measureReal_div_sub_partitionEntropyRate`: the convergence
  also holds in `L¹`.
* `TauCeti.ae_eventually_measure_iteratedPartitionLabel_le_exp`: for ergodic `T`, almost every
  atom of `Pⁿ` eventually has measure at most `exp (-(h_μ(T, P) - γ) n)`, by
  `TauCeti.eventually_measure_le_exp_of_tendsto`.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), Theorem 4.3,
  pp. 109–110, with natural logarithms.
-/

public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {mX : MeasurableSpace X} {μ : Measure X}

section SMB

variable [MeasurableSpace ι] {T : X → X} {a : X → ι}

variable (μ T a) in
/-- The limit function of the Shannon–McMillan–Breiman theorem for the label `a` under `T`: the
conditional expectation, given the `T`-invariant σ-algebra, of the conditional information of `a`
given its whole future `⨆ n, futureMeasurableSpace T a n`. -/
noncomputable def informationRate : X → ℝ :=
  μ[fun x ↦ (condInformation μ (⨆ n, futureMeasurableSpace T a n) a x).toReal |
    MeasurableSpace.invariants T]

variable (μ T a) in
theorem informationRate_def :
    informationRate μ T a =
      μ[fun x ↦ (condInformation μ (⨆ n, futureMeasurableSpace T a n) a x).toReal |
        MeasurableSpace.invariants T] :=
  (rfl)

/-- The limit function is measurable for the `T`-invariant σ-algebra. -/
theorem stronglyMeasurable_informationRate :
    StronglyMeasurable[MeasurableSpace.invariants T] (informationRate μ T a) :=
  stronglyMeasurable_condExp

/-- The limit function is invariant under `T`. -/
theorem informationRate_comp : informationRate μ T a ∘ T = informationRate μ T a :=
  MeasurableSpace.comp_eq_of_measurable_invariants stronglyMeasurable_informationRate.measurable

/-- The limit function is invariant under `T`, pointwise. -/
@[simp]
theorem informationRate_comp_apply (x : X) :
    informationRate μ T a (T x) = informationRate μ T a x :=
  congrFun informationRate_comp x

/-- The limit function is integrable. -/
theorem integrable_informationRate : Integrable (informationRate μ T a) μ :=
  integrable_condExp

/-- The limit function is almost everywhere nonnegative. -/
theorem informationRate_nonneg : 0 ≤ᵐ[μ] informationRate μ T a :=
  condExp_nonneg (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)

/-- The limit function integrates to the entropy rate: `∫ g_P dμ = h_μ(T, P)`. -/
theorem integral_informationRate [Finite ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (ha : Measurable a) :
    ∫ x, informationRate μ T a x ∂μ = (partitionEntropyRate μ T a).toReal := by
  have := Fintype.ofFinite ι
  rw [informationRate_def, integral_condExp (MeasurableSpace.invariants_le T),
    integral_toReal_condInformation (iSup_le (futureMeasurableSpace_le hT.measurable ha))
      fun i ↦ ha (measurableSet_singleton i),
    toReal_partitionEntropyRate_eq_condExpPartitionEntropy_future hT ha,
    iSup_futureMeasurableSpace]

/-- Almost everywhere, `-log μ(Pⁿ(x)) / n` is for every `n` the average along the orbit of `x` of
the conditional informations of `a` given the next `n - 1 - k` steps, `k < n`. -/
private theorem ae_neg_log_measureReal_div_eq_inv_smul_sum [Finite ι] [MeasurableSingletonClass ι]
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (ha : Measurable a) :
    ∀ᵐ x ∂μ, ∀ n : ℕ,
      -log (μ.real (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) / n =
        (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
          (condInformation μ (futureMeasurableSpace T a (n - 1 - k)) a (T^[k] x)).toReal := by
  have htel : ∀ᵐ x ∂μ, ∀ n, atomInformation (μ (iteratedPartitionLabel T a n ⁻¹'
      {iteratedPartitionLabel T a n x})) = ∑ k ∈ Finset.range n,
        condInformation μ (futureMeasurableSpace T a (n - 1 - k)) a (T^[k] x) :=
    ae_all_iff.2 (ae_atomInformation_iteratedPartitionLabel_eq_sum hT ha)
  have hpos : ∀ᵐ x ∂μ, ∀ n,
      μ.real (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}) ≠ 0 :=
    ae_all_iff.2 fun n ↦ ae_measureReal_preimage_ne_zero
  filter_upwards [htel, hpos] with x htel hpos n
  have hne : atomInformation (μ (iteratedPartitionLabel T a n ⁻¹'
      {iteratedPartitionLabel T a n x})) ≠ ∞ := by
    rw [Ne, atomInformation_eq_top_iff]
    exact fun h ↦ hpos n (by simp [Measure.real, h])
  rw [htel n] at hne
  rw [smul_eq_mul, inv_mul_eq_div, ← toReal_atomInformation_measure, htel n,
    ENNReal.toReal_sum (ENNReal.sum_ne_top.1 hne)]

/-- **The Shannon–McMillan–Breiman theorem.** For a measure-preserving map `T` of a probability
space and a measurable label `a` with finitely many values, `-log μ(Pⁿ(x)) / n` converges almost
everywhere to `TauCeti.informationRate μ T a x`, where `Pⁿ(x)` is the atom of the length-`n`
itinerary containing `x`. The limit is integrable, almost everywhere nonnegative, invariant under
`T` and integrates to `h_μ(T, P)` (`TauCeti.integrable_informationRate`,
`TauCeti.informationRate_nonneg`, `TauCeti.informationRate_comp`,
`TauCeti.integral_informationRate`). -/
theorem ae_tendsto_neg_log_measureReal_div_informationRate [Finite ι] [MeasurableSingletonClass ι]
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (ha : Measurable a) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
        -log (μ.real (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) / n)
      atTop (𝓝 (informationRate μ T a x)) := by
  have ha' : ∀ i, MeasurableSet (a ⁻¹' {i}) := fun i ↦ ha (measurableSet_singleton i)
  set ℱ := futureFiltration hT.measurable ha
  have hℱ (n : ℕ) : ℱ n = futureMeasurableSpace T a n := futureFiltration_apply _ _ n
  have hsup : (⨆ n, ℱ n) = ⨆ n, futureMeasurableSpace T a n := iSup_congr hℱ
  have hg (n : ℕ) : AEStronglyMeasurable (fun x ↦ (condInformation μ (ℱ n) a x).toReal) μ :=
    (measurable_condInformation (ℱ.le n) ha').ennreal_toReal.aestronglyMeasurable
  have hS := (lintegral_iSup_condInformation_lt_top ha' ℱ (μ := μ)).ne
  have hgG (n : ℕ) : ∀ᵐ x ∂μ, ‖(condInformation μ (ℱ n) a x).toReal‖ ≤
      (⨆ n, condInformation μ (ℱ n) a x).toReal :=
    (ae_norm_toReal_condInformation_le_iSup ℱ ha' hS).mono fun _ hx ↦ hx n
  filter_upwards [hT.ae_tendsto_inv_smul_sum_comp_iterate_condExp hg
      (integrable_toReal_iSup_condInformation ℱ ha' hS) hgG
      (ae_tendsto_toReal_condInformation_iSup ℱ ha'),
    ae_neg_log_measureReal_div_eq_inv_smul_sum hT ha] with x hx hid
  rw [hsup] at hx
  refine hx.congr fun n ↦ ?_
  simp only [hℱ]
  exact (hid n).symm

/-- **The Shannon–McMillan–Breiman theorem in `L¹`.** For a measure-preserving map `T` of a
probability space and a measurable label `a` with finitely many values, `-log μ(Pⁿ(x)) / n`
converges in `L¹` to `TauCeti.informationRate μ T a`. -/
theorem tendsto_eLpNorm_neg_log_measureReal_div_sub_informationRate [Finite ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (ha : Measurable a) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦
        -log (μ.real (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) / n -
          informationRate μ T a x) 1 μ) atTop (𝓝 0) := by
  have ha' : ∀ i, MeasurableSet (a ⁻¹' {i}) := fun i ↦ ha (measurableSet_singleton i)
  set ℱ := futureFiltration hT.measurable ha
  have hℱ (n : ℕ) : ℱ n = futureMeasurableSpace T a n := futureFiltration_apply _ _ n
  have hsup : (⨆ n, ℱ n) = ⨆ n, futureMeasurableSpace T a n := iSup_congr hℱ
  have hgf : Tendsto (fun n ↦ eLpNorm ((fun x ↦ (condInformation μ (ℱ n) a x).toReal) -
      fun x ↦ (condInformation μ (⨆ n, ℱ n) a x).toReal) 1 μ) atTop (𝓝 0) := by
    refine (tendsto_lintegral_enorm_toReal_condInformation_sub (μ := μ) ℱ ha').congr fun n ↦ ?_
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((integrable_toReal_condInformation (ℱ.le n) ha').sub
        (integrable_toReal_condInformation (iSup_le ℱ.le) ha')).aestronglyMeasurable]
    rfl
  have key := hT.tendsto_eLpNorm_inv_smul_sum_comp_iterate_sub_condExp le_rfl ENNReal.one_ne_top
    (fun n ↦ memLp_one_iff_integrable.2 (integrable_toReal_condInformation (ℱ.le n) ha'))
    (memLp_one_iff_integrable.2 (integrable_toReal_condInformation (iSup_le ℱ.le) ha')) hgf
  rw [hsup, ← informationRate_def] at key
  refine key.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [ae_neg_log_measureReal_div_eq_inv_smul_sum hT ha] with x hid
  simp only [Pi.sub_apply, hℱ, hid n]

/-- For an ergodic `T`, the limit function is almost everywhere the constant entropy rate
`h_μ(T, P)`. -/
theorem informationRate_ae_eq_partitionEntropyRate [Finite ι] [MeasurableSingletonClass ι]
    [IsProbabilityMeasure μ] (hT : Ergodic T μ) (ha : Measurable a) :
    informationRate μ T a =ᵐ[μ] fun _ ↦ (partitionEntropyRate μ T a).toReal := by
  have hint : ∫ x, (condInformation μ (⨆ n, futureMeasurableSpace T a n) a x).toReal ∂μ =
      (partitionEntropyRate μ T a).toReal := by
    rw [← integral_informationRate hT.toMeasurePreserving ha, informationRate_def,
      integral_condExp (MeasurableSpace.invariants_le T)]
  rw [informationRate_def, ← hint]
  exact hT.toPreErgodic.condExp_invariants_ae_eq_integral _

/-- **The Shannon–McMillan–Breiman theorem, ergodic form.** For an ergodic measure-preserving map
`T` of a probability space and a measurable label `a` with finitely many values,
`-log μ(Pⁿ(x)) / n` converges almost everywhere to the entropy rate `h_μ(T, P)`. -/
theorem ae_tendsto_neg_log_measureReal_div_partitionEntropyRate [Finite ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] (hT : Ergodic T μ) (ha : Measurable a) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
        -log (μ.real (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) / n)
      atTop (𝓝 (partitionEntropyRate μ T a).toReal) := by
  filter_upwards [ae_tendsto_neg_log_measureReal_div_informationRate hT.toMeasurePreserving ha,
    informationRate_ae_eq_partitionEntropyRate hT ha] with x hx hc
  rwa [hc] at hx

/-- **The Shannon–McMillan–Breiman theorem in `L¹`, ergodic form.** For an ergodic
measure-preserving map `T` of a probability space and a measurable label `a` with finitely many
values, `-log μ(Pⁿ(x)) / n` converges in `L¹` to the entropy rate `h_μ(T, P)`. -/
theorem tendsto_eLpNorm_neg_log_measureReal_div_sub_partitionEntropyRate [Finite ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] (hT : Ergodic T μ) (ha : Measurable a) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦
        -log (μ.real (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) / n -
          (partitionEntropyRate μ T a).toReal) 1 μ) atTop (𝓝 0) := by
  refine (tendsto_eLpNorm_neg_log_measureReal_div_sub_informationRate hT.toMeasurePreserving
    ha).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [informationRate_ae_eq_partitionEntropyRate hT ha] with x hx
  rw [hx]

/-- If `-log μ(s n) / n` tends to a limit greater than `c`, then `μ (s n) ≤ exp (-c n)` for all
large `n`. -/
theorem eventually_measure_le_exp_of_tendsto [IsFiniteMeasure μ] {s : ℕ → Set X} {c g : ℝ}
    (h : Tendsto (fun n : ℕ ↦ -log (μ.real (s n)) / n) atTop (𝓝 g)) (hc : c < g) :
    ∀ᶠ n : ℕ in atTop, μ (s n) ≤ ENNReal.ofReal (exp (-(c * n))) := by
  filter_upwards [h.eventually_const_lt hc, eventually_gt_atTop 0] with n hn hn0
  rw [lt_div_iff₀ (by exact_mod_cast hn0)] at hn
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases measureReal_nonneg.eq_or_lt' with h0 | hpos
  · rw [h0]
    exact (exp_pos _).le
  · rw [← log_le_iff_le_exp hpos]
    linarith

/-- For an ergodic measure-preserving map `T` of a probability space, a measurable label `a` with
finitely many values and `γ > 0`, the atom of `Pⁿ` containing almost every `x` has measure at most
`exp (-(h_μ(T, P) - γ) n)` for all large `n`. -/
theorem ae_eventually_measure_iteratedPartitionLabel_le_exp [Finite ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] (hT : Ergodic T μ) (ha : Measurable a)
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}) ≤
        ENNReal.ofReal (Real.exp (-((partitionEntropyRate μ T a).toReal - γ) * n)) := by
  filter_upwards [ae_tendsto_neg_log_measureReal_div_partitionEntropyRate hT ha] with x hx
  simpa only [neg_mul] using eventually_measure_le_exp_of_tendsto hx (sub_lt_self _ hγ)

end SMB

end TauCeti
