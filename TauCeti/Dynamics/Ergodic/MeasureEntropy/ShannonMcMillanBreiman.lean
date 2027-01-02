/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Information
public import TauCeti.InformationTheory.CondExpPartitionEntropy.Information
public import TauCeti.Probability.Ergodic.Maker
import TauCeti.InformationTheory.CondExpPartitionEntropy.SupInformation.Countable
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Ergodic.InvariantSigma

/-!
# The Shannon–McMillan–Breiman theorem

Let `T` be a measure-preserving map of a probability space and `a : X → ι` a measurable label with
countably many values and finite entropy, the label of a countable partition `P` with
`H_μ(P) < ∞`. Every label with finitely many values has finite entropy
(`TauCeti.countablePartitionEntropy_ne_top`). Write `Pⁿ(x)` for the atom of the length-`n`
itinerary `TauCeti.iteratedPartitionLabel T a n` containing `x`. The Shannon–McMillan–Breiman
theorem says that `-log μ(Pⁿ(x)) / n` converges, almost everywhere and in `L¹`, to an integrable
function `g_P`, invariant under `T` and almost everywhere nonnegative, with
`∫ g_P dμ = h_μ(T, P)` (`TauCeti.ae_tendsto_neg_log_measureReal_div_informationRate`,
`TauCeti.tendsto_eLpNorm_neg_log_measureReal_div_sub_informationRate`). For ergodic `T` the limit
is the constant `h_μ(T, P)` (`TauCeti.ae_tendsto_neg_log_measureReal_div_partitionEntropyRate`).

The entropy has to be finite: for independent identically distributed letters of infinite entropy,
`-log μ(Pⁿ(x)) / n` tends to `∞` almost everywhere, by the strong law of large numbers.

The limit is `TauCeti.informationRate μ T a`, the conditional expectation given the
`T`-invariant σ-algebra of the conditional information of `a` given its whole future
`⨆ n, TauCeti.futureMeasurableSpace T a n`.

The proof is the martingale argument. The information `-log μ(Pⁿ(x))` telescopes almost everywhere
into the sum over `k < n` of the conditional informations of `a` given the next `n - 1 - k` steps,
evaluated at `T^[k] x` (`TauCeti.ae_atomInformation_iteratedPartitionLabel_eq_sum`). By Lévy's
upward theorem these conditional informations converge almost everywhere to the conditional
information given the whole future (`TauCeti.ae_tendsto_toReal_condInformation_iSup`). By Chung's
maximal inequality their supremum has an integral of at most `H_μ(P)` plus a constant
(`TauCeti.lintegral_iSup_condInformation_le_countablePartitionEntropy_add`), so it is an integrable
dominating function, and Maker's ergodic theorem
(`MeasureTheory.MeasurePreserving.ae_tendsto_inv_smul_sum_comp_iterate_condExp`) gives the
convergence. The integral of the limit is the conditional entropy given the future
(`TauCeti.integral_toReal_condInformation`), which is the entropy rate by the future formula
(`TauCeti.partitionEntropyRate_eq_condExpCountablePartitionEntropy_iSup`).

Atoms of measure zero lie in a null set, so the totalized value `log 0 = 0` of the real logarithm
does not affect the statement.

## Main definitions

* `TauCeti.informationRate μ T a`: the limit function `g_P` of the theorem.

## Main results

* `TauCeti.ae_tendsto_neg_log_measureReal_div_informationRate`: the Shannon–McMillan–Breiman
  theorem for a countable partition of finite entropy.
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
* L. Breiman, *The individual ergodic theorem of information theory*, Ann. Math. Statist. 28
  (1957), 809–811, for finite partitions.
* K. L. Chung, *A note on the ergodic theorem of information theory*, Ann. Math. Statist. 32
  (1961), 612–614, for countable partitions of finite entropy.

## Provenance

The statements for countable labels of finite entropy follow LMLExplore
(https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/InformationTheory/ShannonEntropy/ShannonMcMillanBreiman.lean`, declarations
`InformationTheory.exists_ae_tendsto_log_inv_wordProb_div`,
`InformationTheory.tendsto_eLpNorm_neg_log_wordProb_div_sub` and
`InformationTheory.ae_tendsto_log_inv_wordProb_div_entropyRate`. They are stated there for the
shift on the sequences of letters of a countable alphabet, and here for a label of any
measure-preserving map. LMLExplore deduces them from Kingman's subadditive ergodic theorem. The
proof here is the martingale argument above.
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

/-- For a measurable countable label of finite entropy, the limit function integrates to the
entropy rate: `∫ g_P dμ = h_μ(T, P)`. -/
theorem integral_informationRate [Countable ι] [MeasurableSingletonClass ι]
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (hfin : countablePartitionEntropy μ a ≠ ∞) :
    ∫ x, informationRate μ T a x ∂μ = (partitionEntropyRate μ T a).toReal := by
  rw [informationRate_def, integral_condExp (MeasurableSpace.invariants_le T),
    integral_toReal_condInformation (iSup_le (futureMeasurableSpace_le hT.measurable ha))
      fun i ↦ ha (measurableSet_singleton i),
    partitionEntropyRate_eq_condExpCountablePartitionEntropy_iSup hT ha hfin]

/-- Almost everywhere, `-log μ(Pⁿ(x)) / n` is for every `n` the average along the orbit of `x` of
the conditional informations of `a` given the next `n - 1 - k` steps, `k < n`. -/
private theorem ae_neg_log_measureReal_div_eq_inv_smul_sum [Countable ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (ha : Measurable a) :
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
space and a measurable label `a` with countably many values and finite entropy,
`-log μ(Pⁿ(x)) / n` converges almost everywhere to `TauCeti.informationRate μ T a x`, where
`Pⁿ(x)` is the atom of the length-`n` itinerary containing `x`. The limit is integrable, almost
everywhere nonnegative, invariant under `T` and integrates to `h_μ(T, P)`
(`TauCeti.integrable_informationRate`, `TauCeti.informationRate_nonneg`,
`TauCeti.informationRate_comp`, `TauCeti.integral_informationRate`). -/
theorem ae_tendsto_neg_log_measureReal_div_informationRate [Countable ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (ha : Measurable a) (hfin : countablePartitionEntropy μ a ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
        -log (μ.real (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) / n)
      atTop (𝓝 (informationRate μ T a x)) := by
  have ha' : ∀ i, MeasurableSet (a ⁻¹' {i}) := fun i ↦ ha (measurableSet_singleton i)
  set ℱ := futureFiltration hT.measurable ha
  have hℱ (n : ℕ) : ℱ n = futureMeasurableSpace T a n := futureFiltration_apply _ _ n
  have hsup : (⨆ n, ℱ n) = ⨆ n, futureMeasurableSpace T a n := iSup_congr hℱ
  have hg (n : ℕ) : AEStronglyMeasurable (fun x ↦ (condInformation μ (ℱ n) a x).toReal) μ :=
    (measurable_condInformation (ℱ.le n) ha').ennreal_toReal.aestronglyMeasurable
  have hS := (lintegral_iSup_condInformation_lt_top_of_countablePartitionEntropy_ne_top
    ha' hfin ℱ).ne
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
probability space and a measurable label `a` with countably many values and finite entropy,
`-log μ(Pⁿ(x)) / n` converges in `L¹` to `TauCeti.informationRate μ T a`. -/
theorem tendsto_eLpNorm_neg_log_measureReal_div_sub_informationRate [Countable ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (ha : Measurable a) (hfin : countablePartitionEntropy μ a ≠ ∞) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦
        -log (μ.real (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) / n -
          informationRate μ T a x) 1 μ) atTop (𝓝 0) := by
  have ha' : ∀ i, MeasurableSet (a ⁻¹' {i}) := fun i ↦ ha (measurableSet_singleton i)
  set ℱ := futureFiltration hT.measurable ha
  have hℱ (n : ℕ) : ℱ n = futureMeasurableSpace T a n := futureFiltration_apply _ _ n
  have hsup : (⨆ n, ℱ n) = ⨆ n, futureMeasurableSpace T a n := iSup_congr hℱ
  have hint {m : MeasurableSpace X} (hm : m ≤ mX) :
      Integrable (fun x ↦ (condInformation μ m a x).toReal) μ :=
    integrable_toReal_condInformation hm ha'
      (ne_top_of_le_ne_top hfin (condExpCountablePartitionEntropy_le m a))
  have hgf : Tendsto (fun n ↦ eLpNorm ((fun x ↦ (condInformation μ (ℱ n) a x).toReal) -
      fun x ↦ (condInformation μ (⨆ n, ℱ n) a x).toReal) 1 μ) atTop (𝓝 0) := by
    refine (tendsto_lintegral_enorm_toReal_condInformation_sub ℱ ha'
      (lintegral_iSup_condInformation_lt_top_of_countablePartitionEntropy_ne_top
        ha' hfin ℱ).ne).congr fun n ↦ ?_
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((hint (ℱ.le n)).sub (hint (iSup_le ℱ.le))).aestronglyMeasurable]
    simp only [Pi.sub_apply]
  have key := hT.tendsto_eLpNorm_inv_smul_sum_comp_iterate_sub_condExp le_rfl ENNReal.one_ne_top
    (fun n ↦ memLp_one_iff_integrable.2 (hint (ℱ.le n)))
    (memLp_one_iff_integrable.2 (hint (iSup_le ℱ.le))) hgf
  rw [hsup, ← informationRate_def] at key
  refine key.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [ae_neg_log_measureReal_div_eq_inv_smul_sum hT ha] with x hid
  simp only [Pi.sub_apply, hℱ, hid n]

/-- For an ergodic `T` and a measurable countable label of finite entropy, the limit function is
almost everywhere the constant entropy rate `h_μ(T, P)`. -/
theorem informationRate_ae_eq_partitionEntropyRate [Countable ι] [MeasurableSingletonClass ι]
    [IsProbabilityMeasure μ] (hT : Ergodic T μ) (ha : Measurable a)
    (hfin : countablePartitionEntropy μ a ≠ ∞) :
    informationRate μ T a =ᵐ[μ] fun _ ↦ (partitionEntropyRate μ T a).toReal := by
  have hint : ∫ x, (condInformation μ (⨆ n, futureMeasurableSpace T a n) a x).toReal ∂μ =
      (partitionEntropyRate μ T a).toReal := by
    rw [← integral_informationRate hT.toMeasurePreserving ha hfin, informationRate_def,
      integral_condExp (MeasurableSpace.invariants_le T)]
  rw [informationRate_def, ← hint]
  exact hT.toPreErgodic.condExp_invariants_ae_eq_integral _

/-- **The Shannon–McMillan–Breiman theorem, ergodic form.** For an ergodic measure-preserving map
`T` of a probability space and a measurable label `a` with countably many values and finite
entropy, `-log μ(Pⁿ(x)) / n` converges almost everywhere to the entropy rate `h_μ(T, P)`. -/
theorem ae_tendsto_neg_log_measureReal_div_partitionEntropyRate [Countable ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] (hT : Ergodic T μ) (ha : Measurable a)
    (hfin : countablePartitionEntropy μ a ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
        -log (μ.real (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) / n)
      atTop (𝓝 (partitionEntropyRate μ T a).toReal) := by
  filter_upwards [ae_tendsto_neg_log_measureReal_div_informationRate hT.toMeasurePreserving ha
    hfin, informationRate_ae_eq_partitionEntropyRate hT ha hfin] with x hx hc
  rwa [hc] at hx

/-- **The Shannon–McMillan–Breiman theorem in `L¹`, ergodic form.** For an ergodic
measure-preserving map `T` of a probability space and a measurable label `a` with countably many
values and finite entropy, `-log μ(Pⁿ(x)) / n` converges in `L¹` to the entropy rate
`h_μ(T, P)`. -/
theorem tendsto_eLpNorm_neg_log_measureReal_div_sub_partitionEntropyRate [Countable ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] (hT : Ergodic T μ) (ha : Measurable a)
    (hfin : countablePartitionEntropy μ a ≠ ∞) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦
        -log (μ.real (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) / n -
          (partitionEntropyRate μ T a).toReal) 1 μ) atTop (𝓝 0) := by
  refine (tendsto_eLpNorm_neg_log_measureReal_div_sub_informationRate hT.toMeasurePreserving
    ha hfin).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [informationRate_ae_eq_partitionEntropyRate hT ha hfin] with x hx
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
countably many values and `γ > 0`, the atom of `Pⁿ` containing almost every `x` has measure at most
`exp (-(h_μ(T, P) - γ) n)` for all large `n`. If `P` has infinite entropy, then `h_μ(T, P) = ∞` is
read as `0`, and the bound is trivial. -/
theorem ae_eventually_measure_iteratedPartitionLabel_le_exp [Countable ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] (hT : Ergodic T μ) (ha : Measurable a)
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}) ≤
        ENNReal.ofReal (Real.exp (-((partitionEntropyRate μ T a).toReal - γ) * n)) := by
  rcases eq_or_ne (countablePartitionEntropy μ a) ∞ with hinf | hfin
  · have hrate : partitionEntropyRate μ T a = ∞ := by
      refine top_le_iff.1 (le_partitionEntropyRate_iff.2 fun n hn ↦ ?_)
      rw [top_le_iff.1 (hinf.ge.trans (countablePartitionEntropy_le_iteratedPartitionLabel T a hn)),
        ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]
    refine .of_forall fun x ↦ .of_forall fun n ↦ prob_le_one.trans ?_
    rw [hrate, ENNReal.toReal_top, zero_sub, neg_neg, ENNReal.one_le_ofReal]
    exact one_le_exp (by positivity)
  filter_upwards [ae_tendsto_neg_log_measureReal_div_partitionEntropyRate hT ha hfin] with x hx
  simpa only [neg_mul] using eventually_measure_le_exp_of_tendsto hx (sub_lt_self _ hγ)

end SMB

end TauCeti
