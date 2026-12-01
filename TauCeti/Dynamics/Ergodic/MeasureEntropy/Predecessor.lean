/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Future
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Congr
public import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.InformationTheory.PartitionEntropy.Kernel

/-!
# Entropy given the predecessor σ-algebra

Let `T` be a measure-preserving map of a probability space `(X, μ)` and `a` a measurable
countable label of finite entropy. Conditioning on `T⁻¹𝔅 = mX.comap T` forgets no more than
conditioning on the future of the label, `⨆ j, σ(a ∘ T^[j + 1]) ≤ T⁻¹𝔅`, so by the future formula

`H(a | T⁻¹𝔅) ≤ h_μ(T, a) ≤ h_μ(T)`

(`TauCeti.condExpCountablePartitionEntropy_comap_le_partitionEntropyRate`,
`TauCeti.condExpCountablePartitionEntropy_comap_le_measureEntropy`).

On a standard Borel space the conditional law of a point given its image is the kernel
`K = condDistrib id T μ`, the conditional distribution of the predecessors. The conditional entropy
given `T⁻¹𝔅` is the average over `y` of the entropy of the label under the fibre law `K y`
(`TauCeti.condExpCountablePartitionEntropy_comap_eq_lintegral_condDistrib`):

`H(a | T⁻¹𝔅) = ∫⁻ y, H_{K y}(a) ∂μ`.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), Theorem 4.2,
  p. 108, with natural logarithms.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {T : X → X} {a : X → ι}

/-- **Entropy given the predecessors is at most the rate.** For a measure-preserving map and a
measurable countable label of finite entropy, `H(a | T⁻¹𝔅) ≤ h_μ(T, a)`. -/
theorem condExpCountablePartitionEntropy_comap_le_partitionEntropyRate
    (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (hfin : countablePartitionEntropy μ a ≠ ∞) :
    condExpCountablePartitionEntropy μ (mX.comap T) a ≤ partitionEntropyRate μ T a := by
  rw [partitionEntropyRate_eq_condExpCountablePartitionEntropy_future hT ha hfin]
  refine condExpCountablePartitionEntropy_anti (iSup_le fun j ↦ ?_) a
  rw [Function.iterate_succ, ← Function.comp_assoc, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (ha.comp (hT.measurable.iterate j)).comap_le

/-- **Entropy given the predecessors is at most the entropy.** For a measure-preserving map and a
measurable countable label of finite entropy, `H(a | T⁻¹𝔅) ≤ h_μ(T)`. -/
theorem condExpCountablePartitionEntropy_comap_le_measureEntropy (hT : MeasurePreserving T μ μ)
    (ha : Measurable a) (hfin : countablePartitionEntropy μ a ≠ ∞) :
    condExpCountablePartitionEntropy μ (mX.comap T) a ≤ measureEntropy μ T :=
  (condExpCountablePartitionEntropy_comap_le_partitionEntropyRate hT ha hfin).trans
    (partitionEntropyRate_le_measureEntropy_of_countable T ha hfin)

/-- **Fibre formula.** On a standard Borel space, the conditional entropy of a measurable
countable label given `T⁻¹𝔅` is the average of its entropies under the conditional laws
`condDistrib id T μ y` of the predecessors of `y`. -/
theorem condExpCountablePartitionEntropy_comap_eq_lintegral_condDistrib [StandardBorelSpace X]
    [Nonempty X] (hT : MeasurePreserving T μ μ) (ha : Measurable a) :
    condExpCountablePartitionEntropy μ (mX.comap T) a =
      ∫⁻ y, countablePartitionEntropy (condDistrib id T μ y) a ∂μ := by
  have hp (i : ι) : (fun x ↦ (condDistrib id T μ (T x)).real (a ⁻¹' {i})) =ᵐ[μ]
      condAtomProb μ (mX.comap T) a i := by
    rw [condAtomProb_def]
    exact condDistrib_ae_eq_condExp hT.measurable measurable_id (ha (measurableSet_singleton i))
  rw [condExpCountablePartitionEntropy_congr hp]
  simp only [← countablePartitionEntropy_def]
  exact hT.lintegral_comp ((condDistrib id T μ).measurable_countablePartitionEntropy ha)

/-- **Entropy of a uniform measure on `d` points.** A label that is injective on a finite set `s`
has entropy `log (card s)` under the uniform probability on `s`. -/
theorem countablePartitionEntropy_uniform_of_injOn {Y κ : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {s : Finset Y} {b : Y → κ} (hb : Set.InjOn b s) :
    countablePartitionEntropy ((s.card : ℝ≥0∞)⁻¹ • ∑ x ∈ s, Measure.dirac x) b =
      ENNReal.ofReal (log s.card) := by
  classical
  set ν : Measure Y := (s.card : ℝ≥0∞)⁻¹ • ∑ x ∈ s, Measure.dirac x
  have hν (i : κ) : ν.real (b ⁻¹' {i}) = (s.card : ℝ)⁻¹ * (s.filter (b · = i)).card := by
    simp [ν, measureReal_def, Measure.dirac_apply, Set.indicator, Finset.sum_boole,
      ENNReal.toReal_mul]
  have hfilter (x : Y) (hx : x ∈ s) : s.filter (b · = b x) = {x} := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ hb h.1 hx h.2, by rintro rfl; exact ⟨hx, rfl⟩⟩
  rw [countablePartitionEntropy_def, tsum_eq_sum (s := s.image b) fun i hi ↦ by
    have : s.filter (b · = i) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx hxi ↦
      hi (Finset.mem_image.2 ⟨x, hx, hxi⟩)
    simp [hν, this], Finset.sum_image fun x hx x' hx' h ↦ hb hx hx' h]
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [hν, hfilter x hx]]
  rcases (s.card).eq_zero_or_pos with h0 | hpos
  · simp [h0]
  simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), negMulLog,
    log_inv]
  congr 1
  field_simp

/-- **Uniform fibres of size `d` give entropy at least `log d`.** On a standard Borel space, if
for almost every `y` the conditional law `condDistrib id T μ y` of the predecessors of `y` is
uniform on `d` points, then `log d ≤ h_μ(T)`. The finite labels `x ↦ (x ∈ S k)_(k < n)` given by
a separating sequence `S` eventually separate the points of each fibre. -/
theorem ofReal_log_le_measureEntropy_of_ae_condDistrib [StandardBorelSpace X] [Nonempty X]
    (hT : MeasurePreserving T μ μ) {d : ℕ}
    (hK : ∀ᵐ y ∂μ, ∃ s : Finset X, s.card = d ∧
      condDistrib id T μ y = (d : ℝ≥0∞)⁻¹ • ∑ x ∈ s, Measure.dirac x) :
    ENNReal.ofReal (log d) ≤ measureEntropy μ T := by
  let P (n : ℕ) (x : X) : Fin n → Bool := fun k ↦ MeasurableSpace.mapNatBool X x k
  have hP (n : ℕ) : Measurable (P n) := measurable_pi_iff.2 fun k ↦
    (measurable_pi_apply (k : ℕ)).comp (MeasurableSpace.measurable_mapNatBool X)
  have hlim : ∀ᵐ y ∂μ, Filter.liminf (fun n ↦ countablePartitionEntropy
      (condDistrib id T μ y) (P n)) Filter.atTop = ENNReal.ofReal (log d) := by
    filter_upwards [hK] with y ⟨s, hs, hy⟩
    have hpair (x x' : X) : ∀ᶠ n in Filter.atTop, P n x = P n x' → x = x' := by
      by_cases hxx : x = x'
      · exact Filter.Eventually.of_forall fun _ _ ↦ hxx
      obtain ⟨k, hk⟩ : ∃ k, MeasurableSpace.mapNatBool X x k ≠
          MeasurableSpace.mapNatBool X x' k := by
        by_contra! h
        exact hxx (MeasurableSpace.injective_mapNatBool X (funext h))
      filter_upwards [Filter.eventually_gt_atTop k] with n hn h
      exact (hk (congrFun h ⟨k, hn⟩)).elim
    have hev : ∀ᶠ n in Filter.atTop, Set.InjOn (P n) s :=
      ((Filter.eventually_all_finset s).2 fun x _ ↦ (Filter.eventually_all_finset s).2
        fun x' _ ↦ hpair x x').mono fun n hn x hx x' hx' h ↦ hn x hx x' hx' h
    subst hs
    refine (Filter.liminf_congr (hev.mono fun n hn ↦ ?_)).trans (Filter.liminf_const _)
    rw [hy, countablePartitionEntropy_uniform_of_injOn hn]
  calc ENNReal.ofReal (log d)
      = ∫⁻ y, Filter.liminf (fun n ↦ countablePartitionEntropy (condDistrib id T μ y) (P n))
          Filter.atTop ∂μ := by
        rw [lintegral_congr_ae hlim, lintegral_const, measure_univ, mul_one]
    _ ≤ Filter.liminf (fun n ↦ ∫⁻ y, countablePartitionEntropy (condDistrib id T μ y) (P n) ∂μ)
          Filter.atTop :=
        lintegral_liminf_le fun n ↦ (condDistrib id T μ).measurable_countablePartitionEntropy (hP n)
    _ ≤ measureEntropy μ T := by
        refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦ ?_)
        rw [← condExpCountablePartitionEntropy_comap_eq_lintegral_condDistrib hT (hP n)]
        exact condExpCountablePartitionEntropy_comap_le_measureEntropy hT (hP n)
          (countablePartitionEntropy_ne_top μ _)

end TauCeti
