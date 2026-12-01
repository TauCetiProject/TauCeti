/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Future
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Congr
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.UniformOn
import TauCeti.InformationTheory.PartitionEntropy.Finite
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
(`TauCeti.condExpCountablePartitionEntropy_comap_eq_lintegral_condDistrib`, stated for any
measurable map `f : X → Y` with the average taken against `μ.map f`):

`H(a | T⁻¹𝔅) = ∫⁻ y, H_{K y}(a) ∂μ`.

If almost every fibre law `K y` is the uniform law `uniformOn s` on a set `s` of `d` points, then
`log d ≤ h_μ(T)` (`TauCeti.ofReal_log_le_measureEntropy_of_ae_condDistrib`, Lyubich's conditional
measure lemma): finite labels that separate the points of `s` have fibre entropy `log d`
(`TauCeti.countablePartitionEntropy_uniformOn_of_injOn`), and the two results above bound their
average by `h_μ(T)`.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), Theorem 4.2,
  p. 108, with natural logarithms.
* M. Lyubich, *Entropy properties of rational endomorphisms of the Riemann sphere*, Ergodic Theory
  Dynam. Systems 3 (1983), §5, conditional measure lemma and Theorem 4(b).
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
countable label given `f⁻¹𝔅` for a measurable map `f` is the average, against the image measure
`μ.map f`, of its entropies under the conditional laws `condDistrib id f μ y` of the points over
`y`. -/
theorem condExpCountablePartitionEntropy_comap_eq_lintegral_condDistrib [StandardBorelSpace X]
    [Nonempty X] {Y : Type*} [mY : MeasurableSpace Y] {f : X → Y} (hf : Measurable f)
    (ha : Measurable a) :
    condExpCountablePartitionEntropy μ (mY.comap f) a =
      ∫⁻ y, countablePartitionEntropy (condDistrib id f μ y) a ∂(μ.map f) := by
  have hp (i : ι) : (fun x ↦ (condDistrib id f μ (f x)).real (a ⁻¹' {i})) =ᵐ[μ]
      condAtomProb μ (mY.comap f) a i := by
    rw [condAtomProb_def]
    exact condDistrib_ae_eq_condExp hf measurable_id (ha (measurableSet_singleton i))
  rw [condExpCountablePartitionEntropy_congr hp]
  simp only [← countablePartitionEntropy_def]
  exact (lintegral_map ((condDistrib id f μ).measurable_countablePartitionEntropy ha) hf).symm

/-- **Uniform fibres of size `d` give entropy at least `log d`.** On a standard Borel space, if
for almost every `y` the conditional law `condDistrib id T μ y` of the predecessors of `y` is
the uniform law `uniformOn s` on a set `s` of `d` points, then `log d ≤ h_μ(T)`. This is
Lyubich's conditional measure lemma (Lyubich 1983, §5). -/
theorem ofReal_log_le_measureEntropy_of_ae_condDistrib [StandardBorelSpace X] [Nonempty X]
    (hT : MeasurePreserving T μ μ) {d : ℕ}
    (hK : ∀ᵐ y ∂μ, ∃ s : Finset X, s.card = d ∧
      condDistrib id T μ y = uniformOn (s : Set X)) :
    ENNReal.ofReal (log d) ≤ measureEntropy μ T := by
  -- The labels `P n` read the first `n` bits of the measurable injection `mapNatBool` into Cantor
  -- space, so they eventually separate the points of each fibre.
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
    rw [hy, countablePartitionEntropy_uniformOn_of_injOn hn]
  calc ENNReal.ofReal (log d)
      = ∫⁻ y, Filter.liminf (fun n ↦ countablePartitionEntropy (condDistrib id T μ y) (P n))
          Filter.atTop ∂μ := by
        rw [lintegral_congr_ae hlim, lintegral_const, measure_univ, mul_one]
    _ ≤ Filter.liminf (fun n ↦ ∫⁻ y, countablePartitionEntropy (condDistrib id T μ y) (P n) ∂μ)
          Filter.atTop :=
        lintegral_liminf_le fun n ↦ (condDistrib id T μ).measurable_countablePartitionEntropy (hP n)
    _ ≤ measureEntropy μ T := by
        refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦ ?_)
        have h := condExpCountablePartitionEntropy_comap_le_measureEntropy hT (hP n)
          (countablePartitionEntropy_ne_top μ _)
        rwa [condExpCountablePartitionEntropy_comap_eq_lintegral_condDistrib hT.measurable (hP n),
          hT.map_eq] at h

end TauCeti
