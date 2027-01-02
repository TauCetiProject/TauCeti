/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
import TauCeti.MeasureTheory.Integral.Lebesgue.Dirac
import TauCeti.Topology.Algebra.InfiniteSum.Cumulative

/-!
# The Stieltjes measure of a cumulative sum

Let `φ : ι → ℝ≥0∞` be a family indexed by a linear order `ι`, with finite sums over every `Iic t`.
Its cumulative sum `t ↦ ∑' s : Iic t, φ s` is monotone, right-continuous and increases only by
jumps. This file proves that its Stieltjes measure is the purely atomic measure `∑ s, φ s • δ_s`,
restricted to the complement of the set `botSet` of bottom elements. For instance, the Stieltjes
measure of the sum of the squared jumps of a path charges each time which is not a bottom element by
the squared jump of the path at that time, and integrals against it are sums over the jumps.

A Stieltjes measure gives no mass to a bottom element, whatever the value of the function there.
So the term of `φ` at a bottom element is lost, and the restriction can only be omitted if `φ`
vanishes at a bottom element.

## Main results

* `TauCeti.stieltjesMeasureOfMono_toReal_tsum_Iic`: the Stieltjes measure of the cumulative sum of
  `φ` is the restriction of `∑ s, φ s • δ_s` to the complement of `botSet`.
* `TauCeti.stieltjesMeasureOfMono_toReal_tsum_Iic_of_eq_zero_on_botSet`: it is
  `∑ s, φ s • δ_s` if `φ` vanishes at a bottom element.
* `TauCeti.stieltjesMeasureOfMono_toReal_tsum_Iic_singleton`: it gives mass `φ s` to `{s}` if
  `s` is not a bottom element.
* `TauCeti.setLIntegral_stieltjesMeasureOfMono_toReal_tsum_Iic`: the integral of any function `f`
  over a set `S` against it is the sum of `φ s * f s` over the points of `S` which are not bottom
  elements.
* `TauCeti.setLIntegral_Ioc_stieltjesMeasureOfMono_toReal_tsum_Iic`: over `(a, b]` it is
  `∑' s : Ioc a b, φ s * f s`.

## Provenance

The integral formula is adapted from `setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal` of
`BrownianMotion/SemimartingaleIntegral/IntegralQuadVariation.lean` in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne. It is
stated there for the squared jumps of a process, and here for an arbitrary family.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] {φ : ι → ℝ≥0∞}

/-- The Stieltjes measure of the cumulative sum of a family `φ` with finite sums on every `Iic t` is
the atomic measure with mass `φ s` at each point `s` which is not a bottom element. -/
theorem stieltjesMeasureOfMono_toReal_tsum_Iic (hφ : ∀ T : ι, ∑' s : Iic T, φ s ≠ ∞) :
    stieltjesMeasureOfMono (fun t : ι ↦ (∑' s : Iic t, φ s).toReal) =
      (Measure.sum fun s ↦ φ s • Measure.dirac s).restrict botSetᶜ := by
  refine ((ENNReal.monotone_toReal_tsum_Iic hφ).eq_stieltjesMeasureOfMono_of_measure_Ioc
    (ENNReal.isRightContinuous_toReal_tsum_Iic hφ) (fun a b hab ↦ ?_) ?_).symm
  · have hinc : ∑' s : Iic a, φ s + ∑' s : Ioc a b, φ s = ∑' s : Iic b, φ s :=
      CompleteLattice.summable.tsum_Iic_add_tsum_Ioc CompleteLattice.summable hab.le
    have hIoc : ∑' s : Ioc a b, φ s ≠ ∞ :=
      ne_top_of_le_ne_top (hφ b) (tsum_mono_subtype φ Ioc_subset_Iic_self)
    calc (Measure.sum fun s ↦ φ s • Measure.dirac s).restrict botSetᶜ (Ioc a b)
        = (Measure.sum fun s ↦ φ s • Measure.dirac s) (Ioc a b) := by
          rw [Measure.restrict_apply measurableSet_Ioc, ← sdiff_eq, Ioc_sdiff_botSet]
      _ = ∑' s : Ioc a b, φ s := by
          rw [← setLIntegral_one, setLIntegral_sum_smul_dirac _ _ _ measurableSet_Ioc]
          simp
      _ = ENNReal.ofReal ((∑' s : Iic b, φ s).toReal - (∑' s : Iic a, φ s).toReal) := by
          rw [← hinc, ENNReal.toReal_add (hφ a) hIoc, add_sub_cancel_left,
            ENNReal.ofReal_toReal hIoc]
  · rw [Measure.restrict_apply measurableSet_botSet, inter_compl_self, measure_empty]

/-- The Stieltjes measure of the cumulative sum of a family `φ` which vanishes at a bottom element,
with finite sums on every `Iic t`, is the atomic measure with mass `φ s` at each point `s`. -/
theorem stieltjesMeasureOfMono_toReal_tsum_Iic_of_eq_zero_on_botSet
    (hφ : ∀ T : ι, ∑' s : Iic T, φ s ≠ ∞) (hbot : ∀ b, IsBot b → φ b = 0) :
    stieltjesMeasureOfMono (fun t : ι ↦ (∑' s : Iic t, φ s).toReal) =
      Measure.sum fun s ↦ φ s • Measure.dirac s := by
  rw [stieltjesMeasureOfMono_toReal_tsum_Iic hφ]
  refine Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.2 ?_)
  rw [← setLIntegral_one, setLIntegral_sum_smul_dirac _ _ _ measurableSet_botSet]
  refine tsum_eq_zero_iff.2 fun ⟨b, hb⟩ ↦ ?_
  have hb' : IsBot b := by simpa [botSet] using hb
  simp [hbot b hb']

/-- The Stieltjes measure of the cumulative sum of a family `φ` with finite sums on every `Iic t`
gives mass `φ s` to each point `s` which is not a bottom element. -/
theorem stieltjesMeasureOfMono_toReal_tsum_Iic_singleton (hφ : ∀ T : ι, ∑' s : Iic T, φ s ≠ ∞)
    {s : ι} (hs : ¬ IsBot s) :
    stieltjesMeasureOfMono (fun t : ι ↦ (∑' s : Iic t, φ s).toReal) {s} = φ s := by
  have hs' : s ∈ botSetᶜ := by simpa [botSet] using hs
  rw [stieltjesMeasureOfMono_toReal_tsum_Iic hφ, Measure.restrict_apply (measurableSet_singleton s),
    inter_eq_left.2 (singleton_subset_iff.2 hs'), Measure.sum_smul_dirac_singleton]

/-- The integral of `f` over a set `S` against the Stieltjes measure of the cumulative sum of `φ`
is the sum of `φ s * f s` over the points `s` of `S` which are not bottom elements. Neither `S` nor
`f` needs to be measurable, since the measure is atomic. -/
theorem setLIntegral_stieltjesMeasureOfMono_toReal_tsum_Iic
    (hφ : ∀ T : ι, ∑' s : Iic T, φ s ≠ ∞) (f : ι → ℝ≥0∞) (S : Set ι) :
    ∫⁻ s in S, f s ∂stieltjesMeasureOfMono (fun t : ι ↦ (∑' s : Iic t, φ s).toReal) =
      ∑' s : (S \ botSet : Set ι), φ s * f s := by
  -- The weights are countably supported: the measure has countably many atoms.
  have hc : (Function.support φ).Countable := by
    refine Countable.of_sdiff ?_ (subsingleton_botSet (R := ι)).countable
    refine (Measure.countable_meas_pos_of_disjoint_iUnion
      (μ := stieltjesMeasureOfMono fun t : ι ↦ (∑' s : Iic t, φ s).toReal)
      (fun s : ι ↦ measurableSet_singleton s) fun _ _ h ↦ disjoint_singleton.2 h).mono
      fun s hs ↦ ?_
    rw [mem_ofPred_eq, stieltjesMeasureOfMono_toReal_tsum_Iic_singleton hφ hs.2]
    exact pos_iff_ne_zero.2 hs.1
  rw [stieltjesMeasureOfMono_toReal_tsum_Iic hφ,
    Measure.restrict_restrict' measurableSet_botSet.compl, ← sdiff_eq,
    setLIntegral_sum_smul_dirac_of_countable_support hc, preimage_id']

/-- The integral over `(a, b]` of any function `f` against the Stieltjes measure of the cumulative
sum of `φ` is the sum of `φ s * f s` over `(a, b]`. -/
theorem setLIntegral_Ioc_stieltjesMeasureOfMono_toReal_tsum_Iic
    (hφ : ∀ T : ι, ∑' s : Iic T, φ s ≠ ∞) (f : ι → ℝ≥0∞) (a b : ι) :
    ∫⁻ s in Ioc a b, f s ∂stieltjesMeasureOfMono (fun t : ι ↦ (∑' s : Iic t, φ s).toReal) =
      ∑' s : Ioc a b, φ s * f s := by
  rw [setLIntegral_stieltjesMeasureOfMono_toReal_tsum_Iic hφ, Ioc_sdiff_botSet]

end TauCeti
