/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Moments.Determinacy

/-!
# Independence from exponential moments

If the exponential moments of a real random variable `Y` are finite near zero, then they determine
its law. If moreover they are known on every event of a σ-algebra `m`, and are there the same as on
the whole probability space up to the probability of the event, then `Y` is independent of `m`.

## Main results

* `ProbabilityTheory.hasLaw_and_indep_of_setIntegral_exp_eq`: the law of `Y` and its independence
  of `m` from the integrals of `exp (a * Y)` over the events of `m`, for `a` near zero.

## References

* P. Billingsley, *Probability and Measure*, Section 30 (determination of a law by its moment
  generating function).
-/

public section

open MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-- Let `ν` be a measure on `ℝ` with finite exponential moments near zero. A real random variable
on a probability space whose exponential moments near zero over every event `A` of a σ-algebra `m`
are those of `ν` multiplied by the probability of `A` has law `ν` and is independent of `m`. No
measurability of the variable is assumed, and `m` need not consist of measurable sets. -/
theorem hasLaw_and_indep_of_setIntegral_exp_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {Y : Ω → ℝ} {ν : Measure ℝ}
    (hν : 0 ∈ interior (integrableExpSet id ν))
    (h : ∀ A, MeasurableSet[m] A →
      ∀ᶠ a : ℝ in 𝓝 0, ∫ ω in A, exp (a * Y ω) ∂Q = Q.real A * mgf id ν a) :
    HasLaw Y ν Q ∧ Indep (.comap Y inferInstance) m Q := by
  -- some integral of `exp (a * Y)` with `a ≠ 0` is not zero, so `Y` is almost surely measurable
  have hY : AEMeasurable Y Q := by
    obtain ⟨a, ⟨ha, haν⟩, ha0⟩ := (((h univ (@MeasurableSet.univ _ m)).and
      (mem_interior_iff_mem_nhds.1 hν)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    have hν0 : ν ≠ 0 := by
      rintro rfl
      simpa using (h univ (@MeasurableSet.univ _ m)).self_of_nhds
    have hint : Integrable (fun ω ↦ exp (a * Y ω)) Q := by
      refine .of_integral_ne_zero ?_
      rw [← setIntegral_univ, ha, probReal_univ, one_mul]
      exact (mgf_pos' hν0 haν).ne'
    exact aemeasurable_of_aemeasurable_exp_mul (mem_compl_singleton_iff.1 ha0) hint.aemeasurable
  -- the law of `Y` on an event of `m`
  have key {A : Set Ω} (hA : MeasurableSet[m] A) : (Q.restrict A).map Y = Q A • ν := by
    refine (TauCeti.Measure.ext_of_mgf ?_ ?_).symm
    · refine interior_mono (fun a ha ↦ ?_) hν
      exact Integrable.smul_measure ha (measure_ne_top _ _)
    · filter_upwards [h A hA] with a ha
      rw [mgf_id_map hY.restrict, mgf_smul_measure, ← measureReal_def, ← ha, mgf]
  exact ⟨⟨hY, by simpa using key (@MeasurableSet.univ _ m)⟩,
    indep_comap_of_forall_hasLaw_restrict fun _ hA ↦ ⟨hY.restrict, key hA⟩⟩

end ProbabilityTheory
