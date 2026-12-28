/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Reliability.AgeingClasses
public import TauCeti.Probability.Reliability.Lifetime
import TauCeti.Probability.Reliability.PowerProduct

/-!
# Closure of ageing classes under the formation of systems

A monotone system built from independent components that wear out, in the sense of one of the
ageing classes of reliability theory, wears out in the same sense: this holds for the classes IFRA
(increasing failure rate in average) and NBU (new better than used). The survival function of the
system is its reliability function `h` at the survival functions of the components. For `p` and `q`
in `[0, 1]^ι`, the function `h` satisfies `h p ^ α ≤ h (p ^ α)` when `0 < α ≤ 1`, and
`h (p * q) ≤ h p * h q`. These are the two closure statements at the level of `h`.

The class IFR is not closed under the formation of systems; see
`TauCeti.Reliability.not_isIFR_map_lifetime_parallelSystem_expMeasure`.

## Main statements

* `TauCeti.Reliability.isIFRA_map_lifetime`: the lifetime of a monotone system of independent
  components with IFRA laws is IFRA.
* `TauCeti.Reliability.isNBU_map_lifetime`: the lifetime of a monotone system of independent
  components with NBU laws is NBU.

## References

* J. Enger, *Om IFRA-fördelningar*, course note, Matematisk statistik, KTH (SF2937),
  https://www.math.kth.se/matstat/gru/sf2937/ifra.pdf: Sats 4.
-/

public section

open MeasureTheory Set

namespace TauCeti.Reliability

variable {ι : Type*} [Fintype ι] {W : Finset (Finset ι)}

/-- **IFRA closure.** The lifetime of a monotone system of independent components whose laws are
IFRA is IFRA. -/
theorem isIFRA_map_lifetime (hW : IsMonotoneSystem W) (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h : ∀ i, IsIFRA (ν i)) :
    IsIFRA ((Measure.pi ν).map (lifetime W)) := by
  classical
  refine isIFRA_def.2
    ⟨map_lifetime_Iio_eq_zero hW fun i ↦ (h i).measure_Iio_zero, fun t ht α hα₀ hα₁ ↦ ?_⟩
  rw [measureReal_map_lifetime_Ioi hW, measureReal_map_lifetime_Ioi hW]
  calc reliability W (fun i ↦ (ν i).real (Ioi t)) ^ α
      ≤ reliability W fun i ↦ (ν i).real (Ioi t) ^ α :=
        rpow_reliability_le hW.isUpperSet (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) hα₀ hα₁
    _ ≤ reliability W fun i ↦ (ν i).real (Ioi (α * t)) :=
        reliability_mono hW.isUpperSet (fun _ ↦ Real.rpow_nonneg measureReal_nonneg _)
          (fun i ↦ (h i).rpow_measureReal_Ioi_le ht hα₀ hα₁) fun _ ↦ measureReal_le_one

/-- **NBU closure.** The lifetime of a monotone system of independent components whose laws are
NBU is NBU. -/
theorem isNBU_map_lifetime (hW : IsMonotoneSystem W) (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h : ∀ i, IsNBU (ν i)) :
    IsNBU ((Measure.pi ν).map (lifetime W)) := by
  classical
  refine isNBU_def.2
    ⟨map_lifetime_Iio_eq_zero hW fun i ↦ (h i).measure_Iio_zero, fun s t hs ht ↦ ?_⟩
  simp only [measureReal_map_lifetime_Ioi hW]
  calc reliability W (fun i ↦ (ν i).real (Ioi (s + t)))
      ≤ reliability W ((fun i ↦ (ν i).real (Ioi s)) * fun i ↦ (ν i).real (Ioi t)) :=
        reliability_mono hW.isUpperSet (fun _ ↦ measureReal_nonneg)
          (fun i ↦ (h i).measureReal_Ioi_add_le hs ht) fun _ ↦
            (unitInterval.mul_mem ⟨measureReal_nonneg, measureReal_le_one⟩
              ⟨measureReal_nonneg, measureReal_le_one⟩).2
    _ ≤ reliability W (fun i ↦ (ν i).real (Ioi s)) * reliability W fun i ↦ (ν i).real (Ioi t) :=
        reliability_mul_le hW.isUpperSet (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
          fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩

end TauCeti.Reliability
