/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
public import TauCeti.Probability.Martingale.Randomized.Moment

/-!
# Steinhaus martingale bounds on general filtrations

Either direction of a comparison between a martingale difference sum and its independent
unit-circle randomization transfers from finite probability spaces to general filtrations,
with exactly the same constant. The initial level must be sigma-finite, but the ambient
measure may be infinite and the differences need only belong to a finite `Lᵖ`, `p ≥ 1`.
The two directions transfer separately, without assuming the opposite inequality or UMD.

The random norm is the spatial `Lᵖ` seminorm of `steinhausMoment`. The finite tests use arbitrary
atom masses. Finite-range martingales factor through such tests, and approximation by simple
martingales passes each bound to the limit. The shared transfer in
`TauCeti.Probability.Martingale.Randomized.Moment` also supplies the real-sign argument
originally in `TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.2 and 5.1.
-/

public noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ} {C : ℝ≥0} {upper : Bool}
  {F : Filtration ℕ m} {f : ℕ → Ω → E} {n : ℕ}

/-- Each finite-probability Steinhaus martingale bound holds with the same constant on
any filtration whose initial level is sigma-finite, for every `1 ≤ p < ∞`. The comparison
excludes the initial value; only the terminal value must belong to `Lᵖ`. -/
theorem MartingaleOnCover.le_of_steinhaus_finite_tests
    [SigmaFinite (μ.trim (F.le 0))] (hf : MartingaleOnCover f F μ)
    (h : ∀ (N : ℕ) (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
      (G : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (k : ℕ)
      (d : Fin k → Fin N → E), LpDifferences ν G (.ofReal p) d →
      let R := eLpNorm (fun ω ↦ steinhausMoment p (fun i ↦ d i ω)) (.ofReal p) ν
      let D := eLpNorm (fun ω ↦ ∑ i, d i ω) (.ofReal p) ν
      (if upper then R else D) ≤ C * (if upper then D else R))
    (hp : 1 ≤ p) (hfn : MemLp (f n) (.ofReal p) μ) :
    let R := eLpNorm (fun ω ↦ steinhausMoment p
      (fun i : Fin n ↦ (f (i + 1) - f i) ω)) (.ofReal p) μ
    let D := eLpNorm (f n - f 0) (.ofReal p) μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  exact hf.le_of_moment_finite_tests (fun _ ↦ steinhausMoment p)
    (fun _ _ ↦ steinhausMoment_nonneg _) (fun k ↦ steinhausMoment_zero p k)
    (fun _ x y ↦ (abs_steinhausMoment_sub_le hp x y).trans
      (steinhausMoment_le_sum_norm _)) h
    (by simpa using ENNReal.ofReal_le_ofReal hp) ENNReal.ofReal_ne_top hfn

/-- Finite-probability Steinhaus tests control every finite `Lᵖ` difference sequence on a
sigma-finite filtration. Neither global integrability of the differences nor finiteness of
the ambient measure is required. Upper and lower comparisons transfer independently. -/
theorem LpDifferences.le_of_steinhaus_finite_tests {d : Fin n → Ω → E}
    (hd : LpDifferences μ F (.ofReal p) d)
    (h : ∀ (N : ℕ) (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
      (G : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (k : ℕ)
      (d : Fin k → Fin N → E), LpDifferences ν G (.ofReal p) d →
      let R := eLpNorm (fun ω ↦ steinhausMoment p (fun i ↦ d i ω)) (.ofReal p) ν
      let D := eLpNorm (fun ω ↦ ∑ i, d i ω) (.ofReal p) ν
      (if upper then R else D) ≤ C * (if upper then D else R))
    (hp : 1 ≤ p) :
    let R := eLpNorm (fun ω ↦ steinhausMoment p (fun i ↦ d i ω)) (.ofReal p) μ
    let D := eLpNorm (fun ω ↦ ∑ i, d i ω) (.ofReal p) μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  exact hd.le_of_moment_finite_tests (fun _ ↦ steinhausMoment p)
    (fun _ _ ↦ steinhausMoment_nonneg _) (fun k ↦ steinhausMoment_zero p k)
    (fun _ x y ↦ (abs_steinhausMoment_sub_le hp x y).trans
      (steinhausMoment_le_sum_norm _)) h
    (by simpa using ENNReal.ofReal_le_ofReal hp) ENNReal.ofReal_ne_top

end TauCeti
