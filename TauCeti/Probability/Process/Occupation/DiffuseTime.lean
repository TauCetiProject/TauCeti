/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Processes which spend no time at zero

A process `X` with values in a type with a zero *spends no time at zero*, `TauCeti.DiffuseTime X P`,
if `P (X t = 0) = 0` for Lebesgue-almost every time `t`. If singletons are measurable in the state
space, then for a jointly measurable process and an s-finite measure `P` this says that almost every
path has a Lebesgue-null zero set (`TauCeti.diffuseTime_iff_ae_ae_ne`). The property is invariant
under negation (`TauCeti.diffuseTime_neg_iff`), and holds for a nonzero deterministic real drift
(`TauCeti.diffuseTime_drift`).

For a Lévy process it holds as soon as there is a Gaussian part or an infinite Lévy measure, and it
gives the same property at every level; see `TauCeti.Probability.LevyProcesses.DiffuseTime.Basic`.

## References

* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Chapter VI.
-/

public section

open Function MeasureTheory
open scoped NNReal

namespace TauCeti

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Zero

variable [Zero E] {X : ℝ≥0 → Ω → E}

/-- A process **spends no time at zero** if, for Lebesgue-almost every time `t`, its value at
time `t` is almost surely nonzero. -/
def DiffuseTime (X : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop :=
  ∀ᵐ t ∂nnvolume, P {ω | X t ω = 0} = 0

/-- The defining property of a process which spends no time at zero. -/
theorem diffuseTime_iff_measure_eq_zero :
    DiffuseTime X P ↔ ∀ᵐ t ∂nnvolume, P {ω | X t ω = 0} = 0 := .rfl

/-- A process spends no time at zero exactly when at almost every time its value is almost surely
nonzero. -/
theorem diffuseTime_iff_ae_ne : DiffuseTime X P ↔ ∀ᵐ t ∂nnvolume, ∀ᵐ ω ∂P, X t ω ≠ 0 := by
  simp only [diffuseTime_iff_measure_eq_zero, ae_iff, ne_eq, not_not]

/-- For an s-finite measure and a state space with measurable singletons (so that `{0}` is
measurable), a jointly measurable process spends no time at zero exactly when almost every path is
nonzero at Lebesgue-almost every time. -/
theorem diffuseTime_iff_ae_ae_ne [MeasurableSpace E] [MeasurableSingletonClass E] [SFinite P]
    (hX : Measurable (uncurry X)) :
    DiffuseTime X P ↔ ∀ᵐ ω ∂P, ∀ᵐ t ∂nnvolume, X t ω ≠ 0 :=
  diffuseTime_iff_ae_ne.trans <|
    Measure.ae_ae_comm (p := fun t ω ↦ X t ω ≠ 0) (hX (measurableSet_singleton 0).compl)

end Zero

/-- A process spends no time at zero exactly when its negation spends no time at zero. -/
@[simp] theorem diffuseTime_neg_iff [SubtractionMonoid E] {X : ℝ≥0 → Ω → E} :
    DiffuseTime (fun t ω ↦ -X t ω) P ↔ DiffuseTime X P := by
  simp only [diffuseTime_iff_ae_ne, ne_eq, neg_eq_zero]

/-- A nonzero deterministic drift spends no time at zero. -/
theorem diffuseTime_drift {b : ℝ} (hb : b ≠ 0) : DiffuseTime (fun t (_ : Ω) ↦ b * t) P := by
  refine diffuseTime_iff_ae_ne.2 ?_
  filter_upwards [Measure.ae_ne nnvolume 0] with t ht
  exact ae_of_all _ fun _ ↦ mul_ne_zero hb (NNReal.coe_ne_zero.2 ht)

end TauCeti
