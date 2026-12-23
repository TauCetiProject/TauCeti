/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Independence.Stopping
public import TauCeti.Probability.Process.Filtration.Draw
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# Shifting independent draws at a stopping time

For a sequence of independent draws with common law `ν`, the tail beginning at an almost
surely finite stopping time of the past draws has the original product law
(`MeasureTheory.IsStoppingTime.hasLaw_shift_drawFiltration`) and is independent of the stopped
history (`MeasureTheory.IsStoppingTime.indep_shift_drawFiltration`). The restricted law
`MeasureTheory.IsStoppingTime.hasLaw_restrict_shift_drawFiltration` also covers infinite cuts.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace TauCeti.Probability

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]

/-- At a deterministic cut the remaining draw sequence is independent of the past draws. -/
theorem indep_shift_drawFiltration (n : ℕ) :
    Indep (MeasurableSpace.comap (fun x : ℕ → α ↦ fun j ↦ x (n + j)) inferInstance)
      (drawFiltration (fun i (x : ℕ → α) ↦ x i) measurable_pi_apply n)
      (Measure.infinitePi fun _ ↦ ν) := by
  rw [drawFiltration_eq_comap]
  have hi := iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)
  have hp := hi.indepFun_prefix_shift (fun i ↦ (measurable_pi_apply i).aemeasurable) n
  exact hp.symm

end TauCeti.Probability

namespace MeasureTheory.IsStoppingTime

open TauCeti

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
variable {τ : (ℕ → α) → WithTop ℕ}

private theorem hasLaw_shift_drawFiltration_fixed (n : ℕ) :
    HasLaw (fun x : ℕ → α ↦ fun j ↦ x (n + j))
      (Measure.infinitePi fun _ ↦ ν) (Measure.infinitePi fun _ ↦ ν) :=
  (measurePreserving_infinitePi_comp_of_injective (fun _ : ℕ ↦ ν)
    (f := fun j ↦ n + j) (fun _ _ h ↦ Nat.add_left_cancel h)).hasLaw

/-- On a stopped event intersected with the finite-cut event, the shifted draw
sequence has the product law weighted by the mass of the intersection. -/
theorem hasLaw_restrict_shift_drawFiltration (hτ :
    IsStoppingTime (drawFiltration (fun i (x : ℕ → α) ↦ x i) measurable_pi_apply) τ)
    {A : Set (ℕ → α)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    HasLaw (fun x j ↦ x ((τ x).untopA + j))
      ((Measure.infinitePi fun _ ↦ ν) (A ∩ {x | τ x ≠ ⊤}) • (Measure.infinitePi fun _ ↦ ν))
      ((Measure.infinitePi fun _ ↦ ν).restrict (A ∩ {x | τ x ≠ ⊤})) :=
  hτ.hasLaw_restrict_stoppedValue_of_countable_range (to_countable _)
    hasLaw_shift_drawFiltration_fixed Probability.indep_shift_drawFiltration hA

/-- At an almost surely finite cut the shifted draw sequence has the original law. -/
theorem hasLaw_shift_drawFiltration (hτ :
    IsStoppingTime (drawFiltration (fun i (x : ℕ → α) ↦ x i) measurable_pi_apply) τ)
    (hfin : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ ν), τ x ≠ ⊤) :
    HasLaw (fun x j ↦ x ((τ x).untopA + j))
      (Measure.infinitePi fun _ ↦ ν) (Measure.infinitePi fun _ ↦ ν) :=
  hτ.hasLaw_stoppedValue_of_countable_range (to_countable _) hfin
    hasLaw_shift_drawFiltration_fixed Probability.indep_shift_drawFiltration

/-- At an almost surely finite cut the shifted draw sequence is independent of
the stopped draw history. -/
theorem indep_shift_drawFiltration (hτ :
    IsStoppingTime (drawFiltration (fun i (x : ℕ → α) ↦ x i) measurable_pi_apply) τ)
    (hfin : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ ν), τ x ≠ ⊤) :
    Indep (MeasurableSpace.comap (fun x j ↦ x ((τ x).untopA + j)) inferInstance)
      hτ.measurableSpace (Measure.infinitePi fun _ ↦ ν) :=
  hτ.indep_stoppedValue_of_countable_range (to_countable _) hfin
    hasLaw_shift_drawFiltration_fixed Probability.indep_shift_drawFiltration

end MeasureTheory.IsStoppingTime
