/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.Draw
public import TauCeti.Probability.Process.PathLaw.Shift
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Ergodic.Bernoulli.Shift
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Stopping

/-!
# Restarting an i.i.d. sequence at a stopping time

On the space `ℕ → α` of sequences with the product law of a probability measure `μ`, let `τ` be a
stopping time for the filtration of past draws: whether `τ ≤ n` is decided by the coordinates
`0, …, n - 1`. If `τ` is almost surely finite, the sequence `i ↦ x (i + τ x)` of coordinates from
time `τ` on again has the product law, and it is independent of everything known at time `τ`. This
is the regeneration property behind the independent and identically distributed blocks of a random
walk: they arise when each successive block is cut off by applying the same almost surely finite
stopping rule to the restarted sequence.

## Main results

* `TauCeti.Probability.indep_comap_shift_iterate_drawFiltration`: the coordinates from a fixed
  time on are independent of the earlier ones.
* `MeasureTheory.IsStoppingTime.hasLaw_stoppedValue_shift_iterate`: the restarted sequence has the
  product law.
* `MeasureTheory.IsStoppingTime.indep_stoppedValue_shift_iterate`: it is independent of the stopped
  σ-algebra.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

variable {α : Type*} [MeasurableSpace α]

namespace TauCeti.Probability

/-- Under a product law, the coordinates from time `n` on are independent of the coordinates
before time `n`. The coordinates need not be identically distributed. -/
theorem indep_comap_shift_iterate_drawFiltration {P : ℕ → Measure α}
    [∀ i, IsProbabilityMeasure (P i)] (n : ℕ) :
    Indep (.comap ((shift α)^[n]) inferInstance)
      (drawFiltration (fun i (x : ℕ → α) ↦ x i) measurable_pi_apply n)
      (Measure.infinitePi P) := by
  rw [drawFiltration_eq_comap, shift_iterate_eq_reindex]
  simpa only [Nat.add_comm n] using (IndepFun_iff_Indep _ _ _).1
    ((iIndepFun_eval_infinitePi P).indepFun_prefix_shift
      (fun i ↦ (measurable_pi_apply i).aemeasurable) n).symm

end TauCeti.Probability

namespace MeasureTheory.IsStoppingTime

variable {μ : Measure α} [IsProbabilityMeasure μ] {τ : (ℕ → α) → WithTop ℕ}

/-- An i.i.d. sequence restarted at an almost surely finite stopping time of its past draws is
again an i.i.d. sequence with the same law. -/
theorem hasLaw_stoppedValue_shift_iterate
    (hτ : IsStoppingTime (drawFiltration (fun i (x : ℕ → α) ↦ x i) measurable_pi_apply) τ)
    (hfin : ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ ↦ μ, τ x ≠ ⊤) :
    HasLaw (stoppedValue (fun n x ↦ (shift α)^[n] x) τ) (Measure.infinitePi fun _ : ℕ ↦ μ)
      (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  hτ.hasLaw_stoppedValue_of_countable_range (Set.to_countable _) hfin
    (fun n ↦ ((Measure.ergodic_shift_infinitePi_const μ).toMeasurePreserving.iterate n).hasLaw)
    indep_comap_shift_iterate_drawFiltration

/-- An i.i.d. sequence restarted at an almost surely finite stopping time of its past draws is
independent of the events known at that time. -/
theorem indep_stoppedValue_shift_iterate
    (hτ : IsStoppingTime (drawFiltration (fun i (x : ℕ → α) ↦ x i) measurable_pi_apply) τ)
    (hfin : ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ ↦ μ, τ x ≠ ⊤) :
    Indep (.comap (stoppedValue (fun n x ↦ (shift α)^[n] x) τ) inferInstance)
      hτ.measurableSpace (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  hτ.indep_stoppedValue_of_countable_range (Set.to_countable _) hfin
    (fun n ↦ ((Measure.ergodic_shift_infinitePi_const μ).toMeasurePreserving.iterate n).hasLaw)
    indep_comap_shift_iterate_drawFiltration

end MeasureTheory.IsStoppingTime
