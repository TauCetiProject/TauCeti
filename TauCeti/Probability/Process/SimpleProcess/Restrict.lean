/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.MapTime
import TauCeti.Probability.Process.SimpleProcess.NormalForm
import TauCeti.Probability.Process.StoppedValue

/-!
# Restricting and stopping simple processes

For a simple process `V`, a time `s` and an event `A` known at time `s`, the process
`1_{(s, ∞) × A} V` is again simple, and its elementary integral is
`1_A ((V ●[B] X)_t - (V ●[B] X)_{t ∧ s})`. Subtracting such restrictions over the values of a
stopping time `ρ` with finite range produces the simple process `1_{⟦⊥, ρ⟧} V`, whose elementary
integral is the elementary integral of `V` stopped at `ρ`.

Stopping a simple process does not increase its sup norm. This is how maximal inequalities for the
elementary integral are deduced from estimates at a fixed time, uniform over the simple processes
bounded by `1`.

## Main definitions

* `TauCeti.SimpleProcess.restrictIoi V s hA`: the simple process `1_{(s, ∞) × A} V`.
* `TauCeti.SimpleProcess.stop V hρ hfin`: the simple process `1_{⟦⊥, ρ⟧} V`, for a stopping time
  `ρ` with finite range.

## Main statements

* `TauCeti.SimpleProcess.restrictIoi_apply`, `TauCeti.SimpleProcess.integral_restrictIoi`: the
  process and the elementary integral of a restriction.
* `TauCeti.SimpleProcess.stop_apply`, `TauCeti.SimpleProcess.integral_stop`: the process of
  `V.stop hρ hfin`, and the identity `(V.stop hρ hfin ●[B] X) = (V ●[B] X)^ρ`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.

## Provenance

The file `BrownianMotion/StochasticIntegral/SimpleProcess.lean` of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, by Rémy Degenne and Thomas Zhu, defines a
restriction `restrictIoi` as a product of simple processes. The definition here moves the endpoints
of the intervals instead, which needs no largest endpoint and no completeness of the time index,
and the proofs were written from the mathematics.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {𝓕 : Filtration ι mΩ} {B : E →L[ℝ] F →L[ℝ] G}

/-! ### Restriction to `(s, ∞) × A` -/

section RestrictIoi

variable (V : SimpleProcess E 𝓕) (s : ι) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A)

open scoped Classical in
/-- The simple process `1_{(s, ∞) × A} V`, for an event `A` known at time `s`. Each interval
`(a, b]` of `V` contributes its height, restricted to `A`, on `(a ∨ s, b ∨ s]`: the endpoints of `V`
are moved along `max · s`, and the result is pasted with `0` outside of `A`. -/
def restrictIoi : SimpleProcess E 𝓕 :=
  piecewise hA (V.mapTime (max · s) (monotone_id.max monotone_const)) 0
    (fun _ hq ↦ by
      obtain ⟨p, -, rfl⟩ := exists_of_mem_support_value_mapTime hq
      exact le_max_right _ _)
    (by simp)

@[simp] theorem valueBot_restrictIoi : (V.restrictIoi s hA).valueBot = 0 := by
  classical
  exact valueBot_piecewise _ _ _

/-- The heights of `V.restrictIoi s hA` are those of `V`, with its endpoints moved along `max · s`,
restricted to `A`. -/
theorem value_restrictIoi (q : ι × ι) : (V.restrictIoi s hA).value q =
    A.indicator ((V.mapTime (max · s) (monotone_id.max monotone_const)).value q) := by
  classical
  rw [restrictIoi, value_piecewise, value_zero, zero_apply, Set.piecewise_eq_indicator]

open scoped Classical in
/-- The process of `V.restrictIoi s hA` is `1_{(s, ∞) × A} V`. -/
theorem restrictIoi_apply (t : ι) (ω : Ω) :
    V.restrictIoi s hA t ω = if ω ∈ A ∧ s < t then V t ω else 0 := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  rw [restrictIoi, piecewise_apply_of_ne_bot _ _ _ ht]
  by_cases hω : ω ∈ A
  · have hmem (p : ι × ι) : t ∈ Set.Ioc (max p.1 s) (max p.2 s) ↔ s < t ∧ t ∈ Set.Ioc p.1 p.2 := by
      simp only [Set.mem_Ioc, max_lt_iff, le_max_iff]
      grind
    rw [Set.piecewise_eq_of_mem _ _ _ hω,
      V.mapTime_apply_of_ne_bot _ (fun _ _ _ ↦ le_max_left _ _) ht, V.apply_of_ne_bot ht]
    by_cases hst : s < t <;> simp [Set.indicator_apply, hmem, hω, hst, -Set.mem_Ioc]
  · simp [hω]

/-- The elementary integral of `1_{(s, ∞) × A} V` is `1_A ((V ●[B] X)_t - (V ●[B] X)_{t ∧ s})`. -/
theorem integral_restrictIoi (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (V.restrictIoi s hA ●[B] X) t ω =
      A.indicator (fun ω ↦ (V ●[B] X) t ω - (V ●[B] X) (min t s) ω) ω := by
  classical
  rw [restrictIoi, integral_piecewise_apply, integral_zero_left, Pi.zero_apply,
    Set.piecewise_eq_indicator]
  refine congrFun (congrArg A.indicator (funext fun ω ↦ ?_)) ω
  rw [V.integral_mapTime_apply _ (fun _ _ _ ↦ le_max_left _ _),
    V.integral_apply_sub_integral_apply_eq_sum X (min_le_left t s)]
  simp only [min_max_distrib_right, min_comm t s, max_comm (min s t)]

end RestrictIoi

/-! ### Stopping at a stopping time with finite range -/

section Stop

variable (V : SimpleProcess E 𝓕) {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ)
  (hfin : (Set.range ρ).Finite)

/-- The simple process `1_{⟦⊥, ρ⟧} V`, for a stopping time `ρ` with finite range: `V` minus its
restrictions to the sets `(u, ∞) × {ρ = u}`, for `u` in the range of `ρ`. -/
def stop : SimpleProcess E 𝓕 :=
  V - ∑ u ∈ (hfin.preimage WithTop.coe_injective.injOn).toFinset,
    V.restrictIoi u (hρ.measurableSet_eq_of_countable_range hfin.countable u)

open scoped Classical in
/-- The process of `V.stop hρ hfin` is `V` up to time `ρ`, and `0` afterwards. -/
theorem stop_apply (t : ι) (ω : Ω) :
    V.stop hρ hfin t ω = if (t : WithTop ι) ≤ ρ ω then V t ω else 0 := by
  have hterm (u : ι) :
      V.restrictIoi u (hρ.measurableSet_eq_of_countable_range hfin.countable u) t ω =
        {ω | ρ ω = u}.indicator (fun ω ↦ if u < t then V t ω else 0) ω := by
    simp only [restrictIoi_apply, ite_and, Set.indicator_apply]
    split_ifs <;> rfl
  have hs (u : ι) (hu : ρ ω = u) : u ∈ (hfin.preimage WithTop.coe_injective.injOn).toFinset := by
    simpa using ⟨ω, hu⟩
  simp only [stop, coe_sub, coe_finsetSum, Pi.sub_apply, Finset.sum_apply, hterm,
    sum_indicator_eq_recTopCoe hs]
  induction ρ ω with
  | top => simp
  | coe u => rcases le_or_gt t u with h | h <;> simp [h]

@[simp]
theorem valueBot_stop : (V.stop hρ hfin).valueBot = V.valueBot := by
  ext ω
  classical
  rw [← apply_bot, stop_apply, ite_eq_left (by simp), apply_bot]

/-- Stopping a simple process does not increase its norm. -/
theorem norm_stop_apply_le (t : ι) (ω : Ω) : ‖V.stop hρ hfin t ω‖ ≤ ‖V t ω‖ := by
  classical
  rw [stop_apply]
  split_ifs <;> simp

/-- **The elementary integral of a stopped simple process** is the stopped elementary integral. -/
@[simp]
theorem integral_stop (X : ι → Ω → F) :
    (V.stop hρ hfin ●[B] X) = stoppedProcess (V ●[B] X) ρ := by
  ext t ω
  have hs (u : ι) (hu : ρ ω = u) : u ∈ (hfin.preimage WithTop.coe_injective.injOn).toFinset := by
    simpa using ⟨ω, hu⟩
  simp only [stop, integral_sub_left, integral_finsetSum_left, Pi.sub_apply, Finset.sum_apply,
    integral_restrictIoi, sum_indicator_eq_recTopCoe hs, stoppedProcess]
  induction ρ ω with
  | top => simp
  | coe u =>
    simp only [WithTop.recTopCoe_coe, sub_sub_cancel, ← WithTop.coe_min, WithTop.untopD_coe]

end Stop

end SimpleProcess

end TauCeti
