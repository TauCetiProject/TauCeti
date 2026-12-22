/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Data.Finsupp.Single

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

/-- The simple process `1_{(s, ∞) × A} V`, for an event `A` known at time `s`. Each interval
`(a, b]` of `V` contributes its height, restricted to `A`, on `(a ∨ s, b ∨ s]`. -/
def restrictIoi : SimpleProcess E 𝓕 where
  valueBot := 0
  value := ∑ p ∈ V.value.support, Finsupp.single (max p.1 s, max p.2 s) (A.indicator (V.value p))
  le_of_mem_support_value q hq := by
    classical
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.support_finsetSum_single_subset _ _ _ hq)
    exact max_le_max_right s (V.le_of_mem_support_value p hp)
  stronglyMeasurable_valueBot := stronglyMeasurable_const
  stronglyMeasurable_value' q _ := by
    classical
    rw [_root_.sum_apply]
    refine Finset.stronglyMeasurable_sum _ fun p _ ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact ((V.stronglyMeasurable_value p).mono (𝓕.mono (le_max_left _ _))).indicator
        (𝓕.mono (le_max_right _ _) _ hA)
    · exact stronglyMeasurable_const
  bounded_valueBot := ⟨0, by simp⟩
  bounded_value := by
    classical
    obtain ⟨C, hC⟩ := V.exists_norm_value_le
    refine ⟨∑ _p ∈ V.value.support, |C|, fun q _ ω ↦ ?_⟩
    rw [_root_.sum_apply, Finset.sum_apply]
    refine norm_sum_le_of_le _ fun p _ ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact (norm_indicator_le_norm_self _ _).trans ((hC p ω).trans (le_abs_self C))
    · simp

@[simp] theorem valueBot_restrictIoi : (V.restrictIoi s hA).valueBot = 0 := (rfl)

theorem value_restrictIoi : (V.restrictIoi s hA).value =
    ∑ p ∈ V.value.support, Finsupp.single (max p.1 s, max p.2 s) (A.indicator (V.value p)) :=
  (rfl)

/-- A sum over the intervals of `V.restrictIoi s hA`, of a function additive in the height, is a sum
over the intervals of `V`. -/
theorem sum_value_restrictIoi {M : Type*} [AddCommMonoid M] {g : ι × ι → (Ω → E) → M}
    (h_zero : ∀ p, g p 0 = 0) (h_add : ∀ p v w, g p (v + w) = g p v + g p w) :
    (V.restrictIoi s hA).value.sum g =
      ∑ p ∈ V.value.support, g (max p.1 s, max p.2 s) (A.indicator (V.value p)) :=
  Finsupp.sum_finsetSum_single_index h_zero h_add

open scoped Classical in
/-- The process of `V.restrictIoi s hA` is `1_{(s, ∞) × A} V`. -/
theorem restrictIoi_apply (t : ι) (ω : Ω) :
    V.restrictIoi s hA t ω = if ω ∈ A ∧ s < t then V t ω else 0 := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  rw [apply_of_ne_bot _ ht, apply_of_ne_bot _ ht]
  refine (V.sum_value_restrictIoi s hA
    (g := fun p v ↦ (Set.Ioc p.1 p.2).indicator (fun _ ↦ v ω) t) (by simp) fun p v w ↦ by
      simp only [Pi.add_apply]; exact congrFun (Set.indicator_add _ _ _) _).trans ?_
  have hmem (p : ι × ι) : t ∈ Set.Ioc (max p.1 s) (max p.2 s) ↔ s < t ∧ t ∈ Set.Ioc p.1 p.2 := by
    simp only [Set.mem_Ioc, max_lt_iff, le_max_iff]
    grind
  split_ifs with h
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Set.indicator_apply, hmem, h.1, h.2, true_and, ite_true]
  · refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp only [Set.indicator_apply, hmem]
    grind

/-- The elementary integral of `1_{(s, ∞) × A} V` is `1_A ((V ●[B] X)_t - (V ●[B] X)_{t ∧ s})`. -/
theorem integral_restrictIoi (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (V.restrictIoi s hA ●[B] X) t ω =
      A.indicator (fun ω ↦ (V ●[B] X) t ω - (V ●[B] X) (min t s) ω) ω := by
  rw [integral_apply]
  refine (V.sum_value_restrictIoi s hA
    (g := fun p v ↦ B (v ω) (X (min p.2 t) ω - X (min p.1 t) ω)) (by simp) (by simp)).trans ?_
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω, integral_apply, ← Finset.sum_sub_distrib, ← map_sub]
    -- moving an endpoint `a` to `a ∨ s` removes the part of the path before `s`
    have hX (a : ι) : X (min (max a s) t) ω =
        X (min a t) ω - X (min a (min t s)) ω + X (min s t) ω := by
      rcases le_total a s with h | h
      · rw [max_eq_right h, min_comm t s, ← min_assoc, min_eq_left h, sub_self, zero_add]
      · rw [max_eq_left h, min_comm t s, min_eq_right ((min_le_left s t).trans h),
          sub_add_cancel]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hX, hX]
    congr 1
    abel
  · simp [Set.indicator_of_notMem hω]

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

omit [LinearOrder ι] [OrderBot ι] in
/-- A sum over the values `u` of `ρ` of functions restricted to `{ρ = u}` has at most one nonzero
term at `ω`, that of `u = ρ ω`. -/
private theorem sum_indicator_eq_coe {M : Type*} [AddCommMonoid M] (f : ι → Ω → M) (ω : Ω) :
    ∑ u ∈ (hfin.preimage WithTop.coe_injective.injOn).toFinset,
      {ω | ρ ω = u}.indicator (f u) ω = (ρ ω).recTopCoe 0 (f · ω) := by
  induction h : ρ ω with
  | top => exact Finset.sum_eq_zero fun u _ ↦ Set.indicator_of_notMem (by simp [h]) _
  | coe u =>
    rw [Finset.sum_eq_single_of_mem u (by simpa using ⟨ω, h⟩) fun v _ hv ↦
      Set.indicator_of_notMem (by simpa [h] using hv.symm) _]
    exact Set.indicator_of_mem h _

open scoped Classical in
/-- The process of `V.stop hρ hfin` is `V` up to time `ρ`, and `0` afterwards. -/
theorem stop_apply (t : ι) (ω : Ω) :
    V.stop hρ hfin t ω = if (t : WithTop ι) ≤ ρ ω then V t ω else 0 := by
  have hterm (u : ι) :
      V.restrictIoi u (hρ.measurableSet_eq_of_countable_range hfin.countable u) t ω =
        {ω | ρ ω = u}.indicator (fun ω ↦ if u < t then V t ω else 0) ω := by
    simp only [restrictIoi_apply, ite_and, Set.indicator_apply]
    split_ifs <;> rfl
  simp only [stop, coe_sub, coe_finsetSum, Pi.sub_apply, Finset.sum_apply, hterm,
    sum_indicator_eq_coe hfin]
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
  simp only [stop, integral_sub_left, integral_finsetSum_left, Pi.sub_apply, Finset.sum_apply,
    integral_restrictIoi, sum_indicator_eq_coe hfin, stoppedProcess]
  induction ρ ω with
  | top => simp
  | coe u =>
    simp only [WithTop.recTopCoe_coe, sub_sub_cancel, ← WithTop.coe_min, WithTop.untopD_coe]

end Stop

end SimpleProcess

end TauCeti
