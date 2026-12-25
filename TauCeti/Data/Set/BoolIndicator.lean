/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.BoolIndicator

/-!
# Boolean indicators of preimages, and Boolean functions as sets

A Boolean function `ω : α → Bool` is determined by its set `{a | ω a = true}`, and every set
`M` arises this way from `a ↦ decide (a ∈ M)`. Consequently finitely many sets satisfying a
predicate `P` give finitely many Boolean functions whose sets satisfy `P`, and a sum over those
sets is a sum over those functions.

## Main statements

* `Set.setOf_ne_eq_symmDiff`: two Boolean functions disagree on the symmetric difference of their
  sets.
* `TauCeti.setOf_eq_true_injective`: `ω ↦ {a | ω a = true}` is injective.
* `TauCeti.setOf_decide_mem_eq` and `TauCeti.filter_decide_mem_eq`: the set, respectively
  finset, of `a ↦ decide (a ∈ M)` is `M`.
* `TauCeti.decide_notMem_lt_decide_notMem_iff`: in the order `false < true`, the Boolean function
  `a ↦ decide (a ∉ s)` is smaller at `a` than at `b` exactly when `a ∈ s` and `b ∉ s`.
* `TauCeti.equivSetOfEqTrue`: the Boolean functions whose sets satisfy `P` correspond to the sets
  satisfying `P`.
* `TauCeti.finite_setOf_setOf_eq_true`: finitely many sets satisfying `P` give finitely many
  Boolean functions whose sets satisfy `P`.
* `TauCeti.finsum_mem_setOf_eq_sum_setOf_eq_true`: a sum over finitely many sets as a sum over
  their Boolean functions.
* `TauCeti.sum_filter_toFinset_eq_sum_filter_setOf_eq_true`: the same for the sets among them that
  satisfy a second predicate `Q`, with finite sums on both sides.
* `Disjoint.separates_of_select_notMem`: a Boolean selector for the complements of two disjoint
  sets separates them.
-/

public section

namespace Set

variable {X : Type*}

/-- The Boolean indicator of a preimage is the original indicator composed with the map. -/
theorem boolIndicator_preimage {Y : Type*} (f : X → Y) (s : Set Y) :
    (f ⁻¹' s).boolIndicator = s.boolIndicator ∘ f := rfl

open scoped symmDiff in
/-- The set where two Boolean functions disagree is the symmetric difference of the sets where they
are `true`. -/
theorem setOf_ne_eq_symmDiff (a b : X → Bool) :
    {x | a x ≠ b x} = {x | a x = true} ∆ {x | b x = true} := by
  ext x
  simp only [mem_ofPred_eq, mem_symmDiff]
  cases a x <;> cases b x <;> decide

end Set

namespace TauCeti

variable {α : Type*}

/-- A Boolean function `ω : α → Bool` is determined by its set `{a | ω a = true}`. -/
theorem setOf_eq_true_injective :
    Function.Injective fun ω : α → Bool => {a | ω a = true} := fun ω ω' h =>
  funext fun a => by simpa using Set.ext_iff.1 h a

/-- The set of the Boolean function `a ↦ decide (a ∈ M)` is `M`. -/
theorem setOf_decide_mem_eq (M : Set α) [DecidablePred (· ∈ M)] :
    {a | decide (a ∈ M) = true} = M := by
  ext a
  simp

/-- The finset of the Boolean function `a ↦ decide (a ∈ S)` is `S`. -/
theorem filter_decide_mem_eq [Fintype α] [DecidableEq α] (S : Finset α) :
    ({a | decide (a ∈ S) = true} : Finset α) = S := by
  ext a
  simp

/-- For the labelling `i ↦ decide (i ∉ s)`, the label of `a` is smaller than that of `b` exactly
when `a ∈ s` and `b ∉ s`. -/
theorem decide_notMem_lt_decide_notMem_iff {s : Set α} [DecidablePred (· ∈ s)] {a b : α} :
    decide (a ∉ s) < decide (b ∉ s) ↔ a ∈ s ∧ b ∉ s := by
  simp [Bool.lt_iff]

open Classical in
/-- The Boolean functions `ω : α → Bool` whose sets `{a | ω a = true}` satisfy `P` correspond to
the sets satisfying `P`, via `ω ↦ {a | ω a = true}` with inverse `M ↦ (a ↦ decide (a ∈ M))`. -/
noncomputable def equivSetOfEqTrue (P : Set α → Prop) :
    {ω : α → Bool // P {a | ω a = true}} ≃ {M : Set α // P M} where
  toFun ω := ⟨{a | ω.val a = true}, ω.property⟩
  invFun M := ⟨fun a => decide (a ∈ M.val), (setOf_decide_mem_eq M.val).symm ▸ M.property⟩
  left_inv ω := Subtype.ext (funext fun a => by simp)
  right_inv M := Subtype.ext (setOf_decide_mem_eq M.val)

@[simp] theorem coe_equivSetOfEqTrue_apply (P : Set α → Prop)
    (ω : {ω : α → Bool // P {a | ω a = true}}) :
    (equivSetOfEqTrue P ω : Set α) = {a | ω.val a = true} :=
  (rfl)

@[simp] theorem coe_equivSetOfEqTrue_symm_apply (P : Set α → Prop) (M : {M : Set α // P M})
    [DecidablePred (· ∈ M.val)] :
    ((equivSetOfEqTrue P).symm M : α → Bool) = fun a => decide (a ∈ M.val) :=
  setOf_eq_true_injective <| by
    simp only
    rw [setOf_decide_mem_eq, ← coe_equivSetOfEqTrue_apply, Equiv.apply_symm_apply]

/-- If finitely many sets satisfy `P`, then finitely many Boolean functions `ω : α → Bool` have a
set `{a | ω a = true}` satisfying `P`. -/
theorem finite_setOf_setOf_eq_true {P : Set α → Prop} (h : {M | P M}.Finite) :
    {ω : α → Bool | P {a | ω a = true}}.Finite :=
  h.preimage setOf_eq_true_injective.injOn

/-- A sum over the finitely many sets satisfying `P`, as a sum over the Boolean functions whose
sets satisfy `P`. -/
theorem finsum_mem_setOf_eq_sum_setOf_eq_true {β : Type*} [AddCommMonoid β]
    {P : Set α → Prop} (h : {M | P M}.Finite) (g : Set α → β) :
    ∑ᶠ M ∈ {M | P M}, g M =
      ∑ ω ∈ (finite_setOf_setOf_eq_true h).toFinset, g {a | ω a = true} := by
  classical
  rw [← finsum_mem_eq_finite_toFinset_sum]
  refine (finsum_mem_eq_of_bijOn (fun ω : α → Bool => {a | ω a = true})
    ⟨fun ω hω => hω, setOf_eq_true_injective.injOn,
      fun M hM => ⟨fun a => decide (a ∈ M), ?_, setOf_decide_mem_eq M⟩⟩ fun _ _ => rfl).symm
  rw [Set.mem_ofPred_eq, setOf_decide_mem_eq]
  exact hM

/-- A sum over those of the finitely many sets satisfying `P` that also satisfy `Q`, as a sum over
the Boolean functions whose sets satisfy `P` and `Q`. -/
theorem sum_filter_toFinset_eq_sum_filter_setOf_eq_true {β : Type*} [AddCommMonoid β]
    {P : Set α → Prop} (h : {M | P M}.Finite) (Q : Set α → Prop) [DecidablePred Q]
    (g : Set α → β) :
    ∑ M ∈ h.toFinset with Q M, g M =
      ∑ ω ∈ (finite_setOf_setOf_eq_true h).toFinset with Q {a | ω a = true},
        g {a | ω a = true} := by
  rw [Finset.sum_filter, Finset.sum_filter, ← finsum_mem_eq_finite_toFinset_sum,
    finsum_mem_setOf_eq_sum_setOf_eq_true h fun M => if Q M then g M else 0]

end TauCeti

/-- A Boolean selector for the complements of two disjoint sets `A` and `B` takes value `true` on
`A` and `false` on `B`. -/
theorem Disjoint.separates_of_select_notMem {α : Type*} {A B : Set α} {g : α → Bool}
    (hAB : Disjoint A B) (hsel : ∀ a, (a ∉ A ∨ a ∉ B) → if g a then a ∉ B else a ∉ A) :
    (∀ a ∈ A, g a = true) ∧ (∀ a ∈ B, g a = false) := by
  refine ⟨fun a haA => ?_, fun a haB => ?_⟩
  · have hres := hsel a (Or.inr (Set.disjoint_left.1 hAB haA))
    cases hval : g a <;> simp_all
  · have hres := hsel a (Or.inl (Set.disjoint_right.1 hAB haB))
    cases hval : g a <;> simp_all
