/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Independent sampling of a finite set

Independent sampling of a finite set `P` at rate `p` is the product measure `P.bernoulliPi p` on
`P → Bool`, of Bernoulli measures each giving `true` probability `p`. A point `x` selects the subset
`P.selected x` of the elements set to `true`, and its mass is the weight
`p ^ #T (1 - p) ^ (#P - #T)` of that subset `T`.

The product is taken over the elements of `P`, so the ambient type needs no countability. Mathlib's
`ProbabilityTheory.setBernoulli` is the same law on `Set α`, but its singleton masses are available
only for countable index types.

## Main definitions

* `Finset.bernoulliPi P p`: independent sampling of `P` at rate `p`.
* `Finset.selected P x`: the subset of `P` selected by `x`.

## Main results

* `Finset.bernoulliPi_real_singleton`: the mass of a point.
* `Finset.bernoulliPi_real_setOf_apply_eq_true`: each element is selected with probability `p`.
* `Finset.bernoulliPi_real_setOf`: the probability of an event about the selected subset, as a sum
  of the masses.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval

namespace Finset

variable {α : Type*}

/-- **Independent sampling of `P` at rate `p`**: the product over the elements of `P` of Bernoulli
measures on `Bool`, each giving `true` probability `p`. -/
noncomputable def bernoulliPi (P : Finset α) (p : I) : Measure (P → Bool) :=
  Measure.pi fun _ => Ber(true, false, p)

/-- Independent sampling is the product of the Bernoulli measures. -/
theorem bernoulliPi_def (P : Finset α) (p : I) :
    bernoulliPi P p = Measure.pi fun _ => Ber(true, false, p) :=
  (rfl)

instance isProbabilityMeasure_bernoulliPi (P : Finset α) (p : I) :
    IsProbabilityMeasure (bernoulliPi P p) := by
  rw [bernoulliPi_def]
  infer_instance

/-- The subset of `P` selected by `x`: the elements `i` with `x i = true`. -/
def selected (P : Finset α) (x : P → Bool) : Finset α :=
  (P.attach.filter fun i => x i).map (Function.Embedding.subtype _)

/-- The selected subset lies in `P`. -/
theorem selected_subset (P : Finset α) (x : P → Bool) : selected P x ⊆ P := by
  intro a ha
  simp only [selected, mem_map, mem_filter, mem_attach, true_and,
    Function.Embedding.coe_subtype] at ha
  obtain ⟨i, -, rfl⟩ := ha
  exact i.property

/-- The selected subset has one element for each coordinate set to `true`. -/
theorem card_selected (P : Finset α) (x : P → Bool) :
    #(selected P x) = #(univ.filter fun i : P => x i = true) := by
  simp [selected, card_map]

/-- **Singleton masses.** Independent sampling gives a point that selects a subset `T` the mass
`p ^ #T (1 - p) ^ (#P - #T)`. -/
@[simp]
theorem bernoulliPi_real_singleton (P : Finset α) (p : I) (x : P → Bool) :
    (bernoulliPi P p).real {x} =
      (p : ℝ) ^ #(selected P x) * (1 - p) ^ (#P - #(selected P x)) := by
  rw [bernoulliPi_def, TauCeti.Probability.measureReal_pi_bernoulliMeasure_singleton (fun _ => p) x,
    prod_ite, prod_const, prod_const, card_selected]
  congr 2
  have h := card_filter_add_card_filter_not (s := (univ : Finset P)) fun i => x i = true
  rw [card_univ, Fintype.card_coe] at h
  omega

/-- Each element is selected with probability `p`. -/
@[simp]
theorem bernoulliPi_real_setOf_apply_eq_true (P : Finset α) (p : I) (i : P) :
    (bernoulliPi P p).real {x | x i = true} = p := by
  rw [bernoulliPi_def]
  exact TauCeti.Probability.measureReal_pi_bernoulliMeasure_eval_eq_true (fun _ => p) i

/-- Membership in the selected subset. -/
@[simp]
theorem mem_selected {P : Finset α} {x : P → Bool} {a : α} :
    a ∈ selected P x ↔ ∃ h : a ∈ P, x ⟨a, h⟩ = true := by
  simp [selected]

/-- Selecting by the indicator of `T ⊆ P` gives `T`. -/
@[simp]
theorem selected_indicator [DecidableEq α] {P T : Finset α} (hT : T ⊆ P) :
    selected P (fun i => decide ((i : α) ∈ T)) = T := by
  ext a
  simp only [mem_selected, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hT h, h⟩⟩

/-- The indicator of the selected subset is the selecting point. -/
theorem indicator_selected [DecidableEq α] (P : Finset α) (x : P → Bool) :
    (fun i : P => decide ((i : α) ∈ selected P x)) = x := by
  funext i
  simp

/-- **Events about the selected subset.** The probability that the selected subset has a property is
the sum of `p ^ #T (1 - p) ^ (#P - #T)` over the subsets `T` of `P` with the property. -/
theorem bernoulliPi_real_setOf (P : Finset α) (p : I) (Q : Finset α → Prop) [DecidablePred Q] :
    (bernoulliPi P p).real {x | Q (selected P x)} =
      ∑ T ∈ P.powerset.filter Q, (p : ℝ) ^ #T * (1 - p) ^ (#P - #T) := by
  classical
  have hset : {x | Q (selected P x)} = ↑(univ.filter fun x : P → Bool => Q (selected P x)) := by
    ext x; simp
  rw [hset, ← sum_measureReal_singleton]
  simp only [bernoulliPi_real_singleton]
  refine sum_bij' (fun x _ => selected P x) (fun T _ => fun i => decide ((i : α) ∈ T))
    (fun x hx => ?_) (fun T hT => ?_) (fun x _ => indicator_selected P x)
    (fun T hT => selected_indicator (mem_powerset.1 (mem_filter.1 hT).1)) (fun _ _ => rfl)
  · exact mem_filter.2 ⟨mem_powerset.2 (selected_subset P x), (mem_filter.1 hx).2⟩
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [selected_indicator (mem_powerset.1 (mem_filter.1 hT).1)]
    exact (mem_filter.1 hT).2

end Finset
