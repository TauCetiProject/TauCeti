/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Setoid.Basic

/-!
# Finiteness of the lattice of equivalence relations

On a finite type there are finitely many equivalence relations, and conversely a locally finite
lattice `Setoid α` forces `α` to be finite. The converse uses the relations `ker` of
`fun x => if x = b then c else x`, which identify a fixed `b` with `c` and nothing else; they are
pairwise distinct as `c` varies, each has `Nat.card α - 1` classes when `c ≠ b`, and together
with `⊥` they are the relations meeting the relation with the classes `{b}ᶜ` and `{b}` in `⊥`.

## Main declarations

* `Setoid.finite`: `Finite (Setoid α)` for finite `α`.
* `Setoid.ker_ite_rel`: the relation identifying `b` with `c` relates `b` and `c`.
* `Setoid.ker_ite_injective`: `c ↦ ker fun x => if x = b then c else x` is injective.
* `Setoid.card_quotient_ker_ite`: identifying `b` with some `c ≠ b` leaves `Nat.card α - 1`
  classes.
* `Setoid.locallyFiniteOrderOfFinite`: the locally finite order structure on `Setoid α` for
  finite `α`, with noncomputably chosen intervals.
* `Setoid.inf_ker_eq_self_eq_bot_iff`: the relations `y` with `y ⊓ ker (· = b) = ⊥` are `⊥` and the
  relations identifying `b` with one `c ≠ b`.
* `Setoid.finite_of_locallyFiniteOrder`: a locally finite `Setoid α` forces `α` to be finite.
-/

public section

namespace Setoid

variable {α : Type*}

/-- On a finite type there are finitely many equivalence relations. -/
instance finite [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α => (⇑r : α → α → Prop)) fun _ _ h =>
    eq_iff_rel_eq.2 h

/-- On a finite type the lattice of equivalence relations is locally finite, with noncomputably
chosen intervals. This is not an instance, so that it does not compete with other
`LocallyFiniteOrder (Setoid α)` instances. -/
@[instance_reducible]
noncomputable def locallyFiniteOrderOfFinite [Finite α] : LocallyFiniteOrder (Setoid α) :=
  LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _

/-- The equivalence relation identifying `b` with `c` (and nothing else) relates `b` and `c`. -/
theorem ker_ite_rel [DecidableEq α] (b c : α) :
    (ker fun x => if x = b then c else x) b c := by
  by_cases hcb : c = b <;> simp [ker_def, hcb]

/-- The equivalence relations identifying a fixed `b` with `c` (and nothing else) are pairwise
distinct as `c` varies. -/
theorem ker_ite_injective [DecidableEq α] (b : α) :
    Function.Injective fun c => ker fun x => if x = b then c else x := by
  intro c c' h
  have h1 := ker_ite_rel b c
  have h2 := ker_ite_rel b c'
  dsimp only at h
  rw [h] at h1
  rw [← h] at h2
  simp only [ker_def, ↓reduceIte] at h1 h2
  split_ifs at h1 h2 with hc hc'
  · rw [hc, hc']
  · exact h2
  · exact h1.symm
  · exact h1.symm

/-- Identifying `b` with some `c ≠ b` leaves `Nat.card α - 1` classes. -/
theorem card_quotient_ker_ite [DecidableEq α] {b c : α} (hcb : c ≠ b) :
    Nat.card (Quotient (ker fun x => if x = b then c else x)) = Nat.card α - 1 := by
  have hrange : Set.range (fun x => if x = b then c else x) = {b}ᶜ := by
    ext x
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hx => ⟨x, by simp [hx]⟩⟩
    rintro ⟨z, rfl⟩
    split_ifs <;> assumption
  rw [Nat.card_congr (quotientKerEquivRange _), hrange, Nat.card_coe_set_eq,
    Set.ncard_compl _ (Set.finite_singleton b), Set.ncard_singleton]

/-- The equivalence relations `y` that meet the relation with the two classes `{b}ᶜ` and `{b}`
in `⊥` are `⊥` and the relations whose only nontrivial class is `{b, c}` for some `c ≠ b`. -/
theorem inf_ker_eq_self_eq_bot_iff [DecidableEq α] (b : α) (y : Setoid α) :
    y ⊓ ker (· = b) = ⊥ ↔ y = ⊥ ∨ ∃ c ≠ b, y = ker fun x => if x = b then c else x := by
  have hiff : y ⊓ ker (· = b) = ⊥ ↔ ∀ x z, y x z → (x = b ↔ z = b) → x = z := by
    simp only [← le_bot_iff, le_def, inf_iff_and, ker_def, eq_iff_iff, and_imp]
  rw [hiff]
  constructor
  · intro h
    by_cases hy : y = ⊥
    · exact Or.inl hy
    right
    -- A pair of distinct related elements contains `b`; call the other one `c`.
    obtain ⟨x, z, hxz, hne⟩ : ∃ x z, y x z ∧ x ≠ z := by
      by_contra! H
      exact hy (le_bot_iff.1 fun {u v} huv => by simpa using H u v huv)
    obtain ⟨c, hcb, hbc⟩ : ∃ c ≠ b, y b c := by
      by_cases hx : x = b
      · subst hx
        exact ⟨z, fun hz => hne hz.symm, hxz⟩
      · have hz : z = b := by_contra fun hz => hne (h x z hxz (iff_of_false hx hz))
        subst hz
        exact ⟨x, hx, y.symm' hxz⟩
    refine ⟨c, hcb, ext fun u v => ?_⟩
    simp only [ker_def]
    constructor
    · intro huv
      split_ifs with hu hv hv
      · rfl
      · subst hu
        exact h c v (y.trans' (y.symm' hbc) huv) (iff_of_false hcb hv)
      · subst hv
        exact h u c (y.trans' huv hbc) (iff_of_false hu hcb)
      · exact h u v huv (iff_of_false hu hv)
    · intro huv
      split_ifs at huv with hu hv hv
      · rw [hu, hv]
      · rw [hu, ← huv]
        exact hbc
      · rw [hv, huv]
        exact y.symm' hbc
      · rw [huv]
  · rintro (rfl | ⟨c, -, rfl⟩) x z hxz hb
    · exact hxz
    · simp only [ker_def] at hxz
      split_ifs at hxz with hx hz hz
      · rw [hx, hz]
      · exact absurd (hb.1 hx) hz
      · exact absurd (hb.2 hz) hx
      · exact hxz

/-- If the lattice of equivalence relations on `α` is locally finite, then `α` is finite. -/
theorem finite_of_locallyFiniteOrder [LocallyFiniteOrder (Setoid α)] : Finite α := by
  classical
  obtain hα | ⟨⟨b⟩⟩ := isEmpty_or_nonempty α
  · infer_instance
  have : Finite (Setoid α) := by
    have := (Set.finite_Icc (⊥ : Setoid α) ⊤).to_subtype
    exact Finite.of_injective (fun s : Setoid α => (⟨s, bot_le, le_top⟩ : Set.Icc (⊥ : Setoid α) ⊤))
      fun s t h => congrArg Subtype.val h
  exact Finite.of_injective _ (ker_ite_injective b)

end Setoid
