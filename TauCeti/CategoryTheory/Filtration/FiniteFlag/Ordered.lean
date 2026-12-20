/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Retract
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Rigid
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Separation
import Mathlib.Order.Preorder.Finite

/-!
# Summands of flags with ordered factors

Suppose the factors have local endomorphism rings, nonzero maps go weakly up a preorder,
and nonsplit extensions go strictly up. Then the filtered objects are closed under
retracts in an idempotent complete exact category. Only the finite set of labels used
in a given flag needs to be considered.

The induction removes all maximal labels together. Separation gives a subobject
filtered by maximal factors. Its maps to the remaining quotient vanish, so every
projector preserves it. Its own flag splits because no maximal label has a strict
successor among the labels in use.

See J. E. Pérez Terrazas, *A note on homological systems*, Propositions 0.6–0.7
and Corollary 0.8(3).
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

/-- Allowing isomorphic copies of factors does not change the filtered objects. -/
theorem hasFiniteFlag_isoClosure (P : ObjectProperty C) :
    E.hasFiniteFlag P.isoClosure = E.hasFiniteFlag P :=
  le_antisymm (hasFiniteFlag_le (E.isExtensionClosed_hasFiniteFlag P)
    ((P.isoClosure_le_iff _).mpr (E.le_hasFiniteFlag P)))
    (E.hasFiniteFlag_monotone P.le_isoClosure)

variable [IsIdempotentComplete C]

/-- A union of two families inherits summand closure of flags when maps and first
extensions from the first family to the second vanish. -/
theorem isStableUnderRetracts_hasFiniteFlag_sup (P Q : ObjectProperty C)
    [(E.hasFiniteFlag P).IsStableUnderRetracts] [(E.hasFiniteFlag Q).IsStableUnderRetracts]
    (ho : ∀ ⦃X Y : C⦄, P X → Q Y → ∀ f : X ⟶ Y, f = 0)
    (hs : ∀ {S : ShortComplex C}, E.Conflation S → P S.X₃ → Q S.X₁ → Nonempty S.Splitting) :
    (E.hasFiniteFlag (P ⊔ Q)).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    obtain ⟨A, B, i, p, w, h, hA, hB⟩ := hY.exists_conflation_of_sup hs
    obtain ⟨U, V, j, q, v, h', ⟨a⟩, ⟨b⟩⟩ :=
      E.exists_conflation_retract h r (hA.hom_eq_zero_of_factors hB ho _)
    exact (E.isExtensionClosed_hasFiniteFlag _).prop_X₂ h'
      (E.hasFiniteFlag_monotone le_sup_left _ ((E.hasFiniteFlag P).prop_of_retract a hA))
      (E.hasFiniteFlag_monotone le_sup_right _ ((E.hasFiniteFlag Q).prop_of_retract b hB))

variable {I : Type*} (Θ : I → C)

private def factorsIn (s : Finset I) : ObjectProperty C := fun X ↦ ∃ i ∈ s, Θ i = X

variable [Preorder I]
  (hl : ∀ i, IsLocalRing (End (Θ i)))
  (ho : ∀ i j, ¬ i ≤ j → ∀ f : Θ i ⟶ Θ j, f = 0)
  (hs : ∀ i j, ¬ i < j → ∀ {M : C} {a : Θ j ⟶ M} {b : M ⟶ Θ i} {w : a ≫ b = 0},
    E.Conflation (ShortComplex.mk a b w) → Nonempty (ShortComplex.mk a b w).Splitting)

include hl hs in
private theorem stable_maximal (s t : Finset I) (ht : ∀ i ∈ t, Maximal (· ∈ s) i) :
    (E.hasFiniteFlag (factorsIn Θ t)).IsStableUnderRetracts := by
  refine E.isStableUnderRetracts_hasFiniteFlag_of_rigid _ ?_ ?_
  · rintro _ ⟨i, -, rfl⟩
    exact hl i
  · rintro @⟨A, M, B, a, b, w⟩ h ⟨i, hi, rfl⟩ hA
    refine hA.splitting ?_ h
    rintro X Y f g v hv ⟨j, hj, rfl⟩
    exact hs i j (fun hij ↦ hij.not_ge ((ht i hi).2 (ht j hj).1 hij.le)) hv

include hl ho hs in
private theorem stable_factorsIn (s : Finset I) :
    (E.hasFiniteFlag (factorsIn Θ s)).IsStableUnderRetracts := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨k, hk⟩ := s.exists_maximal h
      let t := s.filter (Maximal (· ∈ s))
      let u := s.filter (fun i ↦ ¬ Maximal (· ∈ s) i)
      have ht (i) (hi : i ∈ t) := (Finset.mem_filter.mp hi).2
      have := E.stable_maximal Θ hl hs s t ht
      have := ih u (Finset.filter_ssubset.mpr ⟨k, hk.1, not_not.mpr hk⟩)
      have eq : factorsIn Θ s = factorsIn Θ t ⊔ factorsIn Θ u := by
        ext X
        change (∃ i ∈ s, Θ i = X) ↔ (∃ i ∈ t, Θ i = X) ∨ ∃ i ∈ u, Θ i = X
        simp only [t, u, Finset.mem_filter, ← exists_or]
        exact exists_congr fun i ↦ by tauto
      rw [eq]
      refine E.isStableUnderRetracts_hasFiniteFlag_sup _ _ ?_ ?_
      · rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
        obtain ⟨hjs, hj'⟩ := Finset.mem_filter.mp hj
        exact ho i j fun hij ↦ hj' ⟨hjs, fun l hl h ↦
          ((ht i hi).2 hl (hij.trans h)).trans hij⟩
      · rintro @⟨A, M, B, a, b, w⟩ hS ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
        exact hs i j (fun hij ↦ hij.not_ge ((ht i hi).2 (Finset.mem_filter.mp hj).1 hij.le)) hS
    · exact E.stable_maximal Θ hl hs s s fun i hi ↦ (h ⟨i, hi⟩).elim

include hl ho hs in
/-- Flags by a preordered family of objects with local endomorphism rings are closed
under retracts if nonzero maps go weakly up and nonsplit extensions strictly up.
Neither finiteness of the preorder nor pairwise nonisomorphism is needed. -/
theorem isStableUnderRetracts_hasFiniteFlag_of_ordered :
    (E.hasFiniteFlag (ObjectProperty.ofObj Θ)).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    classical
    obtain ⟨n, ⟨F⟩⟩ := (E.prop_hasFiniteFlag_iff _ _).mp hY
    choose j hj using fun i ↦ (ObjectProperty.ofObj_iff Θ _).mp (F.factor i)
    let s := Finset.univ.image j
    have := E.stable_factorsIn Θ hl ho hs s
    have h : E.hasFiniteFlag (factorsIn Θ s) Y :=
      F.hasFiniteFlag_of_factors fun i ↦ E.le_hasFiniteFlag _ _
        ⟨j i, Finset.mem_image_of_mem j (Finset.mem_univ _), hj i⟩
    refine E.hasFiniteFlag_monotone ?_ _ ((E.hasFiniteFlag _).prop_of_retract r h)
    rintro _ ⟨i, -, rfl⟩
    exact ⟨i⟩

end TauCeti.ExactStructure
