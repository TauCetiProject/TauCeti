/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.NegationClosed
public import TauCeti.ModelTheory.Infinitary.Subst.Bounds
import Mathlib.ModelTheory.Encoding

/-!
# Substitution-closed fragments of `L_{ω₁ω}`

A fragment of `L_{ω₁ω}` is **substitution-closed** when substituting terms for the bound positions
of a member (`BoundedFormulaInf.substBounds`) gives a member. Relabelling of bound positions
(`BoundedFormulaInf.mapBound`) is substitution of bound positions for bound positions, so a
substitution-closed fragment is also closed under relabelling.

The **negation-substitution closure** of a fragment `A` is the least fragment containing `A` that
is both negation-closed and substitution-closed: the closure of `A` under negation and
substitution of terms. Like `FirstOrder.Language.Fragment.negationClosure`, it is a
`ClosureOperator` on fragments, built with `ClosureOperator.ofCompletePred`; the closure of a set
`S` of formulas is that of `generated S`. Leastness, monotonicity and idempotence come from the
`ClosureOperator` API.

Unlike negation, substitution introduces terms, so the negation-substitution closure of a countable
fragment is countable over a language with countably many function symbols. That hypothesis cannot
be dropped: over uncountably many constant symbols, substituting each constant into `x₀ = x₀`
gives uncountably many sentences. No hypothesis on the relation symbols is needed. Countability
comes from `FirstOrder.Language.Fragment.exists_countable_closed`, applied to the operation
sending a formula to its negation and its substitution instances.

## Main definitions

* `FirstOrder.Language.Fragment.SubstClosed`: a fragment closed under substitution of terms for
  bound positions.
* `FirstOrder.Language.Fragment.negationSubstClosure`: the closure operator sending a fragment to
  the least negation-closed, substitution-closed fragment containing it.

## Main results

* `FirstOrder.Language.Fragment.SubstClosed.mapBound_mem`: a substitution-closed fragment is closed
  under relabelling of bound positions.
* `FirstOrder.Language.Fragment.isClosed_negationSubstClosure`: the closed fragments are the
  negation-closed, substitution-closed ones.
* `FirstOrder.Language.Fragment.negationSubstClosure_bot`: the closure of the empty fragment is
  empty.
* `FirstOrder.Language.Fragment.negationSubstClosure_countable`: over a language with countably many
  function symbols, a countable fragment has a countable negation-substitution closure.
-/

public section

universe u v

namespace FirstOrder.Language.Fragment

open BoundedFormulaInf

variable {L : Language.{u, v}}

/-- A fragment is **substitution-closed** when substituting terms for the bound positions of a
member gives a member. -/
structure SubstClosed (A : Fragment L) : Prop where
  /-- Substituting terms for the bound positions of a member gives a member. -/
  substBounds_mem {m k : ℕ} {φ : L.BoundedFormulaω Empty m} (σ : Fin m → L.Term (Empty ⊕ Fin k)) :
    (⟨m, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A →
      (⟨k, φ.substBounds σ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A

/-- A substitution-closed fragment is closed under relabelling of bound positions. -/
theorem SubstClosed.mapBound_mem {A : Fragment L} (hA : A.SubstClosed) {m k : ℕ}
    {φ : L.BoundedFormulaω Empty m} (f : Fin m → Fin k)
    (h : (⟨m, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    (⟨k, φ.mapBound f⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A := by
  rw [mapBound_eq_substBounds]
  exact hA.substBounds_mem _ h

/-- The empty fragment is substitution-closed. -/
theorem substClosed_bot : (⊥ : Fragment L).SubstClosed :=
  ⟨fun _ h => absurd h (notMem_bot _)⟩

/-- An intersection of substitution-closed fragments is substitution-closed. -/
theorem SubstClosed.sInf {𝒜 : Set (Fragment L)} (h : ∀ A ∈ 𝒜, A.SubstClosed) :
    (sInf 𝒜).SubstClosed :=
  ⟨fun σ hφ => mem_sInf.2 fun A hA => (h A hA).substBounds_mem σ (mem_sInf.1 hφ A hA)⟩

/-- The **negation-substitution closure** of a fragment: the least negation-closed,
substitution-closed fragment containing it. It is built with Mathlib's
`ClosureOperator.ofCompletePred`, and leastness, monotonicity and idempotence come from the
`ClosureOperator` API. -/
def negationSubstClosure : ClosureOperator (Fragment L) :=
  .ofCompletePred (fun A => A.NegationClosed ∧ A.SubstClosed) fun _ h =>
    ⟨NegationClosed.sInf fun A hA => (h A hA).1, SubstClosed.sInf fun A hA => (h A hA).2⟩

/-- The closed fragments of the negation-substitution closure are the negation-closed,
substitution-closed ones. -/
@[simp]
theorem isClosed_negationSubstClosure {A : Fragment L} :
    negationSubstClosure.IsClosed A ↔ A.NegationClosed ∧ A.SubstClosed :=
  Iff.rfl

/-- The negation-substitution closure is negation-closed. -/
theorem negationClosed_negationSubstClosure (A : Fragment L) :
    (negationSubstClosure A).NegationClosed :=
  (isClosed_negationSubstClosure.1 (negationSubstClosure.isClosed_closure A)).1

/-- The negation-substitution closure is substitution-closed. -/
theorem substClosed_negationSubstClosure (A : Fragment L) :
    (negationSubstClosure A).SubstClosed :=
  (isClosed_negationSubstClosure.1 (negationSubstClosure.isClosed_closure A)).2

/-- A formula belongs to the negation-substitution closure of `A` exactly when it belongs to every
negation-closed, substitution-closed fragment containing `A`. -/
theorem mem_negationSubstClosure {A : Fragment L} {p : Σ n, L.BoundedFormulaω Empty n} :
    p ∈ negationSubstClosure A ↔
      ∀ B : Fragment L, B.NegationClosed → B.SubstClosed → A ≤ B → p ∈ B :=
  ⟨fun hp _ hB hB' hAB => negationSubstClosure.closure_min hAB
      (isClosed_negationSubstClosure.2 ⟨hB, hB'⟩) hp,
    fun h => h _ (negationClosed_negationSubstClosure A) (substClosed_negationSubstClosure A)
      (negationSubstClosure.le_closure A)⟩

/-- The negation-substitution closure of the empty fragment is empty. -/
@[simp]
theorem negationSubstClosure_bot : negationSubstClosure (⊥ : Fragment L) = ⊥ :=
  (isClosed_negationSubstClosure.2 ⟨negationClosed_bot, substClosed_bot⟩).closure_eq

/-! ### Countability of the negation-substitution closure -/

/-- **Countability.** Over a language with countably many function symbols, the
negation-substitution closure of a countable fragment is countable. Each formula has countably many
substitution instances, since there are countably many terms, so the fragment lies in a countable
fragment closed under negation and substitution (`exists_countable_closed`). No hypothesis on the
relation symbols is needed. -/
theorem negationSubstClosure_countable [Countable (Σ l, L.Functions l)] {A : Fragment L}
    (hA : (A : Set (Σ n, L.BoundedFormulaω Empty n)).Countable) :
    ((negationSubstClosure A : Fragment L) : Set (Σ n, L.BoundedFormulaω Empty n)).Countable := by
  obtain ⟨B, hAB, hB, hc⟩ := exists_countable_closed
    (next := fun p => Set.insert (⟨p.1, p.2.not⟩ : Σ n, L.BoundedFormulaω Empty n)
      (Set.range fun kσ : Σ k, Fin p.1 → L.Term (Empty ⊕ Fin k) =>
        (⟨kσ.1, p.2.substBounds kσ.2⟩ : Σ n, L.BoundedFormulaω Empty n)))
    (fun _ => (Set.countable_range _).insert _) hA
  exact hc.mono (SetLike.coe_subset_coe.2 (negationSubstClosure.closure_min
    (SetLike.coe_subset_coe.1 hAB) (isClosed_negationSubstClosure.2
      ⟨⟨fun h => hB _ h (Set.mem_insert _ _)⟩,
        ⟨fun σ h => hB _ h (Set.mem_insert_of_mem _ ⟨⟨_, σ⟩, rfl⟩)⟩⟩)))

end FirstOrder.Language.Fragment
