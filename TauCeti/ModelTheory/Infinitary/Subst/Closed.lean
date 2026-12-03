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

The **negation-substitution closure** of a set `S` of formulas is the least fragment containing `S`
that is both negation-closed and substitution-closed: the closure of `S` under components, negation
and substitution of terms. Unlike negation, substitution introduces terms, so the
negation-substitution closure of a countable set is countable over a language with countably many
function symbols. That hypothesis cannot be dropped: over uncountably many constant symbols,
substituting each constant into `x₀ = x₀` gives uncountably many sentences. No hypothesis on the
relation symbols is needed.

The closure and its API follow `FirstOrder.Language.Fragment.negationClosure`, and both
countability theorems come from `FirstOrder.Language.Fragment.exists_countable_closed`, applied to
the operation sending a formula to its negation and, here, to its substitution instances.

## Main definitions

* `FirstOrder.Language.Fragment.SubstClosed`: a fragment closed under substitution of terms for
  bound positions.
* `FirstOrder.Language.Fragment.negationSubstClosure`: the least negation-closed,
  substitution-closed fragment containing a set of formulas.

## Main results

* `FirstOrder.Language.Fragment.SubstClosed.mapBound_mem`: a substitution-closed fragment is closed
  under relabelling of bound positions.
* `FirstOrder.Language.Fragment.negationSubstClosure_le_iff`: leastness of the
  negation-substitution closure.
* `FirstOrder.Language.Fragment.negationSubstClosure_empty`: the closure of the empty set is the
  empty fragment.
* `FirstOrder.Language.Fragment.negationSubstClosure_mono` and
  `FirstOrder.Language.Fragment.SubstClosed.negationSubstClosure_eq`: monotonicity, and the closure
  of a negation-closed, substitution-closed fragment is itself.
* `FirstOrder.Language.Fragment.negationSubstClosure_countable`: over a language with countably many
  function symbols, a countable set has a countable negation-substitution closure.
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

/-- The **negation-substitution closure** of a set of formulas: the least fragment containing it
that is negation-closed and substitution-closed. -/
def negationSubstClosure (S : Set (Σ n, L.BoundedFormulaω Empty n)) : Fragment L :=
  sInf {A | A.NegationClosed ∧ A.SubstClosed ∧ S ⊆ A}

/-- A formula belongs to the negation-substitution closure of `S` exactly when it belongs to every
negation-closed, substitution-closed fragment containing `S`. -/
theorem mem_negationSubstClosure {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    {p : Σ n, L.BoundedFormulaω Empty n} :
    p ∈ negationSubstClosure S ↔
      ∀ A : Fragment L, A.NegationClosed → A.SubstClosed → S ⊆ A → p ∈ A := by
  simp [negationSubstClosure, and_imp]

/-- The generators belong to the negation-substitution closure. -/
theorem subset_negationSubstClosure (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    S ⊆ negationSubstClosure (L := L) S :=
  fun _ hp => mem_negationSubstClosure.2 fun _ _ _ hS => hS hp

/-- The negation-substitution closure is negation-closed. -/
theorem negationClosed_negationSubstClosure (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    (negationSubstClosure S).NegationClosed :=
  ⟨fun h => mem_negationSubstClosure.2 fun A hA hA' hS =>
    hA.not_mem (mem_negationSubstClosure.1 h A hA hA' hS)⟩

/-- The negation-substitution closure is substitution-closed. -/
theorem substClosed_negationSubstClosure (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    (negationSubstClosure S).SubstClosed :=
  ⟨fun σ h => mem_negationSubstClosure.2 fun A hA hA' hS =>
    hA'.substBounds_mem σ (mem_negationSubstClosure.1 h A hA hA' hS)⟩

/-- **Leastness.** The negation-substitution closure of `S` lies below a negation-closed,
substitution-closed fragment exactly when `S` does. -/
theorem negationSubstClosure_le_iff {S : Set (Σ n, L.BoundedFormulaω Empty n)} {A : Fragment L}
    (hA : A.NegationClosed) (hA' : A.SubstClosed) : negationSubstClosure S ≤ A ↔ S ⊆ A :=
  ⟨fun h => (subset_negationSubstClosure S).trans (SetLike.coe_subset_coe.2 h),
    fun h => sInf_le ⟨hA, hA', h⟩⟩

/-- The negation-substitution closure is monotone. -/
theorem negationSubstClosure_mono {S T : Set (Σ n, L.BoundedFormulaω Empty n)} (h : S ⊆ T) :
    negationSubstClosure S ≤ negationSubstClosure (L := L) T :=
  (negationSubstClosure_le_iff (negationClosed_negationSubstClosure T)
    (substClosed_negationSubstClosure T)).2 (h.trans (subset_negationSubstClosure T))

/-- The negation-substitution closure of the empty set is the empty fragment. -/
@[simp]
theorem negationSubstClosure_empty :
    negationSubstClosure (∅ : Set (Σ n, L.BoundedFormulaω Empty n)) = ⊥ :=
  le_bot_iff.1 ((negationSubstClosure_le_iff negationClosed_bot
    ⟨fun _ h => (notMem_bot _ h).elim⟩).2 (Set.empty_subset _))

/-- A negation-closed, substitution-closed fragment is its own negation-substitution closure. -/
theorem SubstClosed.negationSubstClosure_eq {A : Fragment L} (hA : A.NegationClosed)
    (hA' : A.SubstClosed) :
    negationSubstClosure (A : Set (Σ n, L.BoundedFormulaω Empty n)) = A :=
  le_antisymm ((negationSubstClosure_le_iff hA hA').2 subset_rfl) (subset_negationSubstClosure _)

/-! ### Countability of the negation-substitution closure -/

/-- **Countability.** Over a language with countably many function symbols, the
negation-substitution closure of a countable set of formulas is countable. Each formula has
countably many substitution instances, since there are countably many terms, so the set lies in a
countable fragment closed under negation and substitution (`exists_countable_closed`). No
hypothesis on the relation symbols is needed. -/
theorem negationSubstClosure_countable [Countable (Σ l, L.Functions l)]
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (hS : S.Countable) :
    ((negationSubstClosure S : Fragment L) : Set (Σ n, L.BoundedFormulaω Empty n)).Countable := by
  obtain ⟨A, hSA, hA, hc⟩ := exists_countable_closed
    (next := fun p => Set.insert (⟨p.1, p.2.not⟩ : Σ n, L.BoundedFormulaω Empty n)
      (Set.range fun kσ : Σ k, Fin p.1 → L.Term (Empty ⊕ Fin k) =>
        (⟨kσ.1, p.2.substBounds kσ.2⟩ : Σ n, L.BoundedFormulaω Empty n)))
    (fun _ => (Set.countable_range _).insert _) hS
  exact hc.mono (SetLike.coe_subset_coe.2 ((negationSubstClosure_le_iff
    ⟨fun h => hA _ h (Set.mem_insert _ _)⟩
    ⟨fun σ h => hA _ h (Set.mem_insert_of_mem _ ⟨⟨_, σ⟩, rfl⟩)⟩).2 hSA))

end FirstOrder.Language.Fragment
