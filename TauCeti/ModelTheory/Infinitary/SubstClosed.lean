/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.NegationClosed
public import TauCeti.ModelTheory.Infinitary.SubstBounds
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

/-! ### Countability of the negation-substitution closure

The negation-substitution closure of `S` is the union of countably many stages: start from `S`, and
at each stage add the negations and the substitution instances of the members of the previous
stage, closing under components. Over a language with countably many function symbols there are
countably many terms, so each stage of a countable set is countable. -/

/-- The substitution instances of the members of `X`. -/
private def substInstances (X : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Set (Σ n, L.BoundedFormulaω Empty n) :=
  ⋃ p ∈ X, Set.range fun kσ : Σ k, Fin p.1 → L.Term (Empty ⊕ Fin k) =>
    (⟨kσ.1, p.2.substBounds kσ.2⟩ : Σ n, L.BoundedFormulaω Empty n)

/-- One stage: the members of `X`, their negations and their substitution instances, closed under
components. -/
private def substStep (X : Set (Σ n, L.BoundedFormulaω Empty n)) : Fragment L :=
  generated (X ∪ (fun p => (⟨p.1, p.2.not⟩ : Σ n, L.BoundedFormulaω Empty n)) '' X ∪
    substInstances X)

private theorem subset_substStep (X : Set (Σ n, L.BoundedFormulaω Empty n)) :
    X ⊆ substStep X :=
  fun _ hp => subset_generated _ (Or.inl (Or.inl hp))

/-- The stages of the negation-substitution closure of `S`. -/
private def substStage (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    ℕ → Set (Σ n, L.BoundedFormulaω Empty n)
  | 0 => S
  | k + 1 => substStep (substStage S k)

private theorem substStage_countable [Countable (Σ l, L.Functions l)]
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (hS : S.Countable) (k : ℕ) :
    (substStage S k).Countable := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    exact generated_countable ((ih.union (ih.image _)).union
      (ih.biUnion fun _ _ => Set.countable_range _))

/-- The union of the stages of the negation-substitution closure of `S`, as a fragment. -/
private def substLimit (S : Set (Σ n, L.BoundedFormulaω Empty n)) : Fragment L :=
  ⨆ k, substStep (substStage S k)

private theorem mem_substLimit {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    {p : Σ n, L.BoundedFormulaω Empty n} : p ∈ substLimit S ↔ ∃ k, p ∈ substStage S k := by
  rw [substLimit, _root_.iSup, mem_sSup, Set.exists_range_iff]
  exact ⟨fun ⟨k, hk⟩ => ⟨k + 1, hk⟩, fun ⟨k, hk⟩ => ⟨k, subset_substStep _ hk⟩⟩

/-- **Countability.** Over a language with countably many function symbols, the
negation-substitution closure of a countable set of formulas is countable. No hypothesis on the
relation symbols is needed. -/
theorem negationSubstClosure_countable [Countable (Σ l, L.Functions l)]
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} (hS : S.Countable) :
    ((negationSubstClosure S : Fragment L) : Set (Σ n, L.BoundedFormulaω Empty n)).Countable := by
  have hneg : (substLimit S).NegationClosed :=
    ⟨fun hφ => by
      obtain ⟨k, hk⟩ := mem_substLimit.1 hφ
      exact mem_substLimit.2 ⟨k + 1, subset_generated _ (Or.inl (Or.inr ⟨_, hk, rfl⟩))⟩⟩
  have hsubst : (substLimit S).SubstClosed :=
    ⟨fun σ hφ => by
      obtain ⟨k, hk⟩ := mem_substLimit.1 hφ
      exact mem_substLimit.2 ⟨k + 1, subset_generated _
        (Or.inr (Set.mem_biUnion hk ⟨⟨_, σ⟩, rfl⟩))⟩⟩
  refine ((Set.countable_iUnion (substStage_countable hS)).mono
    fun p hp => Set.mem_iUnion.2 (mem_substLimit.1 hp)).mono
    (SetLike.coe_subset_coe.2 ((negationSubstClosure_le_iff hneg hsubst).2 ?_))
  exact fun p hp => mem_substLimit.2 ⟨0, hp⟩

end FirstOrder.Language.Fragment
