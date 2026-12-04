/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Closure
public import TauCeti.ModelTheory.Infinitary.Fragment

/-!
# Negation-closed fragments of `L_{ω₁ω}`

A fragment of `L_{ω₁ω}` is **negation-closed** when the negation of each member is a member. The
syntax has no formal negation: `¬φ` is `φ.imp ⊥`. Since a fragment is closed under components, a
negation-closed fragment contains `⊥` at every arity at which it has a member, but at no other
arity: no `⊥` is added unconditionally. In particular the empty fragment is negation-closed, and
so is its own negation closure.

The **negation closure** of a fragment `A` is the least negation-closed fragment containing it,
packaged as a `ClosureOperator` on fragments; the negation closure of a set `S` of formulas is that
of `generated S`. It contains, for instance, the iterated negations `¬φ`, `¬¬φ`, … of each member
`φ` of `A`. Unlike the formation closure, the negation closure adds no atomic formulas
and introduces no new function or relation symbols, so the negation closure of a countable fragment
is countable over every language, however many symbols it has. Along any language homomorphism
`g : L →ᴸ L'`, `NegationClosed` is preserved by both `map g` and `comap g`, and `negationClosure`
commutes with `map g`; reflecting `NegationClosed` along `map g` requires `g` to be injective.

## Main definitions

* `FirstOrder.Language.Fragment.NegationClosed`: a fragment containing the negation of each member.
* `FirstOrder.Language.Fragment.negationClosure`: the closure operator sending a fragment to the
  least negation-closed fragment containing it.

## Main results

* `FirstOrder.Language.Fragment.NegationClosed.not_mem_iff`: in a negation-closed fragment, a
  negation is a member exactly when the formula is.
* `FirstOrder.Language.Fragment.NegationClosed.bot_mem`: a negation-closed fragment contains `⊥` at
  the arity of each member.
* `FirstOrder.Language.Fragment.isClosed_negationClosure`: the closed fragments of the negation
  closure are the negation-closed ones.
* `FirstOrder.Language.Fragment.negationClosure_bot`: the negation closure of the empty fragment is
  empty.
* `FirstOrder.Language.Fragment.negationClosure_countable`: over any language, a countable fragment
  has a countable negation closure.
* `FirstOrder.Language.Fragment.functionsIn_negationClosure`,
  `FirstOrder.Language.Fragment.relationsIn_negationClosure`: negation closure adds no occurring
  symbols.
* `FirstOrder.Language.Fragment.NegationClosed.comap`,
  `FirstOrder.Language.Fragment.NegationClosed.map`,
  `FirstOrder.Language.Fragment.map_negationClosure` and
  `FirstOrder.Language.Fragment.negationClosed_map_iff`: preservation of `NegationClosed` under
  `comap` and `map`, commutation of `negationClosure` with `map`, and reflection of
  `NegationClosed` under injective `map`.

## References

* D. Marker, *Lectures on Infinitary Model Theory*, Cambridge University Press, 2016, Chapter 1.
-/

public section

universe u v u' v'

namespace FirstOrder

namespace Language

namespace Fragment

variable {L : Language.{u, v}}

/-- A fragment is **negation-closed** when the negation of each member is a member. -/
structure NegationClosed (A : Fragment L) : Prop where
  /-- The negation of a member is a member. -/
  not_mem {n : ℕ} {φ : L.BoundedFormulaω Empty n} :
    (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A →
      (⟨n, φ.not⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A

namespace NegationClosed

variable {A : Fragment L} (hA : A.NegationClosed) {n : ℕ}
include hA

/-- In a negation-closed fragment, a negation is a member exactly when the formula is. -/
@[simp]
theorem not_mem_iff {φ : L.BoundedFormulaω Empty n} :
    (⟨n, φ.not⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A ↔
      (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A :=
  ⟨A.imp_left_mem, hA.not_mem⟩

/-- A negation-closed fragment with a member of arity `n` contains `⊥` at arity `n`. -/
theorem bot_mem {φ : L.BoundedFormulaω Empty n}
    (h : (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    (⟨n, ⊥⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A :=
  A.imp_right_mem (hA.not_mem h)

end NegationClosed

/-- The empty fragment is negation-closed. -/
theorem negationClosed_bot : (⊥ : Fragment L).NegationClosed :=
  ⟨fun h => absurd h (notMem_bot _)⟩

/-- The top fragment is negation-closed. -/
theorem negationClosed_top : (⊤ : Fragment L).NegationClosed :=
  ⟨fun _ => mem_top _⟩

/-- An intersection of negation-closed fragments is negation-closed. -/
theorem NegationClosed.sInf {𝒜 : Set (Fragment L)} (h : ∀ A ∈ 𝒜, A.NegationClosed) :
    (sInf 𝒜).NegationClosed :=
  ⟨fun hφ => mem_sInf.2 fun A hA => (h A hA).not_mem (mem_sInf.1 hφ A hA)⟩

/-- The intersection of two negation-closed fragments is negation-closed. -/
theorem NegationClosed.inf {A B : Fragment L} (hA : A.NegationClosed) (hB : B.NegationClosed) :
    (A ⊓ B).NegationClosed := by
  rw [← sInf_pair]
  exact NegationClosed.sInf (by simp [hA, hB])

/-- The **negation closure** of a fragment: the least negation-closed fragment containing it.
It is built with Mathlib's `ClosureOperator.ofCompletePred` from `NegationClosed.sInf`, and
leastness, monotonicity and idempotence come from the `ClosureOperator` API. -/
def negationClosure : ClosureOperator (Fragment L) :=
  .ofCompletePred NegationClosed fun _ => NegationClosed.sInf

/-- The closed fragments of the negation closure are the negation-closed ones. -/
@[simp]
theorem isClosed_negationClosure {A : Fragment L} :
    negationClosure.IsClosed A ↔ A.NegationClosed :=
  Iff.rfl

/-- The negation closure is negation-closed. -/
theorem negationClosed_negationClosure (A : Fragment L) : (negationClosure A).NegationClosed :=
  isClosed_negationClosure.1 (negationClosure.isClosed_closure A)

/-- A formula belongs to the negation closure of `A` exactly when it belongs to every
negation-closed fragment containing `A`. -/
theorem mem_negationClosure {A : Fragment L} {p : Σ n, L.BoundedFormulaω Empty n} :
    p ∈ negationClosure A ↔ ∀ B : Fragment L, B.NegationClosed → A ≤ B → p ∈ B :=
  ⟨fun hp _ hB hAB => negationClosure.closure_min hAB (isClosed_negationClosure.2 hB) hp,
    fun h => h _ (negationClosed_negationClosure A) (negationClosure.le_closure A)⟩

/-- The negation closure of the empty fragment is empty: no `⊥` is added at an arity without a
member. -/
@[simp]
theorem negationClosure_bot : negationClosure (⊥ : Fragment L) = ⊥ :=
  (isClosed_negationClosure.2 negationClosed_bot).closure_eq

/-! ### Countability of the negation closure

The negation closure of `A` is the union of countably many stages: start from `A`, and at each
stage add the negations of the members of the previous stage, closing under components. Each stage
of a countable fragment is countable, whatever the language, since generating a fragment preserves
countability. -/

/-- One stage: the members of `X` and their negations, closed under components. -/
private def negationStep (X : Set (Σ n, L.BoundedFormulaω Empty n)) : Fragment L :=
  generated (X ∪ (fun p => (⟨p.1, p.2.not⟩ : Σ n, L.BoundedFormulaω Empty n)) '' X)

private theorem subset_negationStep (X : Set (Σ n, L.BoundedFormulaω Empty n)) :
    X ⊆ negationStep X :=
  fun _ hp => subset_generated _ (Or.inl hp)

/-- The stages of the negation closure of `S`. -/
private def negationStage (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    ℕ → Set (Σ n, L.BoundedFormulaω Empty n)
  | 0 => S
  | k + 1 => negationStep (negationStage S k)

private theorem negationStage_countable {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hS : S.Countable) (k : ℕ) : (negationStage S k).Countable := by
  induction k with
  | zero => exact hS
  | succ k ih => exact generated_countable (ih.union (ih.image _))

/-- The union of the stages of the negation closure of `S`, as a fragment. -/
private def negationLimit (S : Set (Σ n, L.BoundedFormulaω Empty n)) : Fragment L :=
  ⨆ k, negationStep (negationStage S k)

private theorem mem_negationLimit {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    {p : Σ n, L.BoundedFormulaω Empty n} : p ∈ negationLimit S ↔ ∃ k, p ∈ negationStage S k := by
  rw [negationLimit, _root_.iSup, mem_sSup, Set.exists_range_iff]
  exact ⟨fun ⟨k, hk⟩ => ⟨k + 1, hk⟩, fun ⟨k, hk⟩ => ⟨k, subset_negationStep _ hk⟩⟩

private theorem negationClosed_negationLimit (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    (negationLimit S).NegationClosed :=
  ⟨fun hφ => by
    obtain ⟨k, hk⟩ := mem_negationLimit.1 hφ
    exact mem_negationLimit.2 ⟨k + 1, subset_generated _ (Or.inr ⟨_, hk, rfl⟩)⟩⟩

/-- **Countability.** The negation closure of a countable fragment is countable, over any
language. -/
theorem negationClosure_countable {A : Fragment L}
    (hA : (A : Set (Σ n, L.BoundedFormulaω Empty n)).Countable) :
    ((negationClosure A : Fragment L) : Set (Σ n, L.BoundedFormulaω Empty n)).Countable :=
  ((Set.countable_iUnion (negationStage_countable hA)).mono
    fun _ hp => Set.mem_iUnion.2 (mem_negationLimit.1 hp)).mono
    (SetLike.coe_subset_coe.2 (negationClosure.closure_min
      (fun _ hp => mem_negationLimit.2 ⟨0, hp⟩)
      (isClosed_negationClosure.2 (negationClosed_negationLimit _))))

/-! ### Occurring symbols and transport along language maps -/

/-- Every symbol-bounded fragment is negation-closed, since negation introduces no symbols. -/
theorem negationClosed_ofSymbols (F : Set (Σ k, L.Functions k)) (R : Set (Σ k, L.Relations k)) :
    (ofSymbols F R).NegationClosed :=
  ⟨fun h => by
    rw [mem_ofSymbols, BoundedFormulaInf.functionsIn_not, BoundedFormulaInf.relationsIn_not]
    exact mem_ofSymbols.1 h⟩

/-- The negation closure of `A` lies in the fragment bounded by the symbols occurring in `A`. -/
private theorem negationClosure_le_ofSymbols (A : Fragment L) :
    negationClosure A ≤ ofSymbols A.functionsIn A.relationsIn :=
  negationClosure.closure_min (le_ofSymbols_iff.2 ⟨subset_rfl, subset_rfl⟩)
    (isClosed_negationClosure.2 (negationClosed_ofSymbols _ _))

/-- Negation closure adds no function symbols. -/
@[simp]
theorem functionsIn_negationClosure (A : Fragment L) :
    (negationClosure A).functionsIn = A.functionsIn :=
  Set.Subset.antisymm (le_ofSymbols_iff.1 (negationClosure_le_ofSymbols A)).1
    (functionsIn_mono (negationClosure.le_closure A))

/-- Negation closure adds no relation symbols. -/
@[simp]
theorem relationsIn_negationClosure (A : Fragment L) :
    (negationClosure A).relationsIn = A.relationsIn :=
  Set.Subset.antisymm (le_ofSymbols_iff.1 (negationClosure_le_ofSymbols A)).2
    (relationsIn_mono (negationClosure.le_closure A))

section LanguageMap

variable {L' : Language.{u', v'}}

/-- Pulling back a negation-closed fragment along any language homomorphism gives a negation-closed
fragment. -/
theorem NegationClosed.comap {B : Fragment L'} (hB : B.NegationClosed) (g : L →ᴸ L') :
    (B.comap g).NegationClosed :=
  ⟨fun h => by
    rw [mem_comap, LHom.onBoundedFormulaInf_not]
    exact hB.not_mem (mem_comap.1 h)⟩

/-- Mapping a negation-closed fragment along any language homomorphism gives a negation-closed
fragment. No injectivity of `g` is needed. -/
theorem NegationClosed.map {A : Fragment L} (hA : A.NegationClosed) (g : L →ᴸ L') :
    (A.map g).NegationClosed :=
  ⟨fun h => by
    obtain ⟨φ, hφ, hψ⟩ := mem_map.1 h
    exact mem_map.2 ⟨φ.not, hA.not_mem hφ, by rw [LHom.onBoundedFormulaInf_not, hψ]⟩⟩

/-- Along an injective language map, `A.map g` is negation-closed exactly when `A` is. -/
theorem negationClosed_map_iff {g : L →ᴸ L'} (hg : g.Injective) {A : Fragment L} :
    (A.map g).NegationClosed ↔ A.NegationClosed :=
  ⟨fun h => by
    rw [← comap_map_of_injective hg A]
    exact h.comap g, fun h => h.map g⟩

/-- **Mapping commutes with negation closure**, along any language homomorphism. -/
theorem map_negationClosure (g : L →ᴸ L') (A : Fragment L) :
    (negationClosure A).map g = negationClosure (A.map g) :=
  le_antisymm
    (map_le_iff_le_comap.2 (negationClosure.closure_min
      (map_le_iff_le_comap.1 (negationClosure.le_closure _))
      (isClosed_negationClosure.2 ((negationClosed_negationClosure _).comap g))))
    (negationClosure.closure_min (monotone_map g (negationClosure.le_closure A))
      (isClosed_negationClosure.2 ((negationClosed_negationClosure A).map g)))

end LanguageMap

end Fragment

namespace LEquiv

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

/-- Mapping along a language equivalence preserves and reflects negation closure. -/
@[simp]
theorem negationClosed_map_iff (e : L ≃ᴸ L') {A : Fragment L} :
    (A.map e.toLHom).NegationClosed ↔ A.NegationClosed :=
  ⟨fun h => by
    simpa only [Fragment.map_map, e.left_inv, Fragment.map_id] using h.map e.invLHom,
    fun h => h.map e.toLHom⟩

end LEquiv

end Language

end FirstOrder
