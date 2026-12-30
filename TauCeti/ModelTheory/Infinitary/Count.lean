/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.Semantics
public import Mathlib.Data.Set.Card

/-!
# Sentences counting the solutions of a formula

For a first-order formula `φ` in one free variable, the first-order sentence
`FirstOrder.Language.Formula.cardGe φ n` says that at least `n` elements satisfy `φ`. It
relativizes Mathlib's `FirstOrder.Language.Sentence.cardGe`, which counts all elements, to the
solution set of `φ`.

In general no first-order sentence says that infinitely many elements satisfy `φ`, for instance when
`φ` is `P x` for a unary predicate `P`, but a countable conjunction does. For `k : ℕ∞`, the
`L_{ω₁ω}` sentence `FirstOrder.Language.Formula.cardEq φ k` says that exactly `k` elements satisfy
`φ`: it is the conjunction, over all natural numbers `n`, of `cardGe φ n` when `n ≤ k` and of its
negation otherwise. A structure satisfies it exactly when the extended cardinality `Set.encard` of
the solution set of `φ` is `k`.

These sentences describe structures up to the number of elements of each kind. For instance, in
the language of one unary predicate `P`, a countable structure is determined up to isomorphism by
the number of elements satisfying `P` and the number failing it, so the countable structures
isomorphic to a given one are exactly the countable models of a conjunction of two sentences
`cardEq`.

## Main definitions

* `FirstOrder.Language.Formula.cardGe`: the first-order sentence saying that at least `n`
  elements satisfy a formula in one free variable.
* `FirstOrder.Language.Formula.cardEq`: the `L_{ω₁ω}` sentence saying that exactly `k : ℕ∞`
  elements satisfy it.

## Main results

* `FirstOrder.Language.Formula.realize_cardGe`: a structure satisfies `cardGe φ n` exactly when
  `n ≤ encard {x | φ x}`.
* `FirstOrder.Language.Formula.realize_cardEq`: a structure satisfies `cardEq φ k` exactly when
  `encard {x | φ x} = k`.
-/

public section

universe u v w

namespace FirstOrder.Language.Formula

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The first-order sentence asserting that **at least `n` elements satisfy** the formula `φ` in
one free variable: there are `n` pairwise distinct elements, each satisfying `φ`. -/
noncomputable def cardGe (φ : L.Formula (Fin 1)) (n : ℕ) : L.Sentence :=
  Formula.iExs (Fin n)
    ((Formula.iInf fun ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2} =>
        (Term.equal (var (Sum.inr ij.val.1)) (var (Sum.inr ij.val.2))).not) ⊓
      Formula.iInf fun i => φ.relabel fun _ => Sum.inr i)

/-- `cardGe φ n` says that some `n` pairwise distinct elements all satisfy `φ`. -/
theorem cardGe_def (φ : L.Formula (Fin 1)) (n : ℕ) :
    φ.cardGe n = Formula.iExs (Fin n)
      ((Formula.iInf fun ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2} =>
          (Term.equal (var (Sum.inr ij.val.1)) (var (Sum.inr ij.val.2))).not) ⊓
        Formula.iInf fun i => φ.relabel fun _ => Sum.inr i) :=
  (rfl)

/-- A structure satisfies `cardGe φ n` exactly when at least `n` elements satisfy `φ`, counted
with the extended cardinality `Set.encard`. -/
@[simp]
theorem realize_cardGe (φ : L.Formula (Fin 1)) (n : ℕ) :
    M ⊨ φ.cardGe n ↔ (n : ℕ∞) ≤ {x : M | φ.Realize fun _ => x}.encard := by
  rw [Set.le_encard_iff_exists_fin_injective, cardGe, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_iExs]
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_not, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Formula.realize_relabel, Set.mem_ofPred_eq, Subtype.forall,
    Prod.forall]
  refine exists_congr fun f => ⟨fun h => ⟨fun i => ?_, fun i j hij => ?_⟩,
    fun h => ⟨fun i j hij hf => hij (h.2 hf), fun i => ?_⟩⟩
  · exact h.2 i
  · by_contra hne
    exact h.1 i j hne hij
  · exact h.1 i

/-- The `L_{ω₁ω}` sentence asserting that **exactly `k` elements satisfy** the formula `φ` in one
free variable, for `k : ℕ∞`: for each natural number `n`, it says that at least `n` elements
satisfy `φ` when `n ≤ k`, and that fewer do otherwise. For `k = ⊤` it says that infinitely many
elements satisfy `φ`. -/
noncomputable def cardEq (φ : L.Formula (Fin 1)) (k : ℕ∞) : L.Sentenceω :=
  .iInf fun n : ℕ => if (n : ℕ∞) ≤ k then (φ.cardGe n).toInf else (φ.cardGe n).toInf.not

/-- `cardEq φ k` is the countable conjunction, over all natural numbers `n`, of `cardGe φ n` when
`n ≤ k` and of its negation otherwise. -/
theorem cardEq_def (φ : L.Formula (Fin 1)) (k : ℕ∞) :
    φ.cardEq k =
      .iInf fun n : ℕ => if (n : ℕ∞) ≤ k then (φ.cardGe n).toInf else (φ.cardGe n).toInf.not :=
  (rfl)

/-- A structure satisfies `cardEq φ k` exactly when `k` elements satisfy `φ`, counted with the
extended cardinality `Set.encard`. -/
@[simp]
theorem realize_cardEq (φ : L.Formula (Fin 1)) (k : ℕ∞) :
    SentenceInf.Realize (φ.cardEq k) M ↔ {x : M | φ.Realize fun _ => x}.encard = k := by
  set e := {x : M | φ.Realize fun _ => x}.encard
  have h : SentenceInf.Realize (φ.cardEq k) M ↔ ∀ n : ℕ, ((n : ℕ∞) ≤ e ↔ (n : ℕ∞) ≤ k) := by
    simp only [cardEq, SentenceInf.realize_iInf]
    refine forall_congr' fun n => ?_
    split_ifs with hn <;>
      simp [SentenceInf.realize_not, Sentence.realize_toInf, realize_cardGe, hn, e]
  rw [h]
  -- Two elements of `ℕ∞` are equal exactly when they have the same natural lower bounds.
  refine ⟨fun h => le_antisymm ?_ ?_, fun h n => by rw [h]⟩
  · exact ENat.forall_natCast_le_iff_le.1 fun n hn => (h n).1 hn
  · exact ENat.forall_natCast_le_iff_le.1 fun n hn => (h n).2 hn

end FirstOrder.Language.Formula
