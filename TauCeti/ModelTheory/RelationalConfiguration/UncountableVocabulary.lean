/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.BorelIsomorphism
import TauCeti.ModelTheory.RelationalConfiguration.LanguageMap

/-!
# Nonmeasurability in uncountable relational vocabularies

On a nonempty carrier, a measurable set containing a configuration and contained in its
level-one back-and-forth class forces the vocabulary to be countable. Indeed, a set in the
product σ-algebra depends on a countable sublanguage. Outside this sublanguage one can change
a relation so that a chosen element of the original structure has no atomic-type match in the
new one. This gives a second configuration in the same measurable set.

Consequently every isomorphism class, the graph of isomorphism, and the graph of every
back-and-forth level from one onward are nonmeasurable for uncountable relational vocabularies.
On a countable nonempty carrier, countability of the vocabulary therefore characterizes
measurability of an individual isomorphism class and of the graph of a positive countable
back-and-forth level.
-/

public section

open FirstOrder FirstOrder.Language Set

namespace TauCeti.RelationalConfiguration

universe o

variable {L : Language} [L.IsRelational] {V : Type*} [Nonempty V]

/-- A symbol outside the chosen sublanguage can be reinterpreted to break level-one equivalence
while preserving the reduct. -/
private theorem exists_reductConfiguration_eq_and_not_bfEquivSetoid_one
    {S : Set (Σ n, L.Relations n)} {n : ℕ} {R : L.Relations n}
    (hR : (⟨n, R⟩ : Σ n, L.Relations n) ∉ S) (c : RelationalConfiguration L V) :
    ∃ d : RelationalConfiguration L V,
      (symbSublangIncl ∅ S).reductConfiguration c =
        (symbSublangIncl ∅ S).reductConfiguration d ∧
      ¬ bfEquivSetoid L V (1 : Ordinal.{o}) c d := by
  classical
  let x : V := Classical.choice inferInstance
  let b := c.eval (atom R fun _ => x)
  -- Set the chosen relation to the opposite of its value on the constant tuple at `x`.
  let d : RelationalConfiguration L V := mk fun a =>
    if a.symbol = ⟨n, R⟩ then !b else c.eval a
  refine ⟨d, ?_, ?_⟩
  · ext a
    induction a using Atom.induction_atom with
    | h Q v =>
      have hQ : (⟨_, Q.val⟩ : Σ n, L.Relations n) ≠ ⟨n, R⟩ :=
        fun h => hR (h ▸ Q.property)
      simp [LHom.eval_reductConfiguration, d, hQ]
  · intro h
    obtain ⟨y, hy⟩ := ((@BFEquiv.one L _ V V c.toStructure d.toStructure 0
      Fin.elim0 Fin.elim0).1 (bfEquivSetoid_apply.1 h)).2.1 x
    have hconst (z : V) :
        Fin.snoc Fin.elim0 z ∘ (fun _ : Fin n => Fin.last 0) = fun _ => z :=
      funext fun _ => by rw [Function.comp_apply, Fin.snoc_last]
    have htest := @SameAtomicType.rel_iff L 1 V V c.toStructure d.toStructure _ _ _
      hy n R (fun _ => Fin.last 0)
    rw [hconst x, hconst y, toStructure_relMap, toStructure_relMap] at htest
    have hd : d.eval (atom R fun _ => y) = !b := by simp [d]
    exact Bool.self_ne_not b (Bool.eq_iff_iff.2 (hd ▸ htest))

/-- A measurable set containing `c` and contained in its level-one back-and-forth class can
exist only in a countable vocabulary. The carrier may have any nonzero cardinality. -/
theorem countable_relations_of_measurableSet_subset_bfEquivSetoid_one
    {D : Set (RelationalConfiguration L V)} {c : RelationalConfiguration L V}
    (hD : MeasurableSet D) (hc : c ∈ D)
    (hsub : D ⊆ {d | bfEquivSetoid L V (1 : Ordinal.{o}) c d}) :
    Countable (Σ n, L.Relations n) := by
  obtain ⟨S, hS, D₀, -, hEq⟩ := exists_countable_sublanguage_of_measurableSet hD
  by_contra hL
  obtain ⟨⟨n, R⟩, hR⟩ : ∃ R, R ∉ S := by
    by_contra! hall
    exact hL (countable_univ_iff.1 (hS.mono fun R _ => hall R))
  obtain ⟨d, heq, hne⟩ := exists_reductConfiguration_eq_and_not_bfEquivSetoid_one hR c
  have hd : d ∈ D := by
    rw [hEq, mem_preimage, ← heq, ← mem_preimage, ← hEq]
    exact hc
  exact hne (hsub hd)

/-- No individual isomorphism class is measurable in the product σ-algebra on a nonempty
carrier when the vocabulary is uncountable. -/
theorem not_measurableSet_setOf_isoSetoid_left (hL : ¬ Countable (Σ n, L.Relations n))
    (c : RelationalConfiguration L V) : ¬ MeasurableSet {d | isoSetoid L V c d} :=
  fun h => hL (countable_relations_of_measurableSet_subset_bfEquivSetoid_one h
    ((isoSetoid L V).refl c) (fun _ hd => isoSetoid_le_bfEquivSetoid (1 : Ordinal.{0}) hd))

/-- On a nonempty carrier, the graph of isomorphism in an uncountable vocabulary is not
measurable in the product σ-algebra. -/
theorem not_measurableSet_setOf_isoSetoid (hL : ¬ Countable (Σ n, L.Relations n)) :
    ¬ MeasurableSet {p : RelationalConfiguration L V × RelationalConfiguration L V |
      isoSetoid L V p.1 p.2} := by
  intro h
  exact not_measurableSet_setOf_isoSetoid_left hL (mk fun _ => false)
    (h.preimage measurable_prodMk_left)

/-- On a countable nonempty carrier, an isomorphism class is measurable exactly when the
vocabulary is countable. -/
theorem measurableSet_setOf_isoSetoid_left_iff [Countable V] (c : RelationalConfiguration L V) :
    MeasurableSet {d | isoSetoid L V c d} ↔ Countable (Σ n, L.Relations n) := by
  classical
  refine ⟨fun h => by_contra fun hn => not_measurableSet_setOf_isoSetoid_left hn c h, fun h => ?_⟩
  have (n : ℕ) : Countable (L.Relations n) := (sigma_mk_injective (i := n)).countable
  exact measurableSet_setOf_isoSetoid_left c

/-- Measurability of the graph of any back-and-forth level at least one on a nonempty carrier
forces the vocabulary to be countable. -/
theorem countable_relations_of_measurableSet_setOf_bfEquivSetoid {α : Ordinal.{o}} (hα : 1 ≤ α)
    (h : MeasurableSet {p : RelationalConfiguration L V × RelationalConfiguration L V |
      bfEquivSetoid L V α p.1 p.2}) : Countable (Σ n, L.Relations n) := by
  let c : RelationalConfiguration L V := mk fun _ => false
  exact countable_relations_of_measurableSet_subset_bfEquivSetoid_one
    (h.preimage (measurable_prodMk_left (x := c))) ((bfEquivSetoid L V α).refl c)
    (fun _ hd => bfEquivSetoid_anti hα hd)

/-- On a countable nonempty carrier, the graph of back-and-forth equivalence at a positive
countable level is measurable exactly when the vocabulary is countable. -/
theorem measurableSet_setOf_bfEquivSetoid_iff [Countable V] {α : Ordinal.{o}} (h₁ : 1 ≤ α)
    (hα : α < Ordinal.omega 1) :
    MeasurableSet {p : RelationalConfiguration L V × RelationalConfiguration L V |
      bfEquivSetoid L V α p.1 p.2} ↔ Countable (Σ n, L.Relations n) := by
  refine ⟨countable_relations_of_measurableSet_setOf_bfEquivSetoid h₁, fun h => ?_⟩
  have (n : ℕ) : Countable (L.Relations n) := (sigma_mk_injective (i := n)).countable
  exact measurableSet_setOf_bfEquivSetoid hα

end TauCeti.RelationalConfiguration
