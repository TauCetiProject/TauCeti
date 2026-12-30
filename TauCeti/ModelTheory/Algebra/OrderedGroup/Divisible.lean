/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.OrderedGroup.Theory
public import TauCeti.ModelTheory.ModelCompleteness
public import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.Order.Group.Divisible
import TauCeti.ModelTheory.QuantifierElimination.Embeddings

/-!
# Quantifier elimination for divisible ordered abelian groups

The theory `FirstOrder.Language.Theory.doag` of nontrivial divisible ordered abelian groups
eliminates quantifiers in the language of ordered groups. Hence it is model complete, and it is
complete, since the trivial group embeds into all of its models: any two nontrivial divisible
ordered abelian groups are elementarily equivalent, for instance `ℚ` and `ℝ`.

## Main results

* `FirstOrder.Language.Theory.hasQuantifierElimination_doag`: quantifier elimination.
* `FirstOrder.Language.Theory.isModelComplete_doag`: every embedding between models is elementary.
* `FirstOrder.Language.Theory.isComplete_doag`: completeness.
* `TauCeti.OrderedGroup.elementarilyEquivalent_of_doag`: any two models, in any universes, are
  elementarily equivalent.
* `TauCeti.OrderedGroup.elementarilyEquivalent_multiplicative_rat_iff`: an ordered abelian group is
  elementarily equivalent to `Multiplicative ℚ` exactly when it is nontrivial and divisible.

## The elimination

In an ordered abelian group, a term in the variables `x` and one further variable `b` has the value
`g(x) * b ^ k` for a word `g` and an integer `k` that depend only on the term. So the truth of a
quantifier-free formula at `(x, b)` depends only on which of finitely many inequalities
`g(x) * b ^ k ≤ 1` hold. By `TauCeti.exists_forall_mul_zpow_le_one_iff_mul_zpow_le_one` the same
pattern of inequalities is realized over a tuple `y` in any nontrivial divisible ordered abelian
group, if `y` satisfies the same quantifier-free formulas as `x`. This is the witness-transfer
criterion `FirstOrder.Language.Theory.hasQuantifierElimination_of_exists_realize_of_embeddings`.

## References

* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002,
  §3.1, Theorem 3.1.6 and Corollary 3.1.17.
-/

public section

universe u w

namespace TauCeti

namespace OrderedGroup

open FirstOrder FirstOrder.Language BoundedFormula Structure

attribute [local instance] Group.structureOfGroup orderedGroupStructure

/-- If two tuples `x` and `y` in ordered abelian groups satisfy the same quantifier-free formulas,
and the group of `y` is nontrivial and divisible, then every quantifier-free formula with
parameters `x` that has a solution has one with parameters `y`. -/
private theorem exists_realize_of_isQF {α : Type*} {M N : Type u} [CommGroup M] [LinearOrder M]
    [IsOrderedMonoid M] [CommGroup N] [LinearOrder N] [IsOrderedMonoid N] [Nontrivial N]
    [IsRootableBy N ℕ] {x : α → M} {y : α → N}
    (hxy : ∀ ψ : orderedGroup.Formula α, ψ.IsQF → (ψ.Realize x ↔ ψ.Realize y))
    {φ : orderedGroup.Formula (α ⊕ Fin 1)} (hφ : φ.IsQF) {b : M}
    (hb : φ.Realize (Sum.elim x (Fin.snoc default b))) :
    ∃ c : N, φ.Realize (Sum.elim y (Fin.snoc default c)) := by
  obtain ⟨S, hS⟩ := hφ.exists_finset_realize_orderedGroupStructure_iff.{u}
  -- The inequality `g ≤ 1` for a word `g` in the parameters is a quantifier-free formula.
  have hg (g : FreeGroup α) : FreeGroup.lift x g ≤ 1 ↔ FreeGroup.lift y g ≤ 1 := by
    have := orderedGroupStructure_isExpansionOn (Γ := M)
    have := orderedGroupStructure_isExpansionOn (Γ := N)
    simpa [Formula.Realize, Term.realize_le, LHom.realize_onTerm] using
      hxy ((LHom.sumInl.onTerm ((group.wordTerm g).relabel Sum.inl)).le
        (LHom.sumInl.onTerm (1 : Language.group.Term _))) (IsAtomic.rel _ _).isQF
  obtain ⟨c, hc⟩ := exists_forall_mul_zpow_le_one_iff_mul_zpow_le_one hg S b
  exact ⟨c, (hS x b y c hc).1 hb⟩

end OrderedGroup

end TauCeti

namespace FirstOrder.Language.Theory

open TauCeti TauCeti.OrderedGroup

/-- **Quantifier elimination for divisible ordered abelian groups** (Marker, *Model Theory: An
Introduction*, §3.1). In the language of ordered groups, the theory of nontrivial divisible ordered
abelian groups eliminates quantifiers. -/
theorem hasQuantifierElimination_doag : HasQuantifierElimination.{w} doag := by
  refine hasQuantifierElimination_of_exists_realize_of_embeddings
    fun {α} _ φ hφ M N A _ _ _ _ _ _ _ f g a ⟨b, hb⟩ => ?_
  let := commGroupOfModel M
  let := linearOrderOfModel M
  have := isOrderedMonoid_of_orderedAbelianGroup M
  let := commGroupOfModel N
  let := linearOrderOfModel N
  have := isOrderedMonoid_of_orderedAbelianGroup N
  have := nontrivial_of_doag N
  have := isRootableBy_of_doag N
  -- `key` is about `orderedGroupStructure`; `orderedGroupStructure_of_orderedAbelianGroup` rewrites
  -- it to the given structures of the models `M` and `N`.
  have key := exists_realize_of_isQF (x := f ∘ a) (y := g ∘ a)
  rw [orderedGroupStructure_of_orderedAbelianGroup M,
    orderedGroupStructure_of_orderedAbelianGroup N] at key
  exact key (fun ψ hψ => (hψ.realize_formula_embedding f).trans
    (hψ.realize_formula_embedding g).symm) hφ hb

/-- The theory of nontrivial divisible ordered abelian groups is model complete: every embedding
between two of its models is elementary. -/
theorem isModelComplete_doag : doag.IsModelComplete :=
  hasQuantifierElimination_doag.{0}.isModelComplete

/-- **Completeness of the theory of nontrivial divisible ordered abelian groups** (Marker, *Model
Theory: An Introduction*, Corollary 3.1.17). -/
theorem isComplete_doag : doag.IsComplete := by
  let := orderedGroupStructure (Multiplicative ℚ)
  let := orderedGroupStructure PUnit.{1}
  have := model_doag_multiplicative_rat
  exact hasQuantifierElimination_doag.{0}.isComplete_of_embedding
    (Model.isSatisfiable (Multiplicative ℚ)) PUnit.{1}
    fun M => nonempty_punit_embedding M

end FirstOrder.Language.Theory

namespace TauCeti.OrderedGroup

open FirstOrder FirstOrder.Language

/-- Any two models of the theory of nontrivial divisible ordered abelian groups, possibly in
different universes, are elementarily equivalent. -/
theorem elementarilyEquivalent_of_doag (M N : Type*) [orderedGroup.Structure M]
    [orderedGroup.Structure N] [M ⊨ Theory.doag] [N ⊨ Theory.doag] : M ≅[orderedGroup] N := by
  have := (nontrivial_of_doag M).to_nonempty
  have := (nontrivial_of_doag N).to_nonempty
  exact Theory.isComplete_doag.models_elementarily_equivalent M N

attribute [local instance] orderedGroupStructure

/-- An ordered abelian group is elementarily equivalent to `Multiplicative ℚ` exactly when it is
nontrivial and every element has an `n`-th root for every `n ≠ 0`. -/
theorem elementarilyEquivalent_multiplicative_rat_iff (Γ : Type*) [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] :
    Γ ≅[orderedGroup] Multiplicative ℚ ↔ Nontrivial Γ ∧ IsRootableBy Γ ℕ := by
  have := model_doag_multiplicative_rat
  rw [← model_doag_iff]
  exact ⟨fun h => h.theory_model_iff.2 this, fun _ => elementarilyEquivalent_of_doag _ _⟩

/-- `Multiplicative ℝ` and `Multiplicative ℚ` are elementarily equivalent as ordered groups. -/
theorem elementarilyEquivalent_multiplicative_real_rat :
    Multiplicative ℝ ≅[orderedGroup] Multiplicative ℚ :=
  (elementarilyEquivalent_multiplicative_rat_iff _).2 ⟨inferInstance, inferInstance⟩

end TauCeti.OrderedGroup
