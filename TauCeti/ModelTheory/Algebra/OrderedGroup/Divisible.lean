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

section Terms

variable {α : Type*}

/-- A term of the language of ordered groups in the variables `α` and one further variable has, in
every commutative group, the value `g(v) * c ^ k` at `(v, c)`, for a word `g` in the variables `α`
and an integer `k` that depend only on the term. -/
private theorem exists_realize_eq_lift_mul_zpow (t : orderedGroup.Term ((α ⊕ Fin 1) ⊕ Fin 0)) :
    ∃ s : FreeGroup α × ℤ, ∀ (Γ : Type u) [CommGroup Γ] [LE Γ] (v : α → Γ) (c : Γ),
      t.realize (Sum.elim (Sum.elim v (Fin.snoc default c)) default) =
        FreeGroup.lift v s.1 * c ^ s.2 := by
  induction t with
  | var x =>
    rcases x with (a | i) | i
    · exact ⟨(FreeGroup.of a, 0), fun Γ _ _ v c => by simp⟩
    · exact ⟨(1, 1), fun Γ _ _ v c => by simp [Fin.snoc, Subsingleton.elim i 0]⟩
    · exact i.elim0
  | func f ts ih =>
    rcases f with f | f
    · -- `simp` cannot apply `Term.realize_func` to the symbol `.inl f` of a sum of languages.
      have hf (Γ : Type u) [CommGroup Γ] [LE Γ] (v : (α ⊕ Fin 1) ⊕ Fin 0 → Γ) :=
        (Term.realize_func v (.inl f : orderedGroup.Functions _) ts).trans
          (congrFun (orderedGroupStructure_funMap f) _)
      cases f with
      | one => exact ⟨(1, 0), fun Γ _ _ v c => by simp [hf]⟩
      | inv =>
        obtain ⟨s, hs⟩ := ih 0
        exact ⟨(s.1⁻¹, -s.2), fun Γ _ _ v c => by simp [hf, hs, mul_comm]⟩
      | mul =>
        obtain ⟨s, hs⟩ := ih 0
        obtain ⟨s', hs'⟩ := ih 1
        exact ⟨(s.1 * s'.1, s.2 + s'.2), fun Γ _ _ v c => by
          simp [hf, hs, hs', zpow_add, mul_mul_mul_comm]⟩
    · exact isEmptyElim f

/-- An inequality between two terms in the variables `α` and one further variable is, in every
ordered abelian group, an inequality `g(v) * c ^ k ≤ 1`, for a word `g` and an integer `k` that
depend only on the terms. -/
private theorem exists_realize_le_iff (t t' : orderedGroup.Term ((α ⊕ Fin 1) ⊕ Fin 0)) :
    ∃ s : FreeGroup α × ℤ, ∀ (Γ : Type u) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
      (v : α → Γ) (c : Γ),
      t.realize (Sum.elim (Sum.elim v (Fin.snoc default c)) default) ≤
          t'.realize (Sum.elim (Sum.elim v (Fin.snoc default c)) default) ↔
        FreeGroup.lift v s.1 * c ^ s.2 ≤ 1 := by
  obtain ⟨s, hs⟩ := exists_realize_eq_lift_mul_zpow.{u} t
  obtain ⟨s', hs'⟩ := exists_realize_eq_lift_mul_zpow.{u} t'
  refine ⟨(s.1 * s'.1⁻¹, s.2 - s'.2), fun Γ _ _ _ v c => ?_⟩
  rw [hs, hs', ← div_le_one']
  simp only [map_mul, map_inv, zpow_sub, div_eq_mul_inv, mul_inv, mul_mul_mul_comm]

/-- The truth of a quantifier-free formula in the variables `α` and one further variable is
determined, uniformly in all ordered abelian groups, by finitely many inequalities
`g(v) * c ^ k ≤ 1`, for words `g` in the variables `α` and integers `k`. -/
private theorem exists_finset_realize_iff {φ : orderedGroup.Formula (α ⊕ Fin 1)} (hφ : φ.IsQF) :
    ∃ S : Finset (FreeGroup α × ℤ), ∀ {M N : Type u} [CommGroup M] [LinearOrder M]
      [IsOrderedMonoid M] [CommGroup N] [LinearOrder N] [IsOrderedMonoid N]
      (x : α → M) (b : M) (y : α → N) (c : N),
      (∀ s ∈ S, FreeGroup.lift x s.1 * b ^ s.2 ≤ 1 ↔ FreeGroup.lift y s.1 * c ^ s.2 ≤ 1) →
        (φ.Realize (Sum.elim x (Fin.snoc default b)) ↔
          φ.Realize (Sum.elim y (Fin.snoc default c))) := by
  classical
  induction hφ with
  | falsum => exact ⟨∅, fun _ _ _ _ _ => Iff.rfl⟩
  | of_isAtomic h =>
    cases h with
    | equal t t' =>
      obtain ⟨s, hs⟩ := exists_realize_le_iff.{u} t t'
      obtain ⟨s', hs'⟩ := exists_realize_le_iff.{u} t' t
      refine ⟨{s, s'}, fun x b y c h => ?_⟩
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h
      simp only [Formula.Realize, realize_bdEqual, le_antisymm_iff, hs, hs', h.1, h.2]
    | rel R ts =>
      rcases R with R | R
      · exact isEmptyElim R
      · cases R
        obtain ⟨s, hs⟩ := exists_realize_le_iff.{u} (ts 0) (ts 1)
        have hs' (Γ : Type u) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ] (v : α → Γ)
            (c : Γ) : BoundedFormula.Realize ((leSymb : orderedGroup.Relations 2).boundedFormula ts)
              (Sum.elim v (Fin.snoc default c)) default ↔
                FreeGroup.lift v s.1 * c ^ s.2 ≤ 1 := by
          rw [realize_rel, relMap_leSymb, hs]
        refine ⟨{s}, fun x b y c h => ?_⟩
        simp only [Finset.mem_singleton, forall_eq] at h
        exact (hs' _ x b).trans (h.trans (hs' _ y c).symm)
  | imp _ _ ih ih' =>
    obtain ⟨S, hS⟩ := ih
    obtain ⟨S', hS'⟩ := ih'
    refine ⟨S ∪ S', fun x b y c h => ?_⟩
    have h₁ := hS x b y c fun s hs => h s (Finset.mem_union_left _ hs)
    have h₂ := hS' x b y c fun s hs => h s (Finset.mem_union_right _ hs)
    rw [Formula.Realize, Formula.Realize] at h₁ h₂ ⊢
    rw [realize_imp, realize_imp, h₁, h₂]

end Terms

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
  obtain ⟨S, hS⟩ := exists_finset_realize_iff.{u} hφ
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
  let := orderedGroupStructure PUnit.{1}
  obtain ⟨f⟩ := nonempty_punit_embedding M
  obtain ⟨g⟩ := nonempty_punit_embedding N
  exact Theory.hasQuantifierElimination_doag.{0}.elementarilyEquivalent f g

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
