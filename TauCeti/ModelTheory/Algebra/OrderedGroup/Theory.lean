/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.OrderedGroup.Language
public import TauCeti.ModelTheory.Algebra.Group.TermWord
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.GroupTheory.Divisible
public import Mathlib.ModelTheory.Order
public import TauCeti.Algebra.Order.Group.Presburger
public import TauCeti.GroupTheory.Divisible.Basic
public import TauCeti.ModelTheory.Semantics
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FinCases

/-!
# The theories of ordered abelian groups, of divisible ones and of `ℤ`-groups

This file axiomatizes ordered abelian groups, written multiplicatively, in the language
`TauCeti.orderedGroup` of ordered groups, together with two classes of them: the nontrivial
divisible ones and the `ℤ`-groups.

* `FirstOrder.Language.Theory.orderedAbelianGroup` consists of the group axioms
  `FirstOrder.Language.Theory.group` along `LHom.sumInl`, the axioms
  `Language.linearOrderTheory` of a linear order, commutativity
  (`TauCeti.OrderedGroup.mulCommSentence`) and the compatibility `x ≤ y → x * z ≤ y * z` of the
  order with multiplication (`TauCeti.OrderedGroup.mulRightMonoSentence`).
* `FirstOrder.Language.Theory.doag` adds nontriviality and, for every `n ≥ 1`, the existence of
  `n`-th roots (`TauCeti.OrderedGroup.rootSentence`).
* `FirstOrder.Language.Theory.zGroup` adds, for every `n ≥ 1`, the existence of a least element
  `ϖ > 1` such that every element is `ϖ ^ k * δ ^ n` for some `k < n`
  (`TauCeti.OrderedGroup.zGroupSentence`). The least element is quantified in each axiom, since
  the language has no constant for it.

Both theories are related to Mathlib's ordered groups in both directions. An ordered abelian
group, a `CommGroup` with a `LinearOrder` satisfying `IsOrderedMonoid`, is a model of
`Theory.orderedAbelianGroup` through `TauCeti.orderedGroupStructure`
(`TauCeti.OrderedGroup.model_orderedAbelianGroup`). Conversely, a model of
`Theory.orderedAbelianGroup` carries a commutative group (`TauCeti.OrderedGroup.commGroupOfModel`)
and a linear order (`TauCeti.OrderedGroup.linearOrderOfModel`) read off its symbols, which form an
ordered abelian group (`TauCeti.OrderedGroup.isOrderedMonoid_of_orderedAbelianGroup`) whose
`orderedGroupStructure` is the structure it started with
(`TauCeti.OrderedGroup.orderedGroupStructure_of_orderedAbelianGroup`). An ordered abelian group is
a model of `Theory.doag` exactly when it is nontrivial and `IsRootableBy Γ ℕ`
(`TauCeti.OrderedGroup.model_doag_iff`), and a model of `Theory.zGroup` exactly when it is a
`ℤ`-group in the sense of `TauCeti.IsPresburgerGroup` (`TauCeti.OrderedGroup.model_zGroup_iff`).
For instance `Multiplicative ℚ` is a model of `Theory.doag` and not of `Theory.zGroup`, and
`Multiplicative ℤ` is a model of `Theory.zGroup` and not of `Theory.doag`.

Classically, `Theory.doag` is complete and eliminates quantifiers (Marker, *Model Theory: An
Introduction*, §3.1), and the models of `Theory.zGroup` are exactly the ordered abelian groups
elementarily equivalent to `ℤ` (Robinson and Zakon, *Elementary properties of ordered abelian
groups*, Trans. Amer. Math. Soc. 96 (1960), Definition 3.3 and Theorem 4.7); neither result is
proved in this file. The axiomatization follows Mathlib's `FirstOrder.Language.Theory.field` and
Tau Ceti's `FirstOrder.Language.Theory.group`.
-/

public section

namespace TauCeti

namespace OrderedGroup

open FirstOrder FirstOrder.Language BoundedFormula

/-- The sentence `∀ x y, x * y = y * x` of the language of ordered groups. -/
def mulCommSentence : orderedGroup.Sentence :=
  LHom.sumInl.onSentence (∀' ∀' ((&0 * &1 : Language.group.Term _) =' (&1 * &0)))

/-- The sentence `∀ x y z, x ≤ y → x * z ≤ y * z` of the language of ordered groups. -/
def mulRightMonoSentence : orderedGroup.Sentence :=
  ∀' ∀' ∀' ((&0 : orderedGroup.Term _).le &1 ⟹
    (LHom.sumInl.onTerm (&0 * &2 : Language.group.Term _)).le (LHom.sumInl.onTerm (&1 * &2)))

/-- The sentence `∀ x, ∃ y, y ^ n = x` of the language of ordered groups. -/
noncomputable def rootSentence (n : ℕ) : orderedGroup.Sentence :=
  ∀' ∃' (LHom.sumInl.onTerm (group.wordTerm (FreeGroup.of (Sum.inr 1) ^ n)) =' &0)

/-- The formula `1 < ϖ ∧ ∀ γ, 1 < γ → ϖ ≤ γ` of the language of ordered groups, in one bound
variable `ϖ`: `ϖ` is the least element greater than `1`. -/
def isLeastOneLtFormula : orderedGroup.BoundedFormula Empty 1 :=
  (LHom.sumInl.onTerm (1 : Language.group.Term _)).lt &0 ⊓
    ∀' ((LHom.sumInl.onTerm (1 : Language.group.Term _)).lt &1 ⟹ (&0 : orderedGroup.Term _).le &1)

/-- The sentence `∃ ϖ, (1 < ϖ ∧ ∀ γ, 1 < γ → ϖ ≤ γ) ∧ ∀ γ, ∃ k < n, ∃ δ, γ = ϖ ^ k * δ ^ n` of the
language of ordered groups. -/
noncomputable def zGroupSentence (n : ℕ) : orderedGroup.Sentence :=
  ∃' (isLeastOneLtFormula ⊓ ∀' BoundedFormula.iSup fun k : Fin n =>
    ∃' ((&1 : orderedGroup.Term _) =' LHom.sumInl.onTerm
      (group.wordTerm (FreeGroup.of (Sum.inr 0) ^ (k : ℕ) * FreeGroup.of (Sum.inr 2) ^ n))))

end OrderedGroup

end TauCeti

namespace FirstOrder.Language.Theory

open TauCeti TauCeti.OrderedGroup

/-- The theory of ordered abelian groups, written multiplicatively: the group axioms, the axioms of
a linear order, commutativity, and `x ≤ y → x * z ≤ y * z`. -/
def orderedAbelianGroup : orderedGroup.Theory :=
  LHom.sumInl.onTheory Theory.group ∪ orderedGroup.linearOrderTheory ∪
    {mulCommSentence, mulRightMonoSentence}

/-- The theory of nontrivial divisible ordered abelian groups, written multiplicatively: the theory
of ordered abelian groups, the existence of two distinct elements, and the existence of `n`-th roots
for every `n ≥ 1`. -/
noncomputable def doag : orderedGroup.Theory :=
  orderedAbelianGroup ∪ {Sentence.cardGe orderedGroup 2} ∪
    Set.range fun n : ℕ => rootSentence (n + 1)

/-- The theory of `ℤ`-groups, written multiplicatively: the theory of ordered abelian groups and,
for every `n ≥ 1`, the existence of a least element `ϖ > 1` such that every element is
`ϖ ^ k * δ ^ n` for some `k < n`. -/
noncomputable def zGroup : orderedGroup.Theory :=
  orderedAbelianGroup ∪ Set.range fun n : ℕ => zGroupSentence (n + 1)

/-- The axioms of the theory of ordered abelian groups. -/
theorem orderedAbelianGroup_def :
    orderedAbelianGroup = LHom.sumInl.onTheory Theory.group ∪ orderedGroup.linearOrderTheory ∪
      {mulCommSentence, mulRightMonoSentence} :=
  (rfl)

/-- The axioms of the theory of nontrivial divisible ordered abelian groups. -/
theorem doag_def :
    doag = orderedAbelianGroup ∪ {Sentence.cardGe orderedGroup 2} ∪
      Set.range fun n : ℕ => rootSentence (n + 1) :=
  (rfl)

/-- The axioms of the theory of `ℤ`-groups. -/
theorem zGroup_def :
    zGroup = orderedAbelianGroup ∪ Set.range fun n : ℕ => zGroupSentence (n + 1) :=
  (rfl)

/-- The group axioms, along `LHom.sumInl`, are axioms of the theory of ordered abelian groups. -/
theorem onTheory_group_subset_orderedAbelianGroup :
    LHom.sumInl.onTheory Theory.group ⊆ orderedAbelianGroup := by
  rw [orderedAbelianGroup_def]
  exact Set.subset_union_left.trans Set.subset_union_left

/-- The axioms of a linear order are axioms of the theory of ordered abelian groups. -/
theorem linearOrderTheory_subset_orderedAbelianGroup :
    orderedGroup.linearOrderTheory ⊆ orderedAbelianGroup := by
  rw [orderedAbelianGroup_def]
  exact Set.subset_union_right.trans Set.subset_union_left

/-- Commutativity is an axiom of the theory of ordered abelian groups. -/
theorem mulCommSentence_mem_orderedAbelianGroup : mulCommSentence ∈ orderedAbelianGroup := by
  simp [orderedAbelianGroup_def]

/-- The compatibility `x ≤ y → x * z ≤ y * z` is an axiom of the theory of ordered abelian
groups. -/
theorem mulRightMonoSentence_mem_orderedAbelianGroup :
    mulRightMonoSentence ∈ orderedAbelianGroup := by
  simp [orderedAbelianGroup_def]

/-- The theory of ordered abelian groups is contained in the theory of nontrivial divisible ordered
abelian groups. -/
theorem orderedAbelianGroup_subset_doag : orderedAbelianGroup ⊆ doag := by
  rw [doag_def]
  exact Set.subset_union_left.trans Set.subset_union_left

/-- Nontriviality is an axiom of the theory of nontrivial divisible ordered abelian groups. -/
theorem cardGe_two_mem_doag : Sentence.cardGe orderedGroup 2 ∈ doag := by
  rw [doag_def]
  exact Set.subset_union_left (Set.subset_union_right (Set.mem_singleton _))

/-- For `n ≠ 0`, the existence of `n`-th roots is an axiom of the theory of nontrivial divisible
ordered abelian groups. -/
theorem rootSentence_mem_doag {n : ℕ} (hn : n ≠ 0) : rootSentence n ∈ doag := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [doag_def]
  exact Set.subset_union_right (Set.mem_range_self n)

/-- The theory of ordered abelian groups is contained in the theory of `ℤ`-groups. -/
theorem orderedAbelianGroup_subset_zGroup : orderedAbelianGroup ⊆ zGroup := by
  rw [zGroup_def]
  exact Set.subset_union_left

/-- For `n ≠ 0`, the sentence `zGroupSentence n` is an axiom of the theory of `ℤ`-groups. -/
theorem zGroupSentence_mem_zGroup {n : ℕ} (hn : n ≠ 0) : zGroupSentence n ∈ zGroup := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [zGroup_def]
  exact Set.subset_union_right (Set.mem_range_self n)

end FirstOrder.Language.Theory

namespace TauCeti

namespace OrderedGroup

open FirstOrder FirstOrder.Language BoundedFormula Structure

section Realize

attribute [local instance] Group.structureOfGroup orderedGroupStructure

/-- The sentence `mulCommSentence` holds exactly when multiplication is commutative. -/
@[simp]
theorem realize_mulCommSentence {Γ : Type*} [One Γ] [Inv Γ] [Mul Γ] [LE Γ] :
    Γ ⊨ mulCommSentence ↔ ∀ x y : Γ, x * y = y * x := by
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  rw [mulCommSentence, LHom.realize_onSentence]
  simp [Sentence.Realize, Formula.Realize, Fin.snoc]

/-- The sentence `mulRightMonoSentence` holds exactly when multiplication on the right is
monotone. -/
@[simp]
theorem realize_mulRightMonoSentence {Γ : Type*} [One Γ] [Inv Γ] [Mul Γ] [LE Γ] :
    Γ ⊨ mulRightMonoSentence ↔ ∀ x y z : Γ, x ≤ y → x * z ≤ y * z := by
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  simp [mulRightMonoSentence, LHom.realize_onTerm, Sentence.Realize, Formula.Realize, Fin.snoc,
    Term.realize_le]

/-- The sentence `rootSentence n` holds in a group exactly when every element is an `n`-th
power. -/
@[simp]
theorem realize_rootSentence {Γ : Type*} [Group Γ] [LE Γ] (n : ℕ) :
    Γ ⊨ rootSentence n ↔ ∀ x : Γ, ∃ y, y ^ n = x := by
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  simp [rootSentence, LHom.realize_onTerm, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- The formula `isLeastOneLtFormula` holds of `ϖ` exactly when `ϖ` is the least element greater
than `1`. -/
@[simp]
theorem realize_isLeastOneLtFormula {Γ : Type*} [One Γ] [Inv Γ] [Mul Γ] [Preorder Γ]
    (v : Empty → Γ) (xs : Fin 1 → Γ) :
    isLeastOneLtFormula.Realize v xs ↔ IsLeast {γ : Γ | 1 < γ} (xs 0) := by
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  simp only [isLeastOneLtFormula, realize_inf, realize_all, realize_imp, Term.realize_lt,
    Term.realize_le, LHom.realize_onTerm, Group.realize_one]
  simp [Fin.snoc, IsLeast, lowerBounds]

/-- The sentence `zGroupSentence n` holds in an ordered group exactly when there is a least
element `ϖ > 1` such that every element is `ϖ ^ k * δ ^ n` for some `k < n`. -/
@[simp]
theorem realize_zGroupSentence {Γ : Type*} [Group Γ] [Preorder Γ] (n : ℕ) :
    Γ ⊨ zGroupSentence n ↔ ∃ ϖ : Γ, IsLeast {γ : Γ | 1 < γ} ϖ ∧
      ∀ γ : Γ, ∃ k < n, ∃ δ : Γ, γ = ϖ ^ k * δ ^ n := by
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  simp only [zGroupSentence, Sentence.Realize, Formula.Realize, realize_ex, realize_inf,
    realize_isLeastOneLtFormula, realize_all, realize_iSup, realize_bdEqual, LHom.realize_onTerm,
    group.realize_wordTerm]
  simp [Fin.snoc, Fin.exists_iff]

end Realize

section Models

attribute [local instance] Group.structureOfGroup orderedGroupStructure

/-- An ordered abelian group is a model of the theory of ordered abelian groups. -/
instance model_orderedAbelianGroup (Γ : Type*) [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] : Γ ⊨ Theory.orderedAbelianGroup := by
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  simp only [Theory.orderedAbelianGroup_def, Theory.model_union_iff, Theory.model_insert_iff,
    Theory.model_singleton_iff, LHom.onTheory_model, realize_mulCommSentence,
    realize_mulRightMonoSentence]
  exact ⟨⟨Group.model_group Γ, model_linearOrder⟩, mul_comm,
    fun _ _ z h => mul_le_mul_left h z⟩

/-- An ordered abelian group is a model of the theory of nontrivial divisible ordered abelian
groups exactly when it is nontrivial and every element has an `n`-th root for every `n ≥ 1`. -/
theorem model_doag_iff (Γ : Type*) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ] :
    Γ ⊨ Theory.doag ↔ Nontrivial Γ ∧ IsRootableBy Γ ℕ := by
  have hrange : Γ ⊨ Set.range (fun n : ℕ => rootSentence (n + 1)) ↔
      ∀ n : ℕ, ∀ x : Γ, ∃ y, y ^ (n + 1) = x := by
    simp [Theory.model_iff]
  rw [Theory.doag_def, Theory.model_union_iff, Theory.model_union_iff, Theory.model_singleton_iff,
    Sentence.realize_cardGe_two_iff, hrange, isRootableBy_iff_pow_surjective]
  refine ⟨fun ⟨⟨_, h⟩, hroot⟩ => ⟨h, fun {n} hn => ?_⟩,
    fun ⟨h, hroot⟩ => ⟨⟨inferInstance, h⟩, fun n => hroot n.succ_ne_zero⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact hroot n

/-- A nontrivial ordered abelian group in which every element has an `n`-th root for every
`n ≥ 1` is a model of the theory of nontrivial divisible ordered abelian groups. -/
instance model_doag (Γ : Type*) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    [Nontrivial Γ] [IsRootableBy Γ ℕ] : Γ ⊨ Theory.doag :=
  (model_doag_iff Γ).2 ⟨inferInstance, inferInstance⟩

/-- `Multiplicative ℚ` is a model of the theory of nontrivial divisible ordered abelian groups. -/
theorem model_doag_multiplicative_rat : Multiplicative ℚ ⊨ Theory.doag :=
  inferInstance

/-- `Multiplicative ℤ` is not divisible: the generator `Multiplicative.ofAdd 1` has no square
root. -/
theorem not_model_doag_multiplicative_int : ¬ Multiplicative ℤ ⊨ Theory.doag := by
  rw [model_doag_iff]
  rintro ⟨-, h⟩
  obtain ⟨y, hy⟩ := IsRootableBy.exists_root (Multiplicative.ofAdd (1 : ℤ)) (two_ne_zero (α := ℕ))
  have := congrArg Multiplicative.toAdd hy
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at this
  omega

/-- An ordered abelian group is a model of the theory of `ℤ`-groups exactly when it is a
`ℤ`-group. -/
theorem model_zGroup_iff (Γ : Type*) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ] :
    Γ ⊨ Theory.zGroup ↔ IsPresburgerGroup Γ := by
  have hrange : Γ ⊨ Set.range (fun n : ℕ => zGroupSentence (n + 1)) ↔
      ∀ n : ℕ, Γ ⊨ zGroupSentence (n + 1) := by
    simp [Theory.model_iff]
  rw [Theory.zGroup_def, Theory.model_union_iff, hrange]
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨inferInstance, fun n => ?_⟩⟩
  · -- The least element `ϖ > 1` given by the first axiom serves every `n`, by uniqueness.
    obtain ⟨ϖ, hϖ, -⟩ := (realize_zGroupSentence 1).1 (h 0)
    refine (isPresburgerGroup_iff_of_isLeast hϖ).2 fun n hn γ => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
    obtain ⟨ϖ', hϖ', hdec⟩ := (realize_zGroupSentence (n + 1)).1 (h n)
    obtain rfl : ϖ' = ϖ := hϖ'.unique hϖ
    exact hdec γ
  · obtain ⟨ϖ, hϖ⟩ := h.exists_isLeast
    exact (realize_zGroupSentence _).2
      ⟨ϖ, hϖ, (isPresburgerGroup_iff_of_isLeast hϖ).1 h (n + 1) n.succ_pos⟩

/-- A `ℤ`-group is a model of the theory of `ℤ`-groups. -/
theorem model_zGroup {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    (h : IsPresburgerGroup Γ) : Γ ⊨ Theory.zGroup :=
  (model_zGroup_iff Γ).2 h

/-- `Multiplicative ℤ` is a model of the theory of `ℤ`-groups. -/
theorem model_zGroup_multiplicative_int : Multiplicative ℤ ⊨ Theory.zGroup :=
  model_zGroup isPresburgerGroup_multiplicative_int

/-- `Multiplicative ℚ` is not a model of the theory of `ℤ`-groups, being densely ordered. -/
theorem not_model_zGroup_multiplicative_rat : ¬ Multiplicative ℚ ⊨ Theory.zGroup := by
  rw [model_zGroup_iff]
  exact fun h => h.not_denselyOrdered inferInstance

end Models

section OfStructure

attribute [local instance] Group.structureOfGroup

/-- An `orderedGroup`-structure is `orderedGroupStructure Γ` as soon as the operations and the order
of `Γ` are the interpretations of its symbols. -/
theorem orderedGroupStructure_eq {Γ : Type*} [S : orderedGroup.Structure Γ] [One Γ] [Inv Γ]
    [Mul Γ] [LE Γ] (one : (1 : Γ) = funMap (L := orderedGroup) (Sum.inl Group.oneFunc) ![])
    (inv : ∀ x : Γ, x⁻¹ = funMap (L := orderedGroup) (Sum.inl Group.invFunc) ![x])
    (mul : ∀ x y : Γ, x * y = funMap (L := orderedGroup) (Sum.inl Group.mulFunc) ![x, y])
    (le : ∀ x y : Γ, x ≤ y ↔ RelMap (leSymb : orderedGroup.Relations 2) ![x, y]) :
    orderedGroupStructure Γ = S := by
  apply Language.Structure.ext
  · funext n f xs
    rcases f with f | f
    · -- `LHom.reduct` interprets each group symbol as its image under `LHom.sumInl`, by definition.
      rw [orderedGroupStructure_funMap]
      exact congrArg (fun T : Language.group.Structure Γ => T.funMap f xs)
        (Group.structureOfGroup_eq (S := (LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ)
          one inv mul)
    · exact isEmptyElim f
  · funext n r xs
    rcases r with r | r
    · exact isEmptyElim r
    · cases r
      refine propext ((relMap_leSymb xs).trans ((le _ _).trans (iff_of_eq (congrArg _ ?_))))
      exact funext fun i => by fin_cases i <;> rfl

end OfStructure

section OfModel

variable (Γ : Type*) [orderedGroup.Structure Γ]

/-- A model of the theory of nontrivial divisible ordered abelian groups is a model of the theory
of ordered abelian groups. -/
instance [h : Γ ⊨ Theory.doag] : Γ ⊨ Theory.orderedAbelianGroup :=
  h.mono Theory.orderedAbelianGroup_subset_doag

/-- A model of the theory of ordered abelian groups is a model of the theory of linear orders. -/
instance [h : Γ ⊨ Theory.orderedAbelianGroup] : Γ ⊨ orderedGroup.linearOrderTheory :=
  h.mono Theory.linearOrderTheory_subset_orderedAbelianGroup

/-- A model of the theory of nontrivial divisible ordered abelian groups is nontrivial. -/
theorem nontrivial_of_doag [Γ ⊨ Theory.doag] : Nontrivial Γ :=
  Sentence.realize_cardGe_two_iff.1 <|
    Theory.realize_sentence_of_mem (M := Γ) Theory.doag Theory.cardGe_two_mem_doag

/-- A model of the theory of `ℤ`-groups is a model of the theory of ordered abelian groups. -/
instance [h : Γ ⊨ Theory.zGroup] : Γ ⊨ Theory.orderedAbelianGroup :=
  h.mono Theory.orderedAbelianGroup_subset_zGroup

/-- The linear order carried by a model of the theory of linear orders: `x ≤ y` is the
interpretation of the symbol `≤`. -/
@[instance_reducible] noncomputable def linearOrderOfModel [Γ ⊨ orderedGroup.linearOrderTheory] :
    LinearOrder Γ :=
  letI := Classical.decRel fun x y : Γ => RelMap (leSymb : orderedGroup.Relations 2) ![x, y]
  Language.linearOrderOfModels orderedGroup Γ

/-- The order `linearOrderOfModel` is the interpretation of the symbol `≤`. -/
theorem linearOrderOfModel_le [Γ ⊨ orderedGroup.linearOrderTheory] (x y : Γ) :
    letI := linearOrderOfModel Γ
    x ≤ y ↔ RelMap (leSymb : orderedGroup.Relations 2) ![x, y] :=
  Iff.rfl

variable [Γ ⊨ Theory.orderedAbelianGroup]

/-- The group-language reduct of a model of the theory of ordered abelian groups is a model of the
theory of groups. -/
private theorem model_group_reduct :
    @Theory.Model _ Γ ((LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ) Theory.group :=
  (@LHom.onTheory_model _ _ Γ ((LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ) _
    LHom.sumInl _ Theory.group).1
      (Theory.Model.mono ‹_› Theory.onTheory_group_subset_orderedAbelianGroup)

/-- An axiom of the theory of ordered abelian groups holds when it is read through the group
carried by the group-language reduct of a model and through `linearOrderOfModel`. -/
private theorem realize_groupOfModel {φ : orderedGroup.Sentence}
    (hφ : φ ∈ Theory.orderedAbelianGroup) :
    letI : Language.group.Structure Γ := (LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ
    letI : Γ ⊨ Theory.group := model_group_reduct Γ
    letI := Group.groupOfModel Γ
    letI := linearOrderOfModel Γ
    @Sentence.Realize orderedGroup Γ (orderedGroupStructure Γ) φ := by
  let : Language.group.Structure Γ := (LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ
  let : Γ ⊨ Theory.group := model_group_reduct Γ
  let := Group.groupOfModel Γ
  let := linearOrderOfModel Γ
  -- `LHom.reduct` interprets each group symbol as its image under `LHom.sumInl`, by definition,
  -- so the characterizations of `Group.groupOfModel` read the symbols of the model.
  rw [orderedGroupStructure_eq (Group.groupOfModel_one Γ) (Group.groupOfModel_inv Γ)
    (Group.groupOfModel_mul Γ) (linearOrderOfModel_le Γ)]
  exact Theory.realize_sentence_of_mem _ hφ

/-- The commutative group carried by a model of the theory of ordered abelian groups: its
operations are the interpretations of the group symbols. -/
@[instance_reducible] def commGroupOfModel : CommGroup Γ :=
  letI : Language.group.Structure Γ := (LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ
  letI : Γ ⊨ Theory.group := model_group_reduct Γ
  letI := Group.groupOfModel Γ
  letI := linearOrderOfModel Γ
  { Group.groupOfModel Γ with
    mul_comm := realize_mulCommSentence.1
      (realize_groupOfModel Γ Theory.mulCommSentence_mem_orderedAbelianGroup) }

-- In the following three lemmas, `LHom.reduct` interprets each group symbol as its image under
-- `LHom.sumInl` by definition, so the characterizations of `Group.groupOfModel` apply.

/-- The identity of `commGroupOfModel` is the interpretation of the identity symbol. -/
theorem commGroupOfModel_one :
    letI := commGroupOfModel Γ
    (1 : Γ) = funMap (L := orderedGroup) (Sum.inl Group.oneFunc) ![] :=
  @Group.groupOfModel_one Γ ((LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ)
    (model_group_reduct Γ)

/-- Inversion in `commGroupOfModel` is the interpretation of the inverse symbol. -/
theorem commGroupOfModel_inv (x : Γ) :
    letI := commGroupOfModel Γ
    x⁻¹ = funMap (L := orderedGroup) (Sum.inl Group.invFunc) ![x] :=
  @Group.groupOfModel_inv Γ ((LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ)
    (model_group_reduct Γ) x

/-- Multiplication in `commGroupOfModel` is the interpretation of the multiplication symbol. -/
theorem commGroupOfModel_mul (x y : Γ) :
    letI := commGroupOfModel Γ
    x * y = funMap (L := orderedGroup) (Sum.inl Group.mulFunc) ![x, y] :=
  @Group.groupOfModel_mul Γ ((LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ)
    (model_group_reduct Γ) x y

/-- Interpreting the group and the order carried by a model of the theory of ordered abelian
groups through `orderedGroupStructure` recovers the structure of the model. -/
theorem orderedGroupStructure_of_orderedAbelianGroup :
    letI := commGroupOfModel Γ
    letI := linearOrderOfModel Γ
    orderedGroupStructure Γ = ‹_› := by
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  exact orderedGroupStructure_eq (commGroupOfModel_one Γ) (commGroupOfModel_inv Γ)
    (commGroupOfModel_mul Γ) (linearOrderOfModel_le Γ)

/-- The group and the order carried by a model of the theory of ordered abelian groups form an
ordered abelian group. -/
theorem isOrderedMonoid_of_orderedAbelianGroup :
    letI := commGroupOfModel Γ
    letI := linearOrderOfModel Γ
    IsOrderedMonoid Γ := by
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  have h : Γ ⊨ mulRightMonoSentence :=
    Theory.realize_sentence_of_mem Theory.orderedAbelianGroup
      Theory.mulRightMonoSentence_mem_orderedAbelianGroup
  rw [← orderedGroupStructure_of_orderedAbelianGroup Γ, realize_mulRightMonoSentence] at h
  exact { mul_le_mul_left := fun x y hxy z => h x y z hxy }

end OfModel

section ModelClasses

variable (Γ : Type*) [orderedGroup.Structure Γ]

/-- In the group carried by a model of the theory of nontrivial divisible ordered abelian groups,
every element has an `n`-th root for every `n ≥ 1`. -/
theorem isRootableBy_of_doag [h : Γ ⊨ Theory.doag] :
    letI := commGroupOfModel Γ
    IsRootableBy Γ ℕ := by
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  have := isOrderedMonoid_of_orderedAbelianGroup Γ
  have hΓ := h
  rw [← orderedGroupStructure_of_orderedAbelianGroup Γ] at hΓ
  exact ((model_doag_iff Γ).1 hΓ).2

/-- The group and the order carried by a model of the theory of `ℤ`-groups form a `ℤ`-group. -/
theorem isPresburgerGroup_of_zGroup [h : Γ ⊨ Theory.zGroup] :
    letI := commGroupOfModel Γ
    letI := linearOrderOfModel Γ
    IsPresburgerGroup Γ := by
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  have := isOrderedMonoid_of_orderedAbelianGroup Γ
  have hΓ := h
  rw [← orderedGroupStructure_of_orderedAbelianGroup Γ] at hΓ
  exact (model_zGroup_iff Γ).1 hΓ

end ModelClasses

end OrderedGroup

end TauCeti
