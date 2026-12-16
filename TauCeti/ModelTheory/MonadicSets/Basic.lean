/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Semantics
public import TauCeti.ModelTheory.Basic
public import TauCeti.ModelTheory.Semantics
public import TauCeti.ModelTheory.Syntax
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# One-sorted first-order encoding of monadic second-order structures

For an arbitrary first-order language `L : FirstOrder.Language.{u, v}`, this file defines the
one-sorted first-order expansion `L.withMonadicSets := L.sum monadicSet` obtained by adjoining
unary sort predicates `elem` and `set` and a binary membership relation `mem`. An extensional
monadic second-order (Henkin) structure `(N, S)` with `S : Set (Set N)` nonempty is encoded on the
disjoint sum `MonadicSum N S`, whose `L.withMonadicSets`-structure satisfies the sort-partition,
nonemptiness, function-closure, and extensionality axioms `L.monadicSortTheory`.

Conversely, from any `L.withMonadicSets`-structure `A` modeling `L.monadicSortTheory`, we extract
the nonempty element sort `ElemSort L A` (carrying an `L`-structure `elemSortStructure`) and the
nonempty extensional family `L.extractedSets A : Set (Set (ElemSort L A))`, together with a
canonical bijection `L.monadicEquivSum : A ≃ MonadicSum (ElemSort L A) (L.extractedSets A)`.

## Main definitions

* `FirstOrder.Language.monadicSet`, `FirstOrder.Language.withMonadicSets`: the relational sort
  signature `{elem, set, mem}` and the expanded one-sorted language `L.sum monadicSet`.
* `FirstOrder.Language.monadicSortTheory`: the axioms partitioning `elem` and `set`, asserting
  nonemptiness of both sorts, closure of `elem` under all `L`-functions, and extensionality of
  sets over elements.
* `FirstOrder.Language.MonadicSum`: the disjoint sum `elem x | set X` carrying a canonical
  `L.withMonadicSets`-structure and isomorphism builder `MonadicSum.equivCongr`.
* `FirstOrder.Language.ElemSort`, `FirstOrder.Language.extractedSets`,
  `FirstOrder.Language.monadicEquivSum`: extraction of an `L`-structure and extensional set family
  from any model of `L.monadicSortTheory`.

## References

* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press (2001), §§4.3–4.4.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press
  (2009), §I.2.
-/

public section

universe u v u' w w'

namespace FirstOrder

namespace Language

open Structure BoundedFormula Cardinal

section Language

/-- The two sorts of a monadic second-order structure: first-order elements and subsets. -/
inductive MonadicSort : Type
  | elem : MonadicSort
  | set : MonadicSort
  deriving DecidableEq

/-- The three relation symbols added to form a one-sorted encoding of monadic structures: unary sort
predicates `elem` and `set`, and binary membership `mem`. -/
inductive MonadicSetRel : ℕ → Type
  | elem : MonadicSetRel 1
  | set : MonadicSetRel 1
  | mem : MonadicSetRel 2
  deriving DecidableEq

/-- The pure relational language with unary predicates `elem`, `set` and binary `mem`. -/
@[expose] def monadicSet : Language.{0, 0} where
  Functions _ := Empty
  Relations := MonadicSetRel

instance instIsRelationalMonadicSet : monadicSet.IsRelational :=
  fun _ => ⟨Empty.elim⟩

/-- Equivalence identifying the three symbols of `monadicSet` with `Fin 3`. -/
def monadicSetSymbolsEquivFin : monadicSet.Symbols ≃ Fin 3 where
  toFun
    | .inl ⟨_, f⟩ => Empty.elim f
    | .inr ⟨1, .elem⟩ => 0
    | .inr ⟨1, .set⟩ => 1
    | .inr ⟨2, .mem⟩ => 2
  invFun
    | 0 => .inr ⟨1, .elem⟩
    | 1 => .inr ⟨1, .set⟩
    | 2 => .inr ⟨2, .mem⟩
  left_inv
    | .inl ⟨_, f⟩ => Empty.elim f
    | .inr ⟨1, .elem⟩ => rfl
    | .inr ⟨1, .set⟩ => rfl
    | .inr ⟨2, .mem⟩ => rfl
  right_inv
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

instance instFintypeMonadicSetSymbols : Fintype monadicSet.Symbols :=
  Fintype.ofEquiv (Fin 3) monadicSetSymbolsEquivFin.symm

@[simp]
theorem card_monadicSet : monadicSet.card = 3 := by
  rw [card, mk_congr monadicSetSymbolsEquivFin, mk_fin, Nat.cast_ofNat]

/-- The one-sorted expansion `L.sum monadicSet` for monadic second-order structures over `L`. -/
abbrev withMonadicSets (L : Language.{u, v}) : Language.{u, v} :=
  L.sum monadicSet

/-- The canonical embedding of `L` into its one-sorted monadic expansion `L.withMonadicSets`. -/
@[expose] def lhomWithMonadicSets (L : Language.{u, v}) : L →ᴸ L.withMonadicSets :=
  LHom.sumInl

theorem lhomWithMonadicSets_injective (L : Language.{u, v}) : L.lhomWithMonadicSets.Injective :=
  LHom.sumInl_injective

/-- Every `L.withMonadicSets`-term is uniquely the image of an `L`-term, because `monadicSet`
introduces no function symbols. -/
theorem onTerm_lhomWithMonadicSets_bijective (L : Language.{u, v}) (α : Type u') :
    Function.Bijective (L.lhomWithMonadicSets.onTerm (α := α)) := by
  refine ⟨L.lhomWithMonadicSets_injective.onTerm_injective, fun t => ?_⟩
  induction t with
  | var x => exact ⟨.var x, rfl⟩
  | func f ts ih =>
    rcases f with f | f
    · choose gs hgs using ih
      refine ⟨.func f gs, ?_⟩
      simp only [LHom.onTerm, lhomWithMonadicSets, LHom.sumInl_onFunction]
      congr 1; exact funext hgs
    · exact Empty.elim f

@[simp]
theorem card_withMonadicSets (L : Language.{u, v}) : L.withMonadicSets.card = L.card + 3 := by
  simp only [withMonadicSets, card_sum, card_monadicSet, lift_id', lift_ofNat]

theorem max_card_withMonadicSets_aleph0 (L : Language.{u, v}) :
    max L.withMonadicSets.card ℵ₀ = max L.card ℵ₀ := by
  rw [card_withMonadicSets]
  rcases le_or_gt ℵ₀ L.card with h | h
  · have h3 : (3 : Cardinal.{max u v}) ≤ L.card := (natCast_le_aleph0 (n := 3)).trans h
    rw [max_eq_left (h.trans (le_add_right le_rfl)), max_eq_left h,
      Cardinal.add_eq_left h h3]
  · have hsum : L.card + 3 < ℵ₀ := add_lt_aleph0 h (natCast_lt_aleph0 (n := 3))
    rw [max_eq_right hsum.le, max_eq_right h.le]

/-- Equivalence splitting `L.withMonadicSets.Symbols` into `L.Symbols` and `monadicSet.Symbols`. -/
def withMonadicSetsSymbolsEquiv (L : Language.{u, v}) :
    L.withMonadicSets.Symbols ≃ L.Symbols ⊕ monadicSet.Symbols where
  toFun
    | .inl ⟨n, .inl f⟩ => .inl (.inl ⟨n, f⟩)
    | .inl ⟨n, .inr f⟩ => .inr (.inl ⟨n, f⟩)
    | .inr ⟨n, .inl R⟩ => .inl (.inr ⟨n, R⟩)
    | .inr ⟨n, .inr R⟩ => .inr (.inr ⟨n, R⟩)
  invFun
    | .inl (.inl ⟨n, f⟩) => .inl ⟨n, .inl f⟩
    | .inl (.inr ⟨n, R⟩) => .inr ⟨n, .inl R⟩
    | .inr (.inl ⟨n, f⟩) => .inl ⟨n, .inr f⟩
    | .inr (.inr ⟨n, R⟩) => .inr ⟨n, .inr R⟩
  left_inv
    | .inl ⟨_, .inl _⟩ | .inl ⟨_, .inr _⟩ | .inr ⟨_, .inl _⟩ | .inr ⟨_, .inr _⟩ => rfl
  right_inv
    | .inl (.inl _) | .inl (.inr _) | .inr (.inl _) | .inr (.inr _) => rfl

instance instFiniteWithMonadicSetsSymbols (L : Language.{u, v}) [Finite L.Symbols] :
    Finite L.withMonadicSets.Symbols := by
  have : Finite monadicSet.Symbols := Finite.of_fintype _
  exact Finite.of_equiv _ L.withMonadicSetsSymbolsEquiv.symm

instance instCountableWithMonadicSetsSymbols (L : Language.{u, v}) [Countable L.Symbols] :
    Countable L.withMonadicSets.Symbols :=
  L.withMonadicSetsSymbolsEquiv.countable_iff.2 inferInstance

/-- The unary relation symbol naming first-order elements in `L.withMonadicSets`. -/
@[expose] def monadicElemRel (L : Language.{u, v}) : L.withMonadicSets.Relations 1 :=
  Sum.inr .elem

/-- The unary relation symbol naming sets in `L.withMonadicSets`. -/
@[expose] def monadicSetRel (L : Language.{u, v}) : L.withMonadicSets.Relations 1 :=
  Sum.inr .set

/-- The binary membership relation symbol in `L.withMonadicSets`. -/
@[expose] def monadicMemRel (L : Language.{u, v}) : L.withMonadicSets.Relations 2 :=
  Sum.inr .mem

end Language

section SortFormulas

variable (L : Language.{u, v})

/-- Semantic predicate asserting that `x` belongs to the element sort in `A`. -/
def IsElem {A : Type w} [L.withMonadicSets.Structure A] (x : A) : Prop :=
  RelMap (L := L.withMonadicSets) L.monadicElemRel ![x]

/-- Semantic predicate asserting that `X` belongs to the set sort in `A`. -/
def IsSet {A : Type w} [L.withMonadicSets.Structure A] (X : A) : Prop :=
  RelMap (L := L.withMonadicSets) L.monadicSetRel ![X]

/-- Semantic membership `x ∈ X` in an `L.withMonadicSets`-structure `A`. -/
def MonadicMem {A : Type w} [L.withMonadicSets.Structure A] (x X : A) : Prop :=
  RelMap (L := L.withMonadicSets) L.monadicMemRel ![x, X]

theorem isElem_iff_relMap {A : Type w} [L.withMonadicSets.Structure A] (x : A) :
    L.IsElem x ↔ RelMap (L := L.withMonadicSets) L.monadicElemRel ![x] := by
  rw [IsElem]

theorem isSet_iff_relMap {A : Type w} [L.withMonadicSets.Structure A] (X : A) :
    L.IsSet X ↔ RelMap (L := L.withMonadicSets) L.monadicSetRel ![X] := by
  rw [IsSet]

theorem monadicMem_iff_relMap {A : Type w} [L.withMonadicSets.Structure A] (x X : A) :
    L.MonadicMem x X ↔ RelMap (L := L.withMonadicSets) L.monadicMemRel ![x, X] := by
  rw [MonadicMem]

/-- Atomic formula asserting that `t` has sort `elem`. -/
def elemFormula {α : Type u'} {n : ℕ} (t : L.withMonadicSets.Term (α ⊕ Fin n)) :
    L.withMonadicSets.BoundedFormula α n :=
  L.monadicElemRel.boundedFormula₁ t

/-- Atomic formula asserting that `t` has sort `set`. -/
def setFormula {α : Type u'} {n : ℕ} (t : L.withMonadicSets.Term (α ⊕ Fin n)) :
    L.withMonadicSets.BoundedFormula α n :=
  L.monadicSetRel.boundedFormula₁ t

/-- Atomic formula asserting membership `t₁ ∈ t₂`. -/
def memFormula {α : Type u'} {n : ℕ} (t₁ t₂ : L.withMonadicSets.Term (α ⊕ Fin n)) :
    L.withMonadicSets.BoundedFormula α n :=
  L.monadicMemRel.boundedFormula₂ t₁ t₂

/-- Universal quantification relativized to the element sort. -/
def allElem {α : Type u'} {n : ℕ} (φ : L.withMonadicSets.BoundedFormula α (n + 1)) :
    L.withMonadicSets.BoundedFormula α n :=
  ∀' (L.elemFormula &(Fin.last n) ⟹ φ)

/-- Universal quantification relativized to the set sort. -/
def allSet {α : Type u'} {n : ℕ} (φ : L.withMonadicSets.BoundedFormula α (n + 1)) :
    L.withMonadicSets.BoundedFormula α n :=
  ∀' (L.setFormula &(Fin.last n) ⟹ φ)

/-- Existential quantification relativized to the element sort. -/
@[expose] def exElem {α : Type u'} {n : ℕ} (φ : L.withMonadicSets.BoundedFormula α (n + 1)) :
    L.withMonadicSets.BoundedFormula α n :=
  ∼(L.allElem (∼φ))

/-- Existential quantification relativized to the set sort. -/
@[expose] def exSet {α : Type u'} {n : ℕ} (φ : L.withMonadicSets.BoundedFormula α (n + 1)) :
    L.withMonadicSets.BoundedFormula α n :=
  ∼(L.allSet (∼φ))

/-- Element-sorted universal closure of a parameter-free `L.withMonadicSets`-formula. -/
def allElems : {n : ℕ} → L.withMonadicSets.BoundedFormula Empty n → L.withMonadicSets.Sentence
  | 0, φ => φ
  | _ + 1, φ => allElems (L.allElem φ)

@[simp]
theorem realize_elemFormula {A : Type w} [L.withMonadicSets.Structure A] {α : Type u'} {n : ℕ}
    (t : L.withMonadicSets.Term (α ⊕ Fin n)) {v : α → A} {xs : Fin n → A} :
    (L.elemFormula t).Realize v xs ↔ L.IsElem (t.realize (Sum.elim v xs)) :=
  realize_rel₁

@[simp]
theorem realize_setFormula {A : Type w} [L.withMonadicSets.Structure A] {α : Type u'} {n : ℕ}
    (t : L.withMonadicSets.Term (α ⊕ Fin n)) {v : α → A} {xs : Fin n → A} :
    (L.setFormula t).Realize v xs ↔ L.IsSet (t.realize (Sum.elim v xs)) :=
  realize_rel₁

@[simp]
theorem realize_memFormula {A : Type w} [L.withMonadicSets.Structure A] {α : Type u'} {n : ℕ}
    (t₁ t₂ : L.withMonadicSets.Term (α ⊕ Fin n)) {v : α → A} {xs : Fin n → A} :
    (L.memFormula t₁ t₂).Realize v xs ↔
      L.MonadicMem (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) :=
  realize_rel₂

@[simp]
theorem realize_allElem {A : Type w} [L.withMonadicSets.Structure A] {α : Type u'} {n : ℕ}
    (φ : L.withMonadicSets.BoundedFormula α (n + 1)) {v : α → A} {xs : Fin n → A} :
    (L.allElem φ).Realize v xs ↔ ∀ a : A, L.IsElem a → φ.Realize v (Fin.snoc xs a) := by
  simp [allElem]

@[simp]
theorem realize_allSet {A : Type w} [L.withMonadicSets.Structure A] {α : Type u'} {n : ℕ}
    (φ : L.withMonadicSets.BoundedFormula α (n + 1)) {v : α → A} {xs : Fin n → A} :
    (L.allSet φ).Realize v xs ↔ ∀ X : A, L.IsSet X → φ.Realize v (Fin.snoc xs X) := by
  simp [allSet]

@[simp]
theorem realize_exElem {A : Type w} [L.withMonadicSets.Structure A] {α : Type u'} {n : ℕ}
    (φ : L.withMonadicSets.BoundedFormula α (n + 1)) {v : α → A} {xs : Fin n → A} :
    (L.exElem φ).Realize v xs ↔ ∃ a : A, L.IsElem a ∧ φ.Realize v (Fin.snoc xs a) := by
  simp [exElem]

@[simp]
theorem realize_exSet {A : Type w} [L.withMonadicSets.Structure A] {α : Type u'} {n : ℕ}
    (φ : L.withMonadicSets.BoundedFormula α (n + 1)) {v : α → A} {xs : Fin n → A} :
    (L.exSet φ).Realize v xs ↔ ∃ X : A, L.IsSet X ∧ φ.Realize v (Fin.snoc xs X) := by
  simp [exSet]

@[simp]
theorem realize_allElems {A : Type w} [L.withMonadicSets.Structure A] {n : ℕ}
    (φ : L.withMonadicSets.BoundedFormula Empty n) :
    A ⊨ L.allElems φ ↔ ∀ xs : Fin n → A, (∀ i, L.IsElem (xs i)) → φ.Realize Empty.elim xs := by
  induction n with
  | zero =>
    simp only [allElems, Sentence.Realize, Formula.Realize]
    rw [Unique.eq_default (Empty.elim : Empty → A)]
    exact ⟨fun h xs _ => Subsingleton.elim xs default ▸ h, fun h => h default fun i => i.elim0⟩
  | succ n ih =>
    simp only [allElems, ih, realize_allElem]
    refine ⟨fun h xs hxs => ?_, fun h xs hxs a ha => ?_⟩
    · simpa [Fin.snoc_init_self] using
        h (Fin.init xs) (fun i => hxs i.castSucc) (xs (Fin.last n)) (hxs (Fin.last n))
    · exact h (Fin.snoc xs a) fun i =>
        Fin.lastCases (by simpa using ha) (fun j => by simpa using hxs j) i

end SortFormulas

section SortTheory

variable (L : Language.{u, v})

/-- Axiom asserting that every element of the universe is an element iff it is not a set. -/
def monadicPartitionSentence : L.withMonadicSets.Sentence :=
  ∀' (L.elemFormula &0 ⇔ ∼(L.setFormula &0))

/-- Axiom asserting that the element sort is nonempty. -/
def monadicElemNonemptySentence : L.withMonadicSets.Sentence :=
  ∃' (L.elemFormula &0)

/-- Axiom asserting that the set sort is nonempty. -/
def monadicSetNonemptySentence : L.withMonadicSets.Sentence :=
  ∃' (L.setFormula &0)

/-- Axiom asserting that `f` maps tuples of elements into the element sort. -/
def monadicFunClosedSentence {n : ℕ} (f : L.Functions n) : L.withMonadicSets.Sentence :=
  L.allElems (L.elemFormula (Term.func (L.lhomWithMonadicSets.onFunction f) fun i => &i))

/-- Axiom asserting extensionality of sets over elements: two sets with the same element members
are equal. -/
@[expose] def monadicExtensionalitySentence : L.withMonadicSets.Sentence :=
  L.allSet (L.allSet ((L.allElem (L.memFormula &2 &0 ⇔ L.memFormula &2 &1)) ⟹ (&0 =' &1)))

/-- The first-order theory characterizing one-sorted encodings of extensional monadic
second-order structures over `L`. -/
def monadicSortTheory : L.withMonadicSets.Theory :=
  {L.monadicPartitionSentence, L.monadicElemNonemptySentence, L.monadicSetNonemptySentence,
    L.monadicExtensionalitySentence} ∪
    Set.range fun f : Σ n, L.Functions n => L.monadicFunClosedSentence f.2

@[simp]
theorem realize_monadicPartitionSentence {A : Type w} [L.withMonadicSets.Structure A] :
    A ⊨ L.monadicPartitionSentence ↔ ∀ a : A, L.IsElem a ↔ ¬L.IsSet a := by
  simp [monadicPartitionSentence, Sentence.Realize]

@[simp]
theorem realize_monadicElemNonemptySentence {A : Type w} [L.withMonadicSets.Structure A] :
    A ⊨ L.monadicElemNonemptySentence ↔ ∃ x : A, L.IsElem x := by
  simp only [monadicElemNonemptySentence, Sentence.Realize, Formula.Realize, realize_ex,
    realize_elemFormula, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  exact exists_congr fun _ => by rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]

@[simp]
theorem realize_monadicSetNonemptySentence {A : Type w} [L.withMonadicSets.Structure A] :
    A ⊨ L.monadicSetNonemptySentence ↔ ∃ X : A, L.IsSet X := by
  simp only [monadicSetNonemptySentence, Sentence.Realize, Formula.Realize, realize_ex,
    realize_setFormula, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  exact exists_congr fun _ => by rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]

@[simp]
theorem realize_monadicFunClosedSentence {A : Type w} [L.withMonadicSets.Structure A]
    {n : ℕ} (f : L.Functions n) :
    A ⊨ L.monadicFunClosedSentence f ↔
      ∀ xs : Fin n → A, (∀ i, L.IsElem (xs i)) →
        L.IsElem (funMap (L := L.withMonadicSets) (Sum.inl f) xs) := by
  simp only [monadicFunClosedSentence, lhomWithMonadicSets, realize_allElems, realize_elemFormula]
  exact forall_congr' fun _ => imp_congr_right fun _ => Iff.rfl

@[simp]
theorem realize_monadicExtensionalitySentence {A : Type w} [L.withMonadicSets.Structure A] :
    A ⊨ L.monadicExtensionalitySentence ↔
      ∀ X Y : A, L.IsSet X → L.IsSet Y →
        (∀ x : A, L.IsElem x → (L.MonadicMem x X ↔ L.MonadicMem x Y)) → X = Y := by
  simp only [monadicExtensionalitySentence, Sentence.Realize, Formula.Realize, realize_allSet,
    realize_imp, realize_allElem, realize_iff, realize_memFormula, realize_bdEqual,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  have h0 (X Y : A) : Fin.snoc (α := fun _ => A)
      (Fin.snoc (α := fun _ => A) (default : Fin 0 → A) X) Y 0 = X := by
    rw [show (0 : Fin 2) = Fin.castSucc (Fin.last 0) from rfl, Fin.snoc_castSucc, Fin.snoc_last]
  have h1 (X Y : A) : Fin.snoc (α := fun _ => A)
      (Fin.snoc (α := fun _ => A) (default : Fin 0 → A) X) Y 1 = Y := by
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  have h0' (X Y x : A) : Fin.snoc (α := fun _ => A)
      (Fin.snoc (α := fun _ => A)
        (Fin.snoc (α := fun _ => A) (default : Fin 0 → A) X) Y) x 0 = X := by
    rw [show (0 : Fin 3) = Fin.castSucc (Fin.castSucc (Fin.last 0)) from rfl, Fin.snoc_castSucc]
    exact h0 X Y
  have h1' (X Y x : A) : Fin.snoc (α := fun _ => A)
      (Fin.snoc (α := fun _ => A)
        (Fin.snoc (α := fun _ => A) (default : Fin 0 → A) X) Y) x 1 = Y := by
    rw [show (1 : Fin 3) = Fin.castSucc (Fin.last 1) from rfl, Fin.snoc_castSucc]
    exact h1 X Y
  have h2' (X Y x : A) : Fin.snoc (α := fun _ => A)
      (Fin.snoc (α := fun _ => A)
        (Fin.snoc (α := fun _ => A) (default : Fin 0 → A) X) Y) x 2 = x := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  simp_rw [h0, h1, h0', h1', h2']
  exact ⟨fun h X Y hX hY hmem => h X hX Y hY hmem, fun h X hX Y hY hmem => h X Y hX hY hmem⟩

theorem mem_monadicSortTheory_iff (φ : L.withMonadicSets.Sentence) :
    φ ∈ L.monadicSortTheory ↔
      φ = L.monadicPartitionSentence ∨ φ = L.monadicElemNonemptySentence ∨
        φ = L.monadicSetNonemptySentence ∨ φ = L.monadicExtensionalitySentence ∨
        ∃ (n : ℕ) (f : L.Functions n), φ = L.monadicFunClosedSentence f := by
  simp only [monadicSortTheory, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range, Sigma.exists, eq_comm]
  tauto

/-- Semantic characterization of models of `L.monadicSortTheory`. -/
theorem monadicSortTheory_model_iff {A : Type w} [L.withMonadicSets.Structure A] :
    A ⊨ L.monadicSortTheory ↔
      (∀ a : A, L.IsElem a ↔ ¬L.IsSet a) ∧
      (∃ x : A, L.IsElem x) ∧
      (∃ X : A, L.IsSet X) ∧
      (∀ X Y : A, L.IsSet X → L.IsSet Y →
        (∀ x : A, L.IsElem x → (L.MonadicMem x X ↔ L.MonadicMem x Y)) → X = Y) ∧
      (∀ (n : ℕ) (f : L.Functions n) (xs : Fin n → A),
        (∀ i, L.IsElem (xs i)) → L.IsElem (funMap (L := L.withMonadicSets) (Sum.inl f) xs)) := by
  simp only [Theory.model_iff, mem_monadicSortTheory_iff]
  constructor
  · intro h
    refine ⟨(L.realize_monadicPartitionSentence).1 (h _ (Or.inl rfl)),
      (L.realize_monadicElemNonemptySentence).1 (h _ (Or.inr (Or.inl rfl))),
      (L.realize_monadicSetNonemptySentence).1 (h _ (Or.inr (Or.inr (Or.inl rfl)))),
      (L.realize_monadicExtensionalitySentence).1 (h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      fun n f => (L.realize_monadicFunClosedSentence f).1
        (h _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, f, rfl⟩)))))⟩
  · rintro ⟨hpart, helem, hset, hext, hfun⟩ φ
      (rfl | rfl | rfl | rfl | ⟨n, f, rfl⟩)
    · exact L.realize_monadicPartitionSentence.2 hpart
    · exact L.realize_monadicElemNonemptySentence.2 helem
    · exact L.realize_monadicSetNonemptySentence.2 hset
    · exact L.realize_monadicExtensionalitySentence.2 hext
    · exact (L.realize_monadicFunClosedSentence f).2 (hfun n f)

section ModelLemmas

variable {L} {A : Type w} [L.withMonadicSets.Structure A] [hA : A ⊨ L.monadicSortTheory]

theorem isElem_iff_not_isSet (a : A) : L.IsElem a ↔ ¬L.IsSet a :=
  (L.monadicSortTheory_model_iff.1 hA).1 a

theorem isSet_iff_not_isElem (a : A) : L.IsSet a ↔ ¬L.IsElem a := by
  rw [L.isElem_iff_not_isSet, not_not]

theorem exists_isElem : ∃ x : A, L.IsElem x :=
  (L.monadicSortTheory_model_iff.1 hA).2.1

theorem exists_isSet : ∃ X : A, L.IsSet X :=
  (L.monadicSortTheory_model_iff.1 hA).2.2.1

theorem ext_of_isSet {X Y : A} (hX : L.IsSet X) (hY : L.IsSet Y)
    (hmem : ∀ x : A, L.IsElem x → (L.MonadicMem x X ↔ L.MonadicMem x Y)) : X = Y :=
  (L.monadicSortTheory_model_iff.1 hA).2.2.2.1 X Y hX hY hmem

theorem isElem_funMap {n : ℕ} (f : L.Functions n) {xs : Fin n → A}
    (hxs : ∀ i, L.IsElem (xs i)) :
    L.IsElem (funMap (L := L.withMonadicSets) (Sum.inl f) xs) :=
  (L.monadicSortTheory_model_iff.1 hA).2.2.2.2 n f xs hxs

end ModelLemmas

end SortTheory

section MonadicSum

/-- Disjoint sum of first-order elements `N` and second-order sets `S : Set (Set N)`, serving as the
carrier of the one-sorted encoding of `(N, S)`. -/
inductive MonadicSum (N : Type w) (S : Set (Set N)) : Type w
  | elem (x : N) : MonadicSum N S
  | set (X : S) : MonadicSum N S

namespace MonadicSum

instance instNonempty {N : Type w} [Nonempty N] (S : Set (Set N)) : Nonempty (MonadicSum N S) :=
  ⟨.elem (Classical.arbitrary N)⟩

/-- Equivalence between `MonadicSum N S` and `N ⊕ S`. -/
def equivSum (N : Type w) (S : Set (Set N)) : MonadicSum N S ≃ N ⊕ S where
  toFun
    | .elem x => .inl x
    | .set X => .inr X
  invFun
    | .inl x => .elem x
    | .inr X => .set X
  left_inv
    | .elem _ | .set _ => rfl
  right_inv
    | .inl _ | .inr _ => rfl

/-- Functorial map on `MonadicSum` sending `.elem x` to `.elem (f x)` and `.set X` to
`.set (g X)`. -/
@[expose] def map {N : Type w} {N' : Type w'} {S : Set (Set N)} {S' : Set (Set N')}
    (f : N → N') (g : S → S') : MonadicSum N S → MonadicSum N' S'
  | .elem x => .elem (f x)
  | .set X => .set (g X)

@[simp]
theorem map_elem {N : Type w} {N' : Type w'} {S : Set (Set N)} {S' : Set (Set N')}
    (f : N → N') (g : S → S') (x : N) :
    map f g (.elem x) = .elem (f x) :=
  rfl

@[simp]
theorem map_set {N : Type w} {N' : Type w'} {S : Set (Set N)} {S' : Set (Set N')}
    (f : N → N') (g : S → S') (X : S) :
    map f g (.set X) = .set (g X) :=
  rfl

@[simp]
theorem elem_injective {N : Type w} {S : Set (Set N)} :
    Function.Injective (elem : N → MonadicSum N S) := fun _ _ h => by
  cases h; rfl

@[simp]
theorem set_injective {N : Type w} {S : Set (Set N)} :
    Function.Injective (set : S → MonadicSum N S) := fun _ _ h => by
  cases h; rfl

@[simp]
theorem elem_ne_set {N : Type w} {S : Set (Set N)} (x : N) (X : S) :
    (elem x : MonadicSum N S) ≠ set X := by
  intro h; cases h

theorem card_eq {N : Type w} (S : Set (Set N)) : #(MonadicSum N S) = #N + #S := by
  rw [mk_congr (equivSum N S), mk_sum, lift_id', lift_id']

/-- Canonical `L.withMonadicSets`-structure on `MonadicSum N S`. Function symbols of `L` agree
with `N` on element tuples and take arbitrary junk values on mixed/set tuples; relations of `L`
hold only on element tuples; `elem`, `set`, and `mem` interpret the two sorts and membership. -/
noncomputable instance instStructure {L : Language.{u, v}} {N : Type w} [L.Structure N]
    (S : Set (Set N)) : L.withMonadicSets.Structure (MonadicSum N S) where
  funMap {n} f xs := match f with
    | .inl f =>
      haveI := Classical.propDecidable
      if h : ∃ ys : Fin n → N, xs = elem ∘ ys then
        .elem (Structure.funMap f h.choose)
      else
        match n, xs with
        | 0, _ => .elem (Structure.funMap f Fin.elim0)
        | _ + 1, xs => xs 0
    | .inr e => Empty.elim e
  RelMap {n} R xs := match R with
    | .inl R => ∃ ys : Fin n → N, xs = elem ∘ ys ∧ Structure.RelMap R ys
    | .inr R => match n, R, xs with
      | 1, .elem, xs => ∃ x : N, xs 0 = elem x
      | 1, .set, xs => ∃ X : S, xs 0 = set X
      | 2, .mem, xs => ∃ (x : N) (X : S), xs 0 = elem x ∧ xs 1 = set X ∧ x ∈ (X : Set N)

@[simp]
theorem isElem_elem {L : Language.{u, v}} {N : Type w} [L.Structure N] (S : Set (Set N)) (x : N) :
    L.IsElem (elem x : MonadicSum N S) :=
  ⟨x, rfl⟩

@[simp]
theorem not_isElem_set {L : Language.{u, v}} {N : Type w} [L.Structure N] (S : Set (Set N))
    (X : S) : ¬L.IsElem (set X : MonadicSum N S) := by
  rintro ⟨x, h⟩
  cases h

theorem isElem_iff {L : Language.{u, v}} {N : Type w} [L.Structure N] (S : Set (Set N))
    (a : MonadicSum N S) : L.IsElem a ↔ ∃ x : N, a = .elem x :=
  Iff.rfl

@[simp]
theorem isSet_set {L : Language.{u, v}} {N : Type w} [L.Structure N] (S : Set (Set N)) (X : S) :
    L.IsSet (set X : MonadicSum N S) :=
  ⟨X, rfl⟩

@[simp]
theorem not_isSet_elem {L : Language.{u, v}} {N : Type w} [L.Structure N] (S : Set (Set N))
    (x : N) : ¬L.IsSet (elem x : MonadicSum N S) := by
  rintro ⟨X, h⟩
  cases h

theorem isSet_iff {L : Language.{u, v}} {N : Type w} [L.Structure N] (S : Set (Set N))
    (a : MonadicSum N S) : L.IsSet a ↔ ∃ X : S, a = .set X :=
  Iff.rfl

@[simp]
theorem monadicMem_elem_set {L : Language.{u, v}} {N : Type w} [L.Structure N] (S : Set (Set N))
    (x : N) (X : S) : L.MonadicMem (elem x : MonadicSum N S) (set X) ↔ x ∈ (X : Set N) := by
  constructor
  · rintro ⟨x', X', hx, hX, hmem⟩
    cases hx; cases hX; exact hmem
  · intro hmem
    exact ⟨x, X, rfl, rfl, hmem⟩

@[simp]
theorem funMap_elem {L : Language.{u, v}} {N : Type w} [L.Structure N] {S : Set (Set N)}
    {n : ℕ} (f : L.Functions n) (ys : Fin n → N) :
    funMap (L := L.withMonadicSets) (Sum.inl f) (elem (S := S) ∘ ys) = .elem (funMap f ys) := by
  have h : ∃ zs : Fin n → N, (elem ∘ ys : Fin n → MonadicSum N S) = elem ∘ zs := ⟨ys, rfl⟩
  dsimp [funMap]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have hzs : h.choose = ys := funext fun i => elem_injective (congrFun h.choose_spec i).symm
  rw [hzs]

@[simp]
theorem relMap_elem {L : Language.{u, v}} {N : Type w} [L.Structure N] {S : Set (Set N)}
    {n : ℕ} (R : L.Relations n) (ys : Fin n → N) :
    RelMap (L := L.withMonadicSets) (Sum.inl R) (elem (S := S) ∘ ys) ↔ RelMap R ys := by
  constructor
  · rintro ⟨zs, hzs, hR⟩
    have : zs = ys := funext fun i => elem_injective (congrFun hzs i).symm
    rwa [← this]
  · intro hR
    exact ⟨ys, rfl, hR⟩

@[simp]
theorem realize_onTerm_elem {L : Language.{u, v}} {N : Type w} [L.Structure N] (S : Set (Set N))
    {α : Type u'} (t : L.Term α) (v : α → N) :
    (L.lhomWithMonadicSets.onTerm t).realize (elem (S := S) ∘ v) = .elem (t.realize v) := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    have hcomp : (fun i => (L.lhomWithMonadicSets.onTerm (ts i)).realize (elem (S := S) ∘ v)) =
        elem ∘ fun i => (ts i).realize v := funext ih
    rw [LHom.onTerm, Term.realize_func, hcomp]
    simp [lhomWithMonadicSets]

/-- `MonadicSum N S` models `L.monadicSortTheory` exactly when both `N` and `S` are nonempty. -/
theorem models_monadicSortTheory_iff {L : Language.{u, v}} {N : Type w} [L.Structure N]
    (S : Set (Set N)) : MonadicSum N S ⊨ L.monadicSortTheory ↔ Nonempty N ∧ S.Nonempty := by
  rw [L.monadicSortTheory_model_iff]
  refine ⟨fun ⟨_, ⟨x, hx⟩, ⟨X, hX⟩, _⟩ => ?_, fun ⟨⟨x⟩, ⟨X, hXS⟩⟩ => ?_⟩
  · rcases hx with ⟨x₀, rfl⟩
    rcases hX with ⟨X₀, rfl⟩
    exact ⟨⟨x₀⟩, X₀.val, X₀.property⟩
  · refine ⟨fun a => ?_, ⟨.elem x, isElem_elem S x⟩, ⟨.set ⟨X, hXS⟩, isSet_set S ⟨X, hXS⟩⟩,
      fun A B hA hB hmem => ?_, fun n f xs hxs => ?_⟩
    · cases a <;> simp
    · rcases hA with ⟨A₀, rfl⟩
      rcases hB with ⟨B₀, rfl⟩
      congr 1; apply Subtype.ext; ext z
      simpa using hmem (.elem z) (isElem_elem S z)
    · have hxs' : ∀ i, ∃ y : N, xs i = .elem y := hxs
      choose ys hys using hxs'
      have hxs'' : xs = elem ∘ ys := funext hys
      rw [hxs'', funMap_elem]
      exact isElem_elem S _

/-- Any nonempty `L`-structure `N` and nonempty family `S : Set (Set N)` yield a model of
`L.monadicSortTheory`. -/
theorem models_monadicSortTheory {L : Language.{u, v}} {N : Type w} [Nonempty N] [L.Structure N]
    (S : Set (Set N)) (hS : S.Nonempty) : MonadicSum N S ⊨ L.monadicSortTheory :=
  (models_monadicSortTheory_iff S).2 ⟨inferInstance, hS⟩

private theorem equivCongr_map_fun {L : Language.{u, v}} {N : Type w} {N' : Type w'}
    [L.Structure N] [L.Structure N'] {S : Set (Set N)} {S' : Set (Set N')} (f : N' ≃[L] N)
    (g : S' ≃ S) {n : ℕ} (fn : L.withMonadicSets.Functions n) (xs : Fin n → MonadicSum N' S') :
    map f g (funMap (L := L.withMonadicSets) fn xs) =
      funMap (L := L.withMonadicSets) fn (map f g ∘ xs) := by
  rcases fn with fn | fn
  · by_cases h : ∃ ys : Fin n → N', xs = elem ∘ ys
    · rcases h with ⟨ys, rfl⟩
      have hcomp : map (⇑f) (⇑g) ∘ (elem ∘ ys) = elem ∘ (f ∘ ys) := rfl
      rw [funMap_elem, map_elem, hcomp, funMap_elem, f.map_fun]
    · cases n with
      | zero => exact (h ⟨Fin.elim0, funext (Fin.elim0 ·)⟩).elim
      | succ n =>
        have h' : ¬∃ ys : Fin (n + 1) → N, map (⇑f) (⇑g) ∘ xs = elem ∘ ys := by
          rintro ⟨ys, hys⟩
          refine h ⟨f.symm ∘ ys, funext fun i => ?_⟩
          have hi := congrFun hys i
          cases hxi : xs i <;> simp only [Function.comp_apply, hxi, map_elem, map_set] at hi
          · simp [← elem_injective hi]
          · cases hi
        dsimp [funMap]
        rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
  · exact Empty.elim fn

private theorem equivCongr_map_rel {L : Language.{u, v}} {N : Type w} {N' : Type w'}
    [L.Structure N] [L.Structure N'] {S : Set (Set N)} {S' : Set (Set N')} (f : N' ≃[L] N)
    (g : S' ≃ S) (hg : ∀ (x : N') (X : S'), x ∈ (X : Set N') ↔ f x ∈ (g X : Set N))
    {n : ℕ} (R : L.withMonadicSets.Relations n) (xs : Fin n → MonadicSum N' S') :
    RelMap (L := L.withMonadicSets) R (map f g ∘ xs) ↔
      RelMap (L := L.withMonadicSets) R xs := by
  rcases R with R | R
  · refine ⟨fun ⟨ys, hys, hR⟩ => ⟨f.symm ∘ ys, funext fun i => ?_, ?_⟩,
      fun ⟨ys, hys, hR⟩ => ⟨f ∘ ys, funext fun i => congrArg (map f g) (congrFun hys i),
        (f.map_rel R ys).2 hR⟩⟩
    · have hi := congrFun hys i
      cases hxi : xs i <;> simp only [Function.comp_apply, hxi, map_elem, map_set] at hi
      · simp [← elem_injective hi]
      · cases hi
    · have hcomp : (f ∘ (f.symm ∘ ys)) = ys := funext fun i => f.apply_symm_apply _
      exact (f.map_rel R _).1 (by simpa [hcomp] using hR)
  · cases R with
    | elem =>
      refine ⟨fun ⟨x, hx⟩ => ⟨f.symm x, ?_⟩, fun ⟨x, hx⟩ => ⟨f x, by simp [hx]⟩⟩
      cases hx0 : xs 0 <;> simp only [Function.comp_apply, hx0, map_elem, map_set] at hx
      · simp [← elem_injective hx]
      · cases hx
    | set =>
      refine ⟨fun ⟨X, hX⟩ => ⟨g.symm X, ?_⟩, fun ⟨X, hX⟩ => ⟨g X, by simp [hX]⟩⟩
      cases hx0 : xs 0 <;> simp only [Function.comp_apply, hx0, map_elem, map_set] at hX
      · cases hX
      · simp [← set_injective hX]
    | mem =>
      refine ⟨fun ⟨x, X, hx, hX, hmem⟩ => ⟨f.symm x, g.symm X, ?_, ?_, ?_⟩,
        fun ⟨x, X, hx, hX, hmem⟩ => ⟨f x, g X, by simp [hx], by simp [hX], (hg x X).1 hmem⟩⟩
      · cases hx0 : xs 0 <;> simp only [Function.comp_apply, hx0, map_elem, map_set] at hx
        · simp [← elem_injective hx]
        · cases hx
      · cases hx1 : xs 1 <;> simp only [Function.comp_apply, hx1, map_elem, map_set] at hX
        · cases hX
        · simp [← set_injective hX]
      · exact (hg _ _).2 (by simpa using hmem)

/-- An `L`-isomorphism `f : N' ≃[L] N` and a membership-preserving bijection `g : S' ≃ S` assemble
into an `L.withMonadicSets`-isomorphism `MonadicSum N' S' ≃[L.withMonadicSets] MonadicSum N S`. -/
def equivCongr {L : Language.{u, v}} {N : Type w} {N' : Type w'}
    [L.Structure N] [L.Structure N'] {S : Set (Set N)} {S' : Set (Set N')}
    (f : N' ≃[L] N) (g : S' ≃ S)
    (hg : ∀ (x : N') (X : S'), x ∈ (X : Set N') ↔ f x ∈ (g X : Set N)) :
    MonadicSum N' S' ≃[L.withMonadicSets] MonadicSum N S where
  toFun := map f g
  invFun := map f.symm g.symm
  left_inv
    | .elem _ | .set _ => by simp
  right_inv
    | .elem _ | .set _ => by simp
  map_fun' fn xs := equivCongr_map_fun f g fn xs
  map_rel' R xs := equivCongr_map_rel f g hg R xs

@[simp]
theorem coe_equivCongr {L : Language.{u, v}} {N : Type w} {N' : Type w'}
    [L.Structure N] [L.Structure N'] {S : Set (Set N)} {S' : Set (Set N')}
    (f : N' ≃[L] N) (g : S' ≃ S)
    (hg : ∀ (x : N') (X : S'), x ∈ (X : Set N') ↔ f x ∈ (g X : Set N)) :
    (equivCongr f g hg : MonadicSum N' S' → MonadicSum N S) = map f g := by
  rw [equivCongr]
  rfl

end MonadicSum

end MonadicSum

section Extraction

variable (L : Language.{u, v})

/-- The element sort `{ x : A // L.IsElem x }` extracted from an `L.withMonadicSets`-structure. -/
abbrev ElemSort (A : Type w) [L.withMonadicSets.Structure A] : Type w :=
  { x : A // L.IsElem x }

/-- The set sort `{ X : A // L.IsSet X }` extracted from an `L.withMonadicSets`-structure. -/
abbrev SetSort (A : Type w) [L.withMonadicSets.Structure A] : Type w :=
  { X : A // L.IsSet X }

section

variable {A : Type w} [L.withMonadicSets.Structure A] [A ⊨ L.monadicSortTheory]

instance instNonemptyElemSort : Nonempty (ElemSort L A) :=
  let ⟨x, hx⟩ := L.exists_isElem (A := A)
  ⟨⟨x, hx⟩⟩

instance instNonemptySetSort : Nonempty (SetSort L A) :=
  let ⟨X, hX⟩ := L.exists_isSet (A := A)
  ⟨⟨X, hX⟩⟩

/-- Canonical `L`-structure on `ElemSort L A` inherited from `A ⊨ L.monadicSortTheory`. -/
@[expose, instance_reducible]
def elemSortStructure : L.Structure (ElemSort L A) where
  funMap f xs := ⟨funMap (L := L.withMonadicSets) (Sum.inl f) (Subtype.val ∘ xs),
    L.isElem_funMap f fun i => (xs i).property⟩
  RelMap R xs := RelMap (L := L.withMonadicSets) (Sum.inl R) (Subtype.val ∘ xs)

attribute [local instance] elemSortStructure

@[simp]
theorem funMap_elemSort {n : ℕ} (f : L.Functions n) (xs : Fin n → ElemSort L A) :
    (funMap f xs).val = funMap (L := L.withMonadicSets) (Sum.inl f) (Subtype.val ∘ xs) :=
  rfl

@[simp]
theorem relMap_elemSort {n : ℕ} (R : L.Relations n) (xs : Fin n → ElemSort L A) :
    RelMap R xs ↔ RelMap (L := L.withMonadicSets) (Sum.inl R) (Subtype.val ∘ xs) :=
  Iff.rfl

@[simp]
theorem realize_onTerm_elemSort {α : Type u'} (t : L.Term α) (v : α → ElemSort L A) :
    (L.lhomWithMonadicSets.onTerm t).realize (Subtype.val ∘ v) = (t.realize v).val := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    have hcomp : (fun i => (L.lhomWithMonadicSets.onTerm (ts i)).realize (Subtype.val ∘ v)) =
        Subtype.val ∘ fun i => (ts i).realize v := funext ih
    rw [LHom.onTerm, Term.realize_func, hcomp]
    simp [lhomWithMonadicSets]

end

/-- The subset of `ElemSort L A` denoted by a set-sort element `X : SetSort L A`. -/
def extSet {A : Type w} [L.withMonadicSets.Structure A] (X : SetSort L A) : Set (ElemSort L A) :=
  { x | L.MonadicMem x.val X.val }

@[simp]
theorem mem_extSet_iff {A : Type w} [L.withMonadicSets.Structure A]
    (x : ElemSort L A) (X : SetSort L A) :
    x ∈ L.extSet X ↔ L.MonadicMem x.val X.val :=
  Iff.rfl

theorem extSet_injective {A : Type w} [L.withMonadicSets.Structure A]
    [A ⊨ L.monadicSortTheory] : Function.Injective (L.extSet (A := A)) := by
  intro X Y hXY
  apply Subtype.ext
  refine L.ext_of_isSet X.property Y.property fun x hx => ?_
  exact Set.ext_iff.1 hXY ⟨x, hx⟩

/-- The family of subsets of `ElemSort L A` extracted from `A`. -/
def extractedSets (A : Type w) [L.withMonadicSets.Structure A] : Set (Set (ElemSort L A)) :=
  Set.range (L.extSet (A := A))

theorem extractedSets_nonempty {A : Type w} [L.withMonadicSets.Structure A]
    [A ⊨ L.monadicSortTheory] : (L.extractedSets A).Nonempty :=
  let ⟨X⟩ := L.instNonemptySetSort (A := A)
  ⟨L.extSet X, X, rfl⟩

/-- Canonical equivalence between `SetSort L A` and `L.extractedSets A` given by extensionality. -/
noncomputable def setSortEquivExtractedSets {A : Type w} [L.withMonadicSets.Structure A]
    [A ⊨ L.monadicSortTheory] : SetSort L A ≃ L.extractedSets A :=
  Equiv.ofInjective (L.extSet (A := A)) L.extSet_injective

@[simp]
theorem coe_setSortEquivExtractedSets {A : Type w} [L.withMonadicSets.Structure A]
    [A ⊨ L.monadicSortTheory] (X : SetSort L A) :
    (L.setSortEquivExtractedSets X : Set (ElemSort L A)) = L.extSet X := by
  rw [setSortEquivExtractedSets]
  rfl

/-- Canonical bijection between any `A ⊨ L.monadicSortTheory` and
`MonadicSum (ElemSort L A) (L.extractedSets A)`. -/
noncomputable def monadicEquivSum {A : Type w} [L.withMonadicSets.Structure A]
    [A ⊨ L.monadicSortTheory] : A ≃ MonadicSum (ElemSort L A) (L.extractedSets A) where
  toFun a :=
    haveI := Classical.propDecidable
    if h : L.IsElem a then .elem ⟨a, h⟩
    else .set (L.setSortEquivExtractedSets ⟨a, (L.isSet_iff_not_isElem a).2 h⟩)
  invFun
    | .elem x => x.val
    | .set X => (L.setSortEquivExtractedSets.symm X).val
  left_inv a := by
    by_cases h : L.IsElem a
    · simp [h]
    · simp [h]
  right_inv
    | .elem x => by simp [x.property]
    | .set X => by
      have hnot : ¬L.IsElem (L.setSortEquivExtractedSets.symm X).val :=
        fun h => (L.isElem_iff_not_isSet _).1 h (L.setSortEquivExtractedSets.symm X).property
      simp [hnot]

section EquivSumLemmas

variable {A : Type w} [L.withMonadicSets.Structure A] [A ⊨ L.monadicSortTheory]

attribute [local instance] elemSortStructure

theorem monadicEquivSum_of_isElem {a : A} (h : L.IsElem a) :
    L.monadicEquivSum a = .elem ⟨a, h⟩ := by
  dsimp [monadicEquivSum]
  rw [dite_eq_left_of_eq_true (eq_true h)]

theorem monadicEquivSum_of_isSet {a : A} (h : L.IsSet a) :
    L.monadicEquivSum a = .set (L.setSortEquivExtractedSets ⟨a, h⟩) := by
  have hnot : ¬L.IsElem a := fun he => (L.isElem_iff_not_isSet a).1 he h
  dsimp [monadicEquivSum]
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

@[simp]
theorem monadicEquivSum_symm_elem (x : ElemSort L A) :
    L.monadicEquivSum.symm (.elem x) = x.val := by
  simp [monadicEquivSum]

@[simp]
theorem monadicEquivSum_symm_set (X : L.extractedSets A) :
    L.monadicEquivSum.symm (.set X) = (L.setSortEquivExtractedSets.symm X).val := by
  simp [monadicEquivSum]

@[simp]
theorem monadicEquivSum_isElem_iff (a : A) :
    L.IsElem (L.monadicEquivSum a) ↔ L.IsElem a := by
  by_cases h : L.IsElem a
  · simp [L.monadicEquivSum_of_isElem h, h]
  · simp [L.monadicEquivSum_of_isSet ((L.isSet_iff_not_isElem a).2 h), h]

@[simp]
theorem monadicEquivSum_isSet_iff (a : A) :
    L.IsSet (L.monadicEquivSum a) ↔ L.IsSet a := by
  by_cases h : L.IsElem a
  · have hns : ¬L.IsSet a := fun hs => (L.isElem_iff_not_isSet a).1 h hs
    simp [L.monadicEquivSum_of_isElem h, hns]
  · have hs : L.IsSet a := (L.isSet_iff_not_isElem a).2 h
    simp [L.monadicEquivSum_of_isSet hs, hs]

theorem monadicEquivSum_monadicMem_iff {x X : A} (hx : L.IsElem x) (hX : L.IsSet X) :
    L.MonadicMem (L.monadicEquivSum x) (L.monadicEquivSum X) ↔ L.MonadicMem x X := by
  rw [L.monadicEquivSum_of_isElem hx, L.monadicEquivSum_of_isSet hX,
    MonadicSum.monadicMem_elem_set, coe_setSortEquivExtractedSets, mem_extSet_iff]

theorem monadicEquivSum_funMap {n : ℕ} (f : L.Functions n) {xs : Fin n → A}
    (hxs : ∀ i, L.IsElem (xs i)) :
    L.monadicEquivSum (funMap (L := L.withMonadicSets) (Sum.inl f) xs) =
      funMap (L := L.withMonadicSets) (Sum.inl f) (L.monadicEquivSum ∘ xs) := by
  let ys : Fin n → ElemSort L A := fun i => ⟨xs i, hxs i⟩
  have hcomp : L.monadicEquivSum ∘ xs = MonadicSum.elem ∘ ys :=
    funext fun i => L.monadicEquivSum_of_isElem (hxs i)
  rw [hcomp, MonadicSum.funMap_elem, L.monadicEquivSum_of_isElem (L.isElem_funMap f hxs)]
  rfl

theorem monadicEquivSum_relMap_iff {n : ℕ} (R : L.Relations n) {xs : Fin n → A}
    (hxs : ∀ i, L.IsElem (xs i)) :
    RelMap (L := L.withMonadicSets) (Sum.inl R) (L.monadicEquivSum ∘ xs) ↔
      RelMap (L := L.withMonadicSets) (Sum.inl R) xs := by
  let ys : Fin n → ElemSort L A := fun i => ⟨xs i, hxs i⟩
  have hcomp : L.monadicEquivSum ∘ xs = MonadicSum.elem ∘ ys :=
    funext fun i => L.monadicEquivSum_of_isElem (hxs i)
  rw [hcomp, MonadicSum.relMap_elem]
  rfl

end EquivSumLemmas

end Extraction

end Language

end FirstOrder
