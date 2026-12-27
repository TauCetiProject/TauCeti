/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Reflection
public import TauCeti.ModelTheory.Semantics
public import TauCeti.ModelTheory.SetTheory
import Mathlib.Basic.Finite.Sum

/-!
# The axioms of ZFC as first-order sentences

This file states the axioms of Zermelo–Fraenkel set theory as sentences, and schemas of sentences,
of the first-order language of set theory `FirstOrder.Language.set`, using Mathlib's syntax of
bounded formulas, and collects them into the theories ZF and ZFC. Each axiom comes with a
realization lemma characterizing its satisfaction in an arbitrary structure for the language, in
terms of the interpretation `RelMap mem ![x, y]` of membership, in the way Mathlib's
`Theory.simpleGraph_model_iff` characterizes models of the theory of simple graphs through
`RelMap adj ![x, y]`. These lemmas are the interface for verifying the axioms in a concrete
structure: Mathlib's universe of sets `ZFSet`, a transitive set with its inherited membership, a
generic extension, or a quotient of a Boolean-valued model.

The axioms follow Kunen's formulation. Pairing, Union and Power Set assert the existence of a set
containing the required elements, rather than consisting exactly of them; Infinity asserts a set
containing an empty set and closed under the successor operation `y ↦ y ∪ {y}`; Replacement asserts
that the image of a set under a definable function on it is contained in a set. Choice is stated in
Zermelo's form, which needs no ordered pairs: every set of nonempty pairwise disjoint sets has a
set meeting each of them in exactly one element. Over the remaining axioms, which include
Separation, these formulations are equivalent to the stronger ones.

In the schemas, a formula has its parameters as free variables of a finite type `α`, besides its
distinguished free variables indexed by `Fin 1` or `Fin 2`. The schema instance first places the
formula under the quantifiers of the axiom, sending its distinguished variables to the bound
variables they stand for there and keeping its parameters free; it then closes the resulting
formula, whose only free variables are the parameters, universally over them
(`FirstOrder.Language.Formula.iAlls`). A schema instance in which the formula should also mention
the set being separated, or the domain of the function, is obtained by specializing a parameter to
that set. The theories `FirstOrder.Language.Theory.zf` and `FirstOrder.Language.Theory.zfc` take
the instances with parameters indexed by `Fin n` for every `n`; a model of ZF satisfies the
instances with parameters indexed by any finite type
(`FirstOrder.Language.set.realize_separation_of_model_zf`,
`FirstOrder.Language.set.realize_replacement_of_model_zf`). For Separation alone, any structure
satisfying the instances of the Separation schema with parameters indexed by every `Fin n` also
satisfies the instances of the Separation schema with parameters indexed by any finite type
(`FirstOrder.Language.set.realize_separation_of_forall_fin`). In a model of ZF, Replacement and
Separation give the image of an element under a function defined by a formula, with parameters
indexed by any type
(`FirstOrder.Language.set.exists_forall_mem_iff_exists_mem_realize_of_model_zf`).

## Main declarations

* `FirstOrder.Language.set.extensionality`, `FirstOrder.Language.set.emptySet`,
  `FirstOrder.Language.set.pairing`, `FirstOrder.Language.set.union`,
  `FirstOrder.Language.set.powerSet`, `FirstOrder.Language.set.infinity`,
  `FirstOrder.Language.set.foundation`, `FirstOrder.Language.set.choice`: the single axioms.
* `FirstOrder.Language.set.separation`, `FirstOrder.Language.set.replacement`: the instances of
  the Separation and Replacement schemas for a formula.
* `FirstOrder.Language.set.imageFormula`, `FirstOrder.Language.set.realize_imageFormula`: the
  formula `∃ x, x ∈ A ∧ φ(x, y)` defining the image of a set under a relation, and its
  satisfaction.
* `FirstOrder.Language.Theory.zf`, `FirstOrder.Language.Theory.zfc`: the theories ZF and ZFC.
* `FirstOrder.Language.Theory.mem_zf_iff`, `FirstOrder.Language.Theory.mem_zfc_iff`: the sentences
  of ZF and ZFC.
* `FirstOrder.Language.set.realize_extensionality` and its siblings: satisfaction of each axiom in
  a structure for the language of set theory.
* `FirstOrder.Language.Theory.zf_model_iff`, `FirstOrder.Language.Theory.zfc_model_iff`: a
  structure models ZF, or ZFC, exactly when it satisfies each axiom and each schema instance.
* `FirstOrder.Language.set.realize_separation_of_model_zf`,
  `FirstOrder.Language.set.realize_replacement_of_model_zf`: a model of ZF satisfies the schema
  instances for formulas with parameters indexed by any finite type.
* `FirstOrder.Language.set.realize_separation_of_forall_fin`: the same for Separation, from the
  instances with parameters indexed by `Fin n` alone.
* `FirstOrder.Language.set.realize_powerSet_of_model_zf`: a model of ZF satisfies Power Set.
* `FirstOrder.Language.set.exists_forall_mem_iff_exists_mem_realize_of_model_zf`: in a model of
  ZF, the image of an element under a function defined by a formula is an element.
* `FirstOrder.Language.set.realize_foundation_of_wellFounded`: a structure whose membership is
  well-founded satisfies Foundation.

## References

* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter I.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapters 1 and 5.
* Ernst Zermelo, *Untersuchungen über die Grundlagen der Mengenlehre I*, Mathematische Annalen 65
  (1908), the Axiom of Choice in the form used here.
-/

public section

noncomputable section

namespace FirstOrder

namespace Language

open Structure BoundedFormula

namespace set

variable {α : Type*}

/-- The Axiom of Extensionality: two sets with the same elements are equal,
`∀ x y, (∀ z, z ∈ x ↔ z ∈ y) → x = y`. -/
def extensionality : Language.set.Sentence :=
  ∀' ∀' ((∀' (mem.boundedFormula₂ &2 &0 ⇔ mem.boundedFormula₂ &2 &1)) ⟹ (&0 =' &1))

/-- The Empty Set Axiom: some set has no elements, `∃ x, ∀ y, y ∉ x`. -/
def emptySet : Language.set.Sentence :=
  ∃' ∀' ∼(mem.boundedFormula₂ &1 &0)

/-- The Axiom of Pairing: any two sets belong to a common set, `∀ x y, ∃ z, x ∈ z ∧ y ∈ z`. -/
def pairing : Language.set.Sentence :=
  ∀' ∀' ∃' (mem.boundedFormula₂ &0 &2 ⊓ mem.boundedFormula₂ &1 &2)

/-- The Axiom of Union: the elements of the elements of a set `F` belong to a common set,
`∀ F, ∃ A, ∀ Y x, x ∈ Y → Y ∈ F → x ∈ A`. -/
def union : Language.set.Sentence :=
  ∀' ∃' ∀' ∀' ((mem.boundedFormula₂ &3 &2 ⊓ mem.boundedFormula₂ &2 &0) ⟹
    mem.boundedFormula₂ &3 &1)

/-- The Power Set Axiom: the subsets of a set `x` belong to a common set,
`∀ x, ∃ y, ∀ z, z ⊆ x → z ∈ y`, where `z ⊆ x` abbreviates `∀ u, u ∈ z → u ∈ x`. -/
def powerSet : Language.set.Sentence :=
  ∀' ∃' ∀' ((∀' (mem.boundedFormula₂ &3 &2 ⟹ mem.boundedFormula₂ &3 &0)) ⟹
    mem.boundedFormula₂ &2 &1)

/-- The Axiom of Infinity: some set contains an empty set and, with each of its elements `y`, a
successor of `y`, that is, a set whose elements are those of `y` and `y` itself. -/
def infinity : Language.set.Sentence :=
  ∃' ((∃' (mem.boundedFormula₂ &1 &0 ⊓ ∀' ∼(mem.boundedFormula₂ &2 &1))) ⊓
    ∀' (mem.boundedFormula₂ &1 &0 ⟹ ∃' (mem.boundedFormula₂ &2 &0 ⊓
      ∀' (mem.boundedFormula₂ &3 &2 ⇔ (mem.boundedFormula₂ &3 &1 ⊔ &3 =' &1)))))

/-- The Axiom of Foundation: every nonempty set `x` has an element `y` disjoint from `x`,
`∀ x, (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x`. -/
def foundation : Language.set.Sentence :=
  ∀' ((∃' mem.boundedFormula₂ &1 &0) ⟹
    ∃' (mem.boundedFormula₂ &1 &0 ⊓ ∀' (mem.boundedFormula₂ &2 &1 ⟹ ∼(mem.boundedFormula₂ &2 &0))))

/-- The Axiom of Choice in Zermelo's form: for every set `F` of nonempty pairwise disjoint sets,
some set `S` meets each member of `F` in exactly one element. -/
def choice : Language.set.Sentence :=
  ∀' ((∀' (mem.boundedFormula₂ &1 &0 ⟹ ∃' mem.boundedFormula₂ &2 &1)) ⟹
    (∀' ∀' ((mem.boundedFormula₂ &1 &0 ⊓ mem.boundedFormula₂ &2 &0 ⊓
      ∃' (mem.boundedFormula₂ &3 &1 ⊓ mem.boundedFormula₂ &3 &2)) ⟹ &1 =' &2)) ⟹
    ∃' ∀' (mem.boundedFormula₂ &2 &0 ⟹ ∃' (mem.boundedFormula₂ &3 &1 ⊓ mem.boundedFormula₂ &3 &2 ⊓
      ∀' ((mem.boundedFormula₂ &4 &1 ⊓ mem.boundedFormula₂ &4 &2) ⟹ &4 =' &3))))

/-- The instance of the Separation schema for a formula `φ` with parameters `α` and one
distinguished variable `x`: for all values of the parameters and every set `z`, some set `y`
consists of the elements `x` of `z` satisfying `φ`,
`∀ z, ∃ y, ∀ x, x ∈ y ↔ x ∈ z ∧ φ(x)`. -/
def separation [Finite α] (φ : Language.set.Formula (α ⊕ Fin 1)) : Language.set.Sentence :=
  Formula.iAlls α <| Formula.relabel Sum.inr <|
    ∀' ∃' ∀' (mem.boundedFormula₂ &2 &1 ⇔
      (mem.boundedFormula₂ &2 &0 ⊓ BoundedFormula.relabel (k := 0) (Sum.map id ![2]) φ))

/-- The instance of the Replacement schema for a formula `φ` with parameters `α` and two
distinguished variables `x` and `y`: for all values of the parameters and every set `A`, if `φ`
defines a function on `A`, so that each `x ∈ A` has exactly one `y` with `φ(x, y)`, then its values
belong to a common set `B`,
`∀ A, (∀ x, x ∈ A → ∃! y, φ(x, y)) → ∃ B, ∀ x, x ∈ A → ∃ y, y ∈ B ∧ φ(x, y)`. -/
def replacement [Finite α] (φ : Language.set.Formula (α ⊕ Fin 2)) : Language.set.Sentence :=
  Formula.iAlls α <| Formula.relabel Sum.inr <|
    ∀' ((∀' (mem.boundedFormula₂ &1 &0 ⟹
        ∃' (BoundedFormula.relabel (k := 0) (Sum.map id ![1, 2]) φ ⊓
          ∀' (BoundedFormula.relabel (k := 0) (Sum.map id ![1, 3]) φ ⟹ &3 =' &2)))) ⟹
      ∃' ∀' (mem.boundedFormula₂ &2 &0 ⟹
        ∃' (mem.boundedFormula₂ &3 &1 ⊓ BoundedFormula.relabel (k := 0) (Sum.map id ![2, 3]) φ)))

/-- The formula `∃ x, x ∈ A ∧ φ(x, y)` in the distinguished variable `y`, for a formula `φ` with
parameters `α` and two distinguished variables `x` and `y`. Its parameters are those of `φ` and a
further parameter `A`: it defines the image of `A` under the relation defined by `φ`, and
separating a set containing that image by it gives the image itself. -/
def imageFormula (φ : Language.set.Formula (α ⊕ Fin 2)) :
    Language.set.Formula ((α ⊕ Fin 1) ⊕ Fin 1) :=
  ∃' (mem.boundedFormula₂ &0 (Term.var (Sum.inl (Sum.inl (Sum.inr 0)))) ⊓
    BoundedFormula.relabel (k := 0)
      (Sum.elim (fun a ↦ Sum.inl (Sum.inl (Sum.inl a))) ![Sum.inr 0, Sum.inl (Sum.inr 0)]) φ)

variable {M : Type*} [Language.set.Structure M]

/-! ### Satisfaction of the axioms -/

/-- A structure satisfies Extensionality when two of its elements with the same elements are
equal. -/
@[simp]
theorem realize_extensionality : M ⊨ extensionality ↔
    ∀ x y : M, (∀ z, RelMap mem ![z, x] ↔ RelMap mem ![z, y]) → x = y := by
  simp [extensionality, Sentence.Realize, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]

/-- A structure satisfies the Empty Set Axiom when one of its elements has no elements. -/
@[simp]
theorem realize_emptySet : M ⊨ emptySet ↔ ∃ x : M, ∀ y, ¬RelMap mem ![y, x] := by
  simp [emptySet, Sentence.Realize, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]

/-- A structure satisfies Pairing when any two of its elements belong to a common element. -/
@[simp]
theorem realize_pairing : M ⊨ pairing ↔
    ∀ x y : M, ∃ z, RelMap mem ![x, z] ∧ RelMap mem ![y, z] := by
  simp [pairing, Sentence.Realize, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]

/-- A structure satisfies Union when, for each of its elements `F`, the elements of the elements
of `F` belong to a common element. -/
@[simp]
theorem realize_union : M ⊨ union ↔
    ∀ F : M, ∃ A, ∀ Y x, RelMap mem ![x, Y] → RelMap mem ![Y, F] → RelMap mem ![x, A] := by
  simp [union, Sentence.Realize, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]

/-- A structure satisfies Power Set when, for each of its elements `x`, the elements whose
elements all belong to `x` belong to a common element. -/
@[simp]
theorem realize_powerSet : M ⊨ powerSet ↔
    ∀ x : M, ∃ y, ∀ z, (∀ u, RelMap mem ![u, z] → RelMap mem ![u, x]) → RelMap mem ![z, y] := by
  simp [powerSet, Sentence.Realize, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]

/-- A structure satisfies Infinity when one of its elements contains an element with no elements
and, with each of its elements `y`, an element whose elements are those of `y` and `y` itself. -/
@[simp]
theorem realize_infinity : M ⊨ infinity ↔
    ∃ x : M, (∃ e, RelMap mem ![e, x] ∧ ∀ z, ¬RelMap mem ![z, e]) ∧
      ∀ y, RelMap mem ![y, x] → ∃ s, RelMap mem ![s, x] ∧
        ∀ z, RelMap mem ![z, s] ↔ RelMap mem ![z, y] ∨ z = y := by
  simp [infinity, Sentence.Realize, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]

/-- A structure satisfies Foundation when each of its elements `x` with an element has an element
with no element in common with `x`. -/
@[simp]
theorem realize_foundation : M ⊨ foundation ↔
    ∀ x : M, (∃ y, RelMap mem ![y, x]) →
      ∃ y, RelMap mem ![y, x] ∧ ∀ z, RelMap mem ![z, y] → ¬RelMap mem ![z, x] := by
  simp [foundation, Sentence.Realize, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]

/-- A structure satisfies Choice in Zermelo's form when, for each of its elements `F` whose
members have elements and are pairwise disjoint, some element meets each member of `F` in exactly
one element. -/
@[simp]
theorem realize_choice : M ⊨ choice ↔
    ∀ F : M, (∀ x, RelMap mem ![x, F] → ∃ y, RelMap mem ![y, x]) →
      (∀ x x', RelMap mem ![x, F] → RelMap mem ![x', F] →
        (∃ z, RelMap mem ![z, x] ∧ RelMap mem ![z, x']) → x = x') →
      ∃ S, ∀ x, RelMap mem ![x, F] → ∃! z, RelMap mem ![z, S] ∧ RelMap mem ![z, x] := by
  simp [choice, Sentence.Realize, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M),
    ExistsUnique]

/-- A structure satisfies the Separation instance for `φ` when, for all values `v` of the
parameters and each element `z`, the elements of `z` satisfying `φ` are the elements of some
element. -/
@[simp]
theorem realize_separation [Finite α] (φ : Language.set.Formula (α ⊕ Fin 1)) :
    M ⊨ separation φ ↔ ∀ (v : α → M) (z : M), ∃ y : M, ∀ x : M,
      RelMap mem ![x, y] ↔ RelMap mem ![x, z] ∧ φ.Realize (Sum.elim v ![x]) := by
  simp only [separation, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel]
  simp [Formula.Realize, Matrix.empty_eq (default : Fin 0 → M), Sum.elim_comp_map, ← FinVec.map_eq,
    FinVec.map, FinVec.seq]

/-- A structure satisfies the Replacement instance for `φ` when, for all values `v` of the
parameters and each element `A` on which `φ` defines a function, the values of that function are
elements of a common element. -/
@[simp]
theorem realize_replacement [Finite α] (φ : Language.set.Formula (α ⊕ Fin 2)) :
    M ⊨ replacement φ ↔ ∀ (v : α → M) (A : M),
      (∀ x, RelMap mem ![x, A] → ∃! y, φ.Realize (Sum.elim v ![x, y])) →
      ∃ B : M, ∀ x, RelMap mem ![x, A] → ∃ y, RelMap mem ![y, B] ∧
        φ.Realize (Sum.elim v ![x, y]) := by
  simp only [replacement, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel]
  simp [Formula.Realize, Matrix.empty_eq (default : Fin 0 → M), Sum.elim_comp_map, ← FinVec.map_eq,
    FinVec.map, FinVec.seq, Matrix.vecTail, ExistsUnique]

/-- The formula `∃ x, x ∈ A ∧ φ(x, y)` holds at `y` exactly when some element `x` of `A` satisfies
`φ(x, y)`. -/
@[simp]
theorem realize_imageFormula (φ : Language.set.Formula (α ⊕ Fin 2)) (v : α ⊕ Fin 1 → M) (y : M) :
    (imageFormula φ).Realize (Sum.elim v ![y]) ↔
      ∃ x : M, RelMap mem ![x, v (Sum.inr 0)] ∧ φ.Realize (Sum.elim (v ∘ Sum.inl) ![x, y]) := by
  simp only [imageFormula, Formula.Realize, realize_ex, realize_inf,
    Formula.boundedFormula_realize_relabel]
  refine exists_congr fun x ↦ and_congr (by simp [Fin.snoc])
    (iff_of_eq (congrArg (fun w ↦ BoundedFormula.Realize φ w default) ?_))
  funext i
  match i with
  | .inl _ => rfl
  | .inr 0 => simp [Fin.snoc]
  | .inr 1 => simp

/-- A structure whose membership relation is well-founded satisfies Foundation. -/
theorem realize_foundation_of_wellFounded
    (h : WellFounded fun x y : M ↦ RelMap mem ![x, y]) : M ⊨ foundation := by
  rw [realize_foundation]
  rintro x ⟨y, hy⟩
  obtain ⟨z, hz, hmin⟩ := h.has_min {y | RelMap mem ![y, x]} ⟨y, hy⟩
  exact ⟨z, hz, fun w hwz hwx ↦ hmin w hwx hwz⟩

end set

/-! ### The theories ZF and ZFC -/

/-- The theory ZF: Extensionality, Empty Set, Pairing, Union, Power Set, Infinity and Foundation,
with the instances of the Separation and Replacement schemas whose parameters are indexed by
`Fin n` for some `n`. -/
def Theory.zf : Language.set.Theory :=
  {set.extensionality, set.emptySet, set.pairing, set.union, set.powerSet, set.infinity,
      set.foundation} ∪
    (⋃ n, Set.range (set.separation (α := Fin n))) ∪ ⋃ n, Set.range (set.replacement (α := Fin n))

/-- The theory ZFC: the theory ZF together with the Axiom of Choice. -/
def Theory.zfc : Language.set.Theory :=
  insert set.choice Theory.zf

/-- The sentences of ZF are its seven single axioms and the instances of the Separation and
Replacement schemas whose parameters are indexed by `Fin n` for some `n`. -/
@[simp]
theorem Theory.mem_zf_iff {φ : Language.set.Sentence} : φ ∈ Theory.zf ↔
    φ = set.extensionality ∨ φ = set.emptySet ∨ φ = set.pairing ∨ φ = set.union ∨
      φ = set.powerSet ∨ φ = set.infinity ∨ φ = set.foundation ∨
      (∃ n, ∃ ψ : Language.set.Formula (Fin n ⊕ Fin 1), set.separation ψ = φ) ∨
      ∃ n, ∃ ψ : Language.set.Formula (Fin n ⊕ Fin 2), set.replacement ψ = φ := by
  simp [Theory.zf, or_assoc]

/-- The sentences of ZFC are the Axiom of Choice and the sentences of ZF. -/
@[simp]
theorem Theory.mem_zfc_iff {φ : Language.set.Sentence} :
    φ ∈ Theory.zfc ↔ φ = set.choice ∨ φ ∈ Theory.zf :=
  Set.mem_insert_iff

/-- Each instance of the Separation schema with parameters indexed by `Fin n` is an axiom of ZF. -/
@[simp high]
theorem set.separation_mem_zf {n : ℕ} (φ : Language.set.Formula (Fin n ⊕ Fin 1)) :
    set.separation φ ∈ Theory.zf :=
  Theory.mem_zf_iff.2 <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨n, φ, rfl⟩

/-- Each instance of the Replacement schema with parameters indexed by `Fin n` is an axiom of
ZF. -/
@[simp high]
theorem set.replacement_mem_zf {n : ℕ} (φ : Language.set.Formula (Fin n ⊕ Fin 2)) :
    set.replacement φ ∈ Theory.zf :=
  Theory.mem_zf_iff.2 <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr ⟨n, φ, rfl⟩

variable {M : Type*} [Language.set.Structure M]

/-- A structure models ZF exactly when it satisfies each axiom of ZF and each instance of the
Separation and Replacement schemas with parameters indexed by `Fin n`. -/
@[simp]
theorem Theory.zf_model_iff : M ⊨ Theory.zf ↔
    M ⊨ set.extensionality ∧ M ⊨ set.emptySet ∧ M ⊨ set.pairing ∧ M ⊨ set.union ∧
      M ⊨ set.powerSet ∧ M ⊨ set.infinity ∧ M ⊨ set.foundation ∧
      (∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)), M ⊨ set.separation φ) ∧
      ∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 2)), M ⊨ set.replacement φ := by
  simp [Theory.zf, Theory.model_iff, or_imp, forall_and, and_assoc]

/-- A structure models ZFC exactly when it satisfies the Axiom of Choice and models ZF. -/
@[simp]
theorem Theory.zfc_model_iff : M ⊨ Theory.zfc ↔ M ⊨ set.choice ∧ M ⊨ Theory.zf :=
  Theory.model_insert_iff

/-- Every model of ZFC is a model of ZF: typeclass inference supplies the instance
`M ⊨ Theory.zf` from `M ⊨ Theory.zfc`. -/
instance [h : M ⊨ Theory.zfc] : M ⊨ Theory.zf :=
  h.mono (Set.subset_insert _ _)

namespace set

variable {α : Type*}

/-- A model of ZF satisfies Power Set. -/
theorem realize_powerSet_of_model_zf [M ⊨ Theory.zf] : M ⊨ powerSet :=
  Theory.realize_sentence_of_mem Theory.zf (by simp [Theory.zf])

/-- A structure satisfying the instances of the Separation schema whose parameters are indexed by
`Fin n` satisfies the instance for a formula whose parameters are indexed by any finite type:
relabel the parameters along an equivalence with `Fin n`. -/
theorem realize_separation_of_forall_fin
    (hsep : ∀ n (ψ : Language.set.Formula (Fin n ⊕ Fin 1)), M ⊨ separation ψ) [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 1)) : M ⊨ separation φ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have h := hsep n (φ.relabel (Sum.map e id))
  rw [realize_separation] at h ⊢
  intro v z
  simpa [Sum.elim_comp_map, Function.comp_assoc] using h (v ∘ e.symm) z

/-- A model of ZF satisfies the instance of the Separation schema for a formula whose parameters
are indexed by any finite type, not only by `Fin n`. -/
theorem realize_separation_of_model_zf [M ⊨ Theory.zf] [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 1)) : M ⊨ separation φ :=
  realize_separation_of_forall_fin
    (fun _ ψ ↦ Theory.realize_sentence_of_mem Theory.zf (separation_mem_zf ψ)) φ

/-- A model of ZF satisfies the instance of the Replacement schema for a formula whose parameters
are indexed by any finite type, not only by `Fin n`: relabel the parameters along an equivalence
with `Fin n`. -/
theorem realize_replacement_of_model_zf [M ⊨ Theory.zf] [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 2)) : M ⊨ replacement φ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have h := Theory.realize_sentence_of_mem (M := M) Theory.zf
    (replacement_mem_zf (φ.relabel (Sum.map e id)))
  rw [realize_replacement] at h ⊢
  intro v A
  simpa [Sum.elim_comp_map, Function.comp_assoc] using h (v ∘ e.symm) A

/-- The image of an element of a model of ZF under a function defined by a formula, for a formula
with parameters indexed by a finite type. -/
private theorem exists_forall_mem_iff_exists_mem_realize_of_finite [M ⊨ Theory.zf] [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 2)) (w : α → M) (A : M)
    (hφ : ∀ x, RelMap mem ![x, A] → ∀ y y', φ.Realize (Sum.elim w ![x, y]) →
      φ.Realize (Sum.elim w ![x, y']) → y = y') :
    ∃ B : M, ∀ y, RelMap mem ![y, B] ↔ ∃ x, RelMap mem ![x, A] ∧
      φ.Realize (Sum.elim w ![x, y]) := by
  -- Separate `A` to the domain of `φ`, the elements `x` with `φ(x, y)` for some `y`.
  obtain ⟨D, hD⟩ := (realize_separation _).1 (realize_separation_of_model_zf ((φ.relabel
    (Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inl (Sum.inr 0), Sum.inr 0])).iExs (Fin 1))) w A
  have hD' : ∀ x, RelMap mem ![x, D] ↔
      RelMap mem ![x, A] ∧ ∃ y, φ.Realize (Sum.elim w ![x, y]) := by
    refine fun x ↦ (hD x).trans (and_congr_right fun _ ↦ ?_)
    rw [Formula.realize_iExs]
    refine ⟨fun ⟨i, h⟩ ↦ ⟨i 0, ?_⟩, fun ⟨y, h⟩ ↦ ⟨![y], ?_⟩⟩ <;>
    · rw [Formula.realize_relabel] at *
      convert h using 2
      funext j
      match j with
      | .inl _ => rfl
      | .inr 0 => rfl
      | .inr 1 => rfl
  -- Replacement on the domain gives an element containing the image; separate it by the formula
  -- `∃ x, x ∈ A ∧ φ(x, y)`.
  obtain ⟨B', hB'⟩ := (realize_replacement φ).1 (realize_replacement_of_model_zf φ) w D
    fun x hx ↦ have ⟨hxA, y, hy⟩ := (hD' x).1 hx
      ⟨y, hy, fun y' hy' ↦ hφ x hxA y' y hy' hy⟩
  obtain ⟨B, hB⟩ := (realize_separation _).1 (realize_separation_of_model_zf (imageFormula φ))
    (Sum.elim w ![A]) B'
  refine ⟨B, fun y ↦ ?_⟩
  simp only [realize_imageFormula, Sum.elim_inr, Matrix.cons_val_zero, Sum.elim_comp_inl] at hB
  rw [hB]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨x, hx, hxy⟩ ↦ ⟨?_, x, hx, hxy⟩⟩
  -- The value given by Replacement at `x` is `y`, since `φ` is single valued on `A`.
  obtain ⟨y', hy', hxy'⟩ := hB' x ((hD' x).2 ⟨hx, y, hxy⟩)
  rwa [hφ x hx y y' hxy hxy']

/-- **The image of a set under a definable function.** In a model of ZF, for a formula `φ(x, y)`
of set theory with parameters, values `w` of the parameters, and an element `A` on which `φ` is
single valued, the image `{y | ∃ x ∈ A, φ(x, y)}` is an element. It is the Replacement instance for
`φ` on the domain of `φ` in `A`, followed by Separation. Only the finitely many parameters
occurring free in `φ` matter (`FirstOrder.Language.BoundedFormula.restrictFreeVarLeft`). -/
theorem exists_forall_mem_iff_exists_mem_realize_of_model_zf [M ⊨ Theory.zf]
    (φ : Language.set.Formula (α ⊕ Fin 2)) (w : α → M) (A : M)
    (hφ : ∀ x, RelMap mem ![x, A] → ∀ y y', φ.Realize (Sum.elim w ![x, y]) →
      φ.Realize (Sum.elim w ![x, y']) → y = y') :
    ∃ B : M, ∀ y, RelMap mem ![y, B] ↔ ∃ x, RelMap mem ![x, A] ∧
      φ.Realize (Sum.elim w ![x, y]) := by
  classical
  simpa only [Formula.realize_restrictFreeVarLeft] using
    exists_forall_mem_iff_exists_mem_realize_of_finite φ.restrictFreeVarLeft (w ∘ (↑)) A
      (by simpa only [Formula.realize_restrictFreeVarLeft] using hφ)

end set

end Language

end FirstOrder
