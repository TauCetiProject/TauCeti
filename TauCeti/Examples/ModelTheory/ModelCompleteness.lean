/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Order
public import TauCeti.ModelTheory.Algebra.OrderedGroup.Theory
public import TauCeti.ModelTheory.ModelCompleteness.Diagram
import TauCeti.ModelTheory.Algebra.OrderedGroup.Divisible
import TauCeti.ModelTheory.Order
import TauCeti.ModelTheory.RelationalConfiguration.UnaryPredicate

/-!
# Checks for model completeness and the atomic diagram criterion

Examples exercising `FirstOrder.Language.Theory.IsModelComplete.isComplete_union_atomicDiagram`
and recording the boundary cases of model completeness:

* Over `FirstOrder.Language.Theory.doag`, adding the atomic diagram of `Multiplicative ℚ` gives a
  complete theory.
* In `TauCeti.orderedGroup`, the theory of `Multiplicative ℤ` and `Theory.zGroup` are not model
  complete: squaring embeds `Multiplicative ℤ` into itself (isomorphically onto `2ℤ`) without
  preserving the least element greater than `1`. Correspondingly, `Theory.zGroup ∪ diag(ℤ)` is not
  complete.
* The empty order models `FirstOrder.Language.order.dlo`, and its unique embedding into `ℚ` fails
  to preserve `∃ x, ⊤`; this is why `FirstOrder.Language.Theory.IsModelComplete` quantifies over
  nonempty models.
* A model complete theory can have `PEmpty` as a model for which `T ∪ diag(PEmpty)` is not
  complete, showing that `[Nonempty M]` cannot be dropped in
  `FirstOrder.Language.Theory.IsModelComplete.isComplete_union_atomicDiagram`.
-/

public section

universe u

namespace TauCeti

open FirstOrder FirstOrder.Language

/-- Adding the atomic diagram of `Multiplicative ℚ` to the theory of nontrivial divisible ordered
abelian groups gives a complete theory. -/
example :
    letI := orderedGroupStructure (Multiplicative ℚ)
    ((orderedGroup.lhomWithConstants (Multiplicative ℚ)).onTheory Theory.doag ∪
      orderedGroup.atomicDiagram (Multiplicative ℚ)).IsComplete := by
  let := orderedGroupStructure (Multiplicative ℚ)
  exact Theory.isModelComplete_doag.isComplete_union_atomicDiagram (Multiplicative ℚ)

section IntOrderedGroup

attribute [local instance] Group.structureOfGroup orderedGroupStructure

/-- The squaring embedding `x ↦ x ^ 2` of `Multiplicative ℤ` into itself, as an embedding in the
language of ordered groups. Its image is `Multiplicative (2ℤ)`. -/
private def mulIntSqEmbedding : Multiplicative ℤ ↪[orderedGroup] Multiplicative ℤ where
  toFun x := x ^ 2
  inj' := (pow_left_strictMono (n := 2) two_ne_zero).injective
  map_fun' {n} f xs := by
    rcases f with f | f
    · rw [orderedGroupStructure_funMap]
      simpa only [MonoidHom.coe_groupLanguageHom, Function.comp_def, powMonoidHom_apply] using
        (powMonoidHom (α := Multiplicative ℤ) 2).groupLanguageHom.map_fun f xs
    · exact isEmptyElim f
  map_rel' {n} r xs := by
    rcases r with r | r
    · exact isEmptyElim r
    · cases r
      refine (relMap_leSymb _).trans (Iff.trans ?_ (relMap_leSymb _).symm)
      exact pow_le_pow_iff_left two_ne_zero

/-- The formula `1 < x ∧ ∀ y, 1 < y → x ≤ y` as a formula in one free variable, asserting that its
argument is the least element greater than `1`. -/
private def isLeastOneLt : orderedGroup.Formula (Fin 1) :=
  OrderedGroup.isLeastOneLtFormula.toFormula.relabel (Sum.elim Empty.elim id)

private theorem realize_isLeastOneLt {Γ : Type*} [CommGroup Γ] [LinearOrder Γ]
    (x : Fin 1 → Γ) :
    isLeastOneLt.Realize x ↔ IsLeast {γ : Γ | 1 < γ} (x 0) := by
  rw [isLeastOneLt, Formula.realize_relabel, BoundedFormula.realize_toFormula,
    OrderedGroup.realize_isLeastOneLtFormula]
  rfl

private theorem mulIntSqEmbedding_not_preserve_isLeastOneLt :
    isLeastOneLt.Realize ![Multiplicative.ofAdd (1 : ℤ)] ∧
      ¬ isLeastOneLt.Realize (mulIntSqEmbedding ∘ ![Multiplicative.ofAdd (1 : ℤ)]) := by
  rw [realize_isLeastOneLt, realize_isLeastOneLt]
  refine ⟨⟨?_, fun y hy => ?_⟩, fun h => ?_⟩
  · simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, ← Multiplicative.toAdd_lt, toAdd_one,
      toAdd_ofAdd]
    omega
  · simp only [Matrix.cons_val_zero, ← Multiplicative.toAdd_le, toAdd_ofAdd]
    rw [Set.mem_ofPred_eq, ← Multiplicative.toAdd_lt, toAdd_one] at hy
    omega
  · have h1 : (1 : Multiplicative ℤ) < Multiplicative.ofAdd (1 : ℤ) := by
      rw [← Multiplicative.toAdd_lt, toAdd_one, toAdd_ofAdd]
      omega
    have hle : (Multiplicative.ofAdd (1 : ℤ) ^ 2) ≤ Multiplicative.ofAdd (1 : ℤ) := h.2 h1
    rw [← Multiplicative.toAdd_le, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hle
    omega

/-- The complete theory of `Multiplicative ℤ` in the language of ordered groups is not model
complete: squaring embeds `Multiplicative ℤ` into itself without preserving the least element
greater than `1`. -/
theorem not_isModelComplete_completeTheory_multiplicative_int :
    ¬ (orderedGroup.completeTheory (Multiplicative ℤ)).IsModelComplete := by
  intro h
  obtain ⟨h₁, h₂⟩ := mulIntSqEmbedding_not_preserve_isLeastOneLt
  exact h₂ ((h.realize_embedding mulIntSqEmbedding isLeastOneLt
    ![Multiplicative.ofAdd (1 : ℤ)]).2 h₁)

/-- The theory of `ℤ`-groups in the language of ordered groups is not model complete. -/
theorem not_isModelComplete_zGroup : ¬ Theory.zGroup.IsModelComplete := by
  intro h
  have := OrderedGroup.model_zGroup_multiplicative_int
  exact not_isModelComplete_completeTheory_multiplicative_int
    (h.mono fun _ hφ => Theory.realize_sentence_of_mem _ hφ)

/-- Adding the atomic diagram of `Multiplicative ℤ` to `Theory.zGroup` does not produce a
complete theory: the identity and squaring expansions of `Multiplicative ℤ` both model it and
disagree on whether `1` is the least element greater than `0` (in additive notation). -/
theorem not_isComplete_union_atomicDiagram_multiplicative_int :
    ¬ ((orderedGroup.lhomWithConstants (Multiplicative ℤ)).onTheory Theory.zGroup ∪
      orderedGroup.atomicDiagram (Multiplicative ℤ)).IsComplete := by
  intro hcomp
  have := OrderedGroup.model_zGroup_multiplicative_int
  obtain ⟨h₁, h₂⟩ := mulIntSqEmbedding_not_preserve_isLeastOneLt
  exact h₂ ((Theory.realize_embedding_of_isComplete_union_atomicDiagram hcomp
    mulIntSqEmbedding isLeastOneLt ![Multiplicative.ofAdd (1 : ℤ)]).2 h₁)

end IntOrderedGroup

section EmptyOrder

/-- The empty order models `Language.order.dlo`. -/
theorem model_dlo_pempty :
    letI := orderStructure PEmpty.{u + 1}
    PEmpty.{u + 1} ⊨ Language.order.dlo := by
  let := orderStructure PEmpty.{u + 1}
  have := Subsingleton.instDenselyOrdered (X := PEmpty.{u + 1})
  infer_instance

/-- The empty order embeds into `ℚ`, and the sentence `∃ x, ⊤` holds in `ℚ` and fails in
`PEmpty`. -/
theorem exists_embedding_pempty_rat_not_realize_ex_top :
    letI := orderStructure PEmpty.{1}
    letI := orderStructure ℚ
    ∃ f : PEmpty.{1} ↪[Language.order] ℚ,
      let σ : Language.order.Sentence := ∃' ⊤
      ℚ ⊨ σ ∧ ¬ PEmpty.{1} ⊨ σ ∧
        ¬ (Formula.Realize (M := ℚ) σ (f ∘ Empty.elim) ↔
          Formula.Realize (M := PEmpty.{1}) σ Empty.elim) := by
  let := orderStructure PEmpty.{1}
  let := orderStructure ℚ
  let f : PEmpty.{1} ↪[Language.order] ℚ :=
    StrongHomClass.toEmbedding (OrderEmbedding.ofIsEmpty : PEmpty.{1} ↪o ℚ)
  refine ⟨f, ?_, ?_, ?_⟩
  · simp [Sentence.Realize, Formula.Realize]
  · simp [Sentence.Realize, Formula.Realize]
  · intro h
    have hq : Formula.Realize (M := ℚ) (∃' ⊤ : Language.order.Sentence) (f ∘ Empty.elim) := by
      rw [Formula.Realize, BoundedFormula.realize_ex]
      exact ⟨0, by simp⟩
    have hp := h.1 hq
    rw [Formula.Realize, BoundedFormula.realize_ex] at hp
    exact PEmpty.elim hp.choose

end EmptyOrder

section EmptyModelCompleteness

/-- The theory of structures with at most one element, in a language with one unary relation. -/
private def atMostOneTheory : unaryPredicateLanguage.Theory :=
  {(Sentence.cardGe unaryPredicateLanguage 2).not}

private theorem model_atMostOneTheory_iff (M : Type*) [unaryPredicateLanguage.Structure M] :
    M ⊨ atMostOneTheory ↔ Subsingleton M := by
  rw [atMostOneTheory, Theory.model_singleton_iff, Sentence.realize_not,
    Sentence.realize_cardGe_two_iff, not_nontrivial_iff_subsingleton]

/-- The theory of subsingletons in `unaryPredicateLanguage` is model complete: every embedding
between nonempty subsingletons is a bijection, hence an isomorphism. -/
private theorem isModelComplete_atMostOneTheory : atMostOneTheory.IsModelComplete := by
  rw [Theory.isModelComplete_iff]
  intro M N _ _ hM hN _ _ f n φ x
  have : Subsingleton M := (model_atMostOneTheory_iff M).1 hM
  have : Subsingleton N := (model_atMostOneTheory_iff N).1 hN
  let e : M ≃[unaryPredicateLanguage] N :=
    { toEquiv := f.toEmbedding.equivOfSurjective (Function.surjective_to_subsingleton f)
      map_fun' := fun g => isEmptyElim g
      map_rel' := fun R => f.map_rel' R }
  exact StrongHomClass.realize_formula e φ

/-- The `unaryPredicateLanguage`-structure on `PEmpty`. -/
@[instance_reducible]
private noncomputable def pemptyUnaryRelStructure :
    unaryPredicateLanguage.Structure PEmpty.{1} where
  funMap g := isEmptyElim g
  RelMap R xs := by
    cases R
    exact PEmpty.elim (xs 0)

/-- A `unaryPredicateLanguage`-structure on `Unit` whose unary relation holds constantly as `p`. -/
@[instance_reducible]
private noncomputable def unitUnaryRelStructure (p : Prop) :
    unaryPredicateLanguage.Structure Unit where
  funMap g := isEmptyElim g
  RelMap _ _ := p

/-- The unique embedding of `PEmpty` into `Unit` with constant unary relation `p`. -/
private noncomputable def pemptyToUnitEmb (p : Prop) :
    letI : unaryPredicateLanguage.Structure PEmpty.{1} := pemptyUnaryRelStructure
    letI : unaryPredicateLanguage.Structure Unit := unitUnaryRelStructure p
    PEmpty.{1} ↪[unaryPredicateLanguage] Unit :=
  letI : unaryPredicateLanguage.Structure PEmpty.{1} := pemptyUnaryRelStructure
  letI : unaryPredicateLanguage.Structure Unit := unitUnaryRelStructure p
  { toFun := PEmpty.elim
    inj' := fun x => PEmpty.elim x
    map_fun' := fun g => isEmptyElim g
    map_rel' := fun R xs => by
      cases R
      exact PEmpty.elim (xs 0) }

/-- The `unaryPredicateLanguage[[PEmpty]]`-model of `atMostOneTheory ∪ diag(PEmpty)` on `Unit`
with constant unary relation `p`. -/
private noncomputable def unitUnaryRelModel (p : Prop) :
    letI : unaryPredicateLanguage.Structure PEmpty.{1} := pemptyUnaryRelStructure
    Theory.ModelType
      ((unaryPredicateLanguage.lhomWithConstants PEmpty.{1}).onTheory atMostOneTheory ∪
        unaryPredicateLanguage.atomicDiagram PEmpty.{1}) :=
  letI : unaryPredicateLanguage.Structure PEmpty.{1} := pemptyUnaryRelStructure
  letI S := unitUnaryRelStructure p
  letI f := pemptyToUnitEmb p
  letI W : unaryPredicateLanguage[[PEmpty.{1}]].Structure Unit :=
    @withConstantsStructure unaryPredicateLanguage Unit S PEmpty.{1} (constantsOn.structure f)
  { Carrier := Unit, struc := W, nonempty' := inferInstance
    is_model := @Theory.model_union_iff _ Unit W _ _ |>.2
      ⟨@LHom.onTheory_model _ _ Unit S W _ _ _ |>.2
        ((@model_atMostOneTheory_iff Unit S).2 inferInstance),
        @Embedding.model_atomicDiagram _ _ _ pemptyUnaryRelStructure S f⟩ }

/-- The sentence `∃ x, R x` in `unaryPredicateLanguage[[PEmpty]]`. -/
private noncomputable def exUnaryRelSentence : unaryPredicateLanguage[[PEmpty.{1}]].Sentence :=
  ∃' ((unaryPredicateLanguage.lhomWithConstants PEmpty.{1}).onRelation
    unaryPredicateSymb).boundedFormula ![&0]

private theorem realize_exUnaryRelSentence_unitUnaryRelModel (p : Prop) :
    letI : unaryPredicateLanguage.Structure PEmpty.{1} := pemptyUnaryRelStructure
    (unitUnaryRelModel p) ⊨ exUnaryRelSentence ↔ p := by
  let : unaryPredicateLanguage.Structure PEmpty.{1} := pemptyUnaryRelStructure
  let : unaryPredicateLanguage.Structure Unit := unitUnaryRelStructure p
  let : (constantsOn PEmpty.{1}).Structure Unit := constantsOn.structure (pemptyToUnitEmb p)
  simp only [exUnaryRelSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_rel]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

/-- There is a model complete theory with `PEmpty` as a model for which `T ∪ diag(PEmpty)` is not
complete, showing that `[Nonempty M]` cannot be dropped in
`Theory.IsModelComplete.isComplete_union_atomicDiagram`. -/
theorem exists_isModelComplete_model_pempty_not_isComplete_union_atomicDiagram :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (_ : L.Structure PEmpty.{1}),
      T.IsModelComplete ∧ PEmpty.{1} ⊨ T ∧
        ¬ ((L.lhomWithConstants PEmpty.{1}).onTheory T ∪
          L.atomicDiagram PEmpty.{1}).IsComplete := by
  let : unaryPredicateLanguage.Structure PEmpty.{1} := pemptyUnaryRelStructure
  have hP : PEmpty.{1} ⊨ atMostOneTheory := (model_atMostOneTheory_iff PEmpty.{1}).2 inferInstance
  refine ⟨unaryPredicateLanguage, atMostOneTheory, pemptyUnaryRelStructure,
    isModelComplete_atMostOneTheory, hP, fun hcomp => ?_⟩
  have hσ := (hcomp.models_elementarily_equivalent (unitUnaryRelModel True)
    (unitUnaryRelModel False)).realize_sentence exUnaryRelSentence
  rw [realize_exUnaryRelSentence_unitUnaryRelModel,
    realize_exUnaryRelSentence_unitUnaryRelModel] at hσ
  exact hσ.1 trivial

end EmptyModelCompleteness

end TauCeti
