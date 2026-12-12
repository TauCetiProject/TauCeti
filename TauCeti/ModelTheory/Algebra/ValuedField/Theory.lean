/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.ValuedField.Language
public import Mathlib.ModelTheory.Algebra.Field.Basic
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

/-!
# The first-order theory of valued fields

`TauCeti.Theory.valuedField` adds valuation-divisibility axioms to the theory of fields.
The divisibility relation is total and transitive, is closed under addition of dividends
and multiplication of both arguments, and does not relate zero to one. Trivial valuations
are allowed.

Every `ValuationSubring.valStructure` is a model. Conversely, a model whose ring reduct
is equipped with its compatible field structure gives `TauCeti.valuationSubringOfModel`,
with carrier the elements divisible by one. Its divisibility is exactly the original relation,
and recovering the valuation subring of `V.valStructure` returns `V`.

For an abstract model, first take the ring reduct along `LHom.sumInl`, use
`TauCeti.model_field_of_model_valuedField`, and equip it with Mathlib's
`FirstOrder.Field.fieldOfModelField` and `FirstOrder.Field.compatibleRingOfModelField`.
The reconstruction then applies without any additional mathematical assumptions.

The axioms and correspondence follow van den Dries, *Lectures on the model theory of valued
fields*, Definition 3.26 and Lemma 3.27. The reconstruction uses Mathlib's `ValuativeRel`
and its canonical valuation, reversing the arguments to match the divisor-first convention.
-/

public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace TauCeti

/-- The five valuation-divisibility axioms, in divisor-first convention. -/
inductive ValuedFieldAxiom
  | total
  | trans
  | add
  | mul
  | zeroNotDvdOne

/-- The first-order sentence expressing a valuation-divisibility axiom. -/
def ValuedFieldAxiom.toSentence : ValuedFieldAxiom → valLang.Sentence
  | .total => valDvd.total
  | .trans => valDvd.transitive
  | .add => ∀' ∀' ∀' (valDvd.boundedFormula₂ &0 &1 ⟹
      valDvd.boundedFormula₂ &0 &2 ⟹
      valDvd.boundedFormula₂ &0 (Term.func (.inl Ring.addFunc) ![&1, &2]))
  | .mul => ∀' ∀' ∀' (valDvd.boundedFormula₂ &0 &1 ⟹
      valDvd.boundedFormula₂ (Term.func (.inl Ring.mulFunc) ![&0, &2])
        (Term.func (.inl Ring.mulFunc) ![&1, &2]))
  | .zeroNotDvdOne => ∼(valDvd.boundedFormula₂
      (Term.func (.inl Ring.zeroFunc) ![]) (Term.func (.inl Ring.oneFunc) ![]))

/-- The first-order theory of fields equipped with valuation divisibility. -/
def Theory.valuedField : valLang.Theory :=
  (LHom.sumInl : Language.ring →ᴸ valLang).onTheory Theory.field ∪
    Set.range ValuedFieldAxiom.toSentence

/-- The algebraic meaning of a valuation-divisibility axiom. -/
def ValuedFieldAxiom.toProp (K : Type*) [valLang.Structure K]
    [Add K] [Mul K] [Zero K] [One K] : ValuedFieldAxiom → Prop
  | .total => ∀ x y : K, RelMap valDvd ![x, y] ∨ RelMap valDvd ![y, x]
  | .trans => ∀ x y z : K, RelMap valDvd ![x, y] → RelMap valDvd ![y, z] →
      RelMap valDvd ![x, z]
  | .add => ∀ x y z : K, RelMap valDvd ![x, y] → RelMap valDvd ![x, z] →
      RelMap valDvd ![x, y + z]
  | .mul => ∀ x y z : K, RelMap valDvd ![x, y] → RelMap valDvd ![x * z, y * z]
  | .zeroNotDvdOne => ¬ RelMap valDvd ![(0 : K), 1]

section Semantics

variable {K : Type*} [valLang.Structure K] [Language.ring.Structure K]
  [(LHom.sumInl : Language.ring →ᴸ valLang).IsExpansionOn K]

/-- The ring reduct of a model of valued fields is a model of fields. -/
theorem model_field_of_model_valuedField [K ⊨ Theory.valuedField] : K ⊨ Theory.field := by
  have h := (Theory.model_union_iff.mp (inferInstance : K ⊨ Theory.valuedField)).1
  exact (LHom.onTheory_model _ _).mp h

end Semantics

section Semantics

variable {K : Type*} [valLang.Structure K]
  [Add K] [Mul K] [Neg K] [Zero K] [One K] [Ring.CompatibleRing K]
  [(LHom.sumInl : Language.ring →ᴸ valLang).IsExpansionOn K]

/-- Realizing a valuation-divisibility sentence gives its algebraic meaning. -/
@[simp]
theorem ValuedFieldAxiom.realize_toSentence_iff (ax : ValuedFieldAxiom) :
    (K ⊨ ax.toSentence) ↔ ax.toProp K := by
  have hf (n : ℕ) (f : Language.ring.Functions n) (xs : Fin n → K) :
      funMap (L := valLang) (.inl f) xs = funMap f xs :=
    (LHom.sumInl : Language.ring →ᴸ valLang).map_onFunction f xs
  cases ax <;>
    simp [ValuedFieldAxiom.toSentence, ValuedFieldAxiom.toProp,
      Sentence.Realize, Formula.Realize, Relations.total, Relations.transitive,
      Term.realize, hf, Fin.snoc]

/-- Models of the valued-field theory satisfy every valuation-divisibility axiom. -/
theorem ValuedFieldAxiom.toProp_of_model [K ⊨ Theory.valuedField]
    (ax : ValuedFieldAxiom) : ax.toProp K := by
  apply ax.realize_toSentence_iff.mp
  exact Theory.realize_sentence_of_mem Theory.valuedField
    (Or.inr (Set.mem_range_self ax))

end Semantics

section Reconstruction

variable {K : Type*} [Field K] [valLang.Structure K] [Ring.CompatibleRing K]
  [(LHom.sumInl : Language.ring →ᴸ valLang).IsExpansionOn K]
  [K ⊨ Theory.valuedField]

/-- The valuative relation of a model of valued fields reverses valuation divisibility. -/
@[instance_reducible]
def valuativeRelOfModel : ValuativeRel K where
  vle x y := RelMap valDvd ![y, x]
  vle_total x y := ValuedFieldAxiom.total.toProp_of_model y x
  vle_trans hxy hyz := ValuedFieldAxiom.trans.toProp_of_model _ _ _ hyz hxy
  vle_add hx hy := ValuedFieldAxiom.add.toProp_of_model _ _ _ hx hy
  mul_vle_mul_left h z := ValuedFieldAxiom.mul.toProp_of_model _ _ z h
  vle_mul_cancel {x y z} hz h := by
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz ((ValuedFieldAxiom.total.toProp_of_model 0 0).elim id id)
    simpa [hz0] using ValuedFieldAxiom.mul.toProp_of_model _ _ z⁻¹ h
  not_vle_one_zero := ValuedFieldAxiom.zeroNotDvdOne.toProp_of_model
  vle_mul_comm {x y} := by
    have h := ValuedFieldAxiom.total.toProp_of_model (x * y) (x * y)
    simpa [mul_comm] using h.elim id id

/-- The valuative relation reconstructed from a model is reversed divisibility. -/
@[simp]
theorem valuativeRelOfModel_vle (x y : K) :
    @ValuativeRel.vle K _ valuativeRelOfModel x y ↔ RelMap valDvd ![y, x] := Iff.rfl

/-- Recover the valuation subring of a model as the elements divisible by one. -/
noncomputable def valuationSubringOfModel : ValuationSubring K :=
  letI := valuativeRelOfModel (K := K)
  (ValuativeRel.valuation K).valuationSubring

/-- Membership in the recovered valuation subring means divisibility by one. -/
@[simp]
theorem mem_valuationSubringOfModel (x : K) :
    x ∈ valuationSubringOfModel ↔ RelMap valDvd ![1, x] := by
  let := valuativeRelOfModel (K := K)
  exact (Valuation.mem_valuationSubring_iff _ _).trans
    (Valuation.vle_one_iff (ValuativeRel.valuation K)).symm

/-- The recovered valuation subring induces exactly the original divisibility relation. -/
theorem relMap_valDvd_iff_exists (x y : K) :
    RelMap valDvd ![x, y] ↔ ∃ a ∈ valuationSubringOfModel, a * x = y := by
  let := valuativeRelOfModel (K := K)
  have h : (∃ a ∈ valuationSubringOfModel, a * x = y) ↔
      (x = 0 → y = 0) ∧ y / x ∈ valuationSubringOfModel := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      (ValuationSubring.valStructure_relMap_valDvd_iff_exists
        valuationSubringOfModel ![x, y]).symm.trans
        (ValuationSubring.valStructure_relMap_valDvd_iff valuationSubringOfModel ![x, y])
  rw [h, mem_valuationSubringOfModel, ← valuativeRelOfModel_vle,
    ← valuativeRelOfModel_vle]
  by_cases hx : x = 0
  · subst x
    simp only [div_zero, ValuativeRel.vle_zero_iff, ValuativeRel.zero_vle,
      and_true, true_implies]
  · simp only [ValuativeRel.div_vle_one_iff hx, hx, false_implies, true_and]

end Reconstruction

end TauCeti

namespace ValuationSubring

open TauCeti

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- Every valued field satisfies the first-order theory of valued fields. -/
instance model_valuedField : @Theory.Model valLang K V.valStructure Theory.valuedField := by
  let := Ring.compatibleRingOfRing K
  let := V.valStructure
  let := V.valStructure_isExpansionOn
  apply Theory.model_union_iff.mpr
  refine ⟨(LHom.onTheory_model _ _).mpr inferInstance, ?_⟩
  constructor
  rintro _ ⟨ax, rfl⟩
  rw [ValuedFieldAxiom.realize_toSentence_iff]
  simp only [ValuedFieldAxiom.toProp, V.valStructure_relMap_valDvd_iff_exists,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  cases ax with
  | total =>
    intro x y
    by_cases hx : x = 0
    · subst x
      exact Or.inr ⟨0, V.zero_mem, zero_mul _⟩
    by_cases hy : y = 0
    · subst y
      exact Or.inl ⟨0, V.zero_mem, zero_mul _⟩
    rcases V.mem_or_inv_mem (y / x) with h | h
    · exact Or.inl ⟨y / x, h, div_mul_cancel₀ _ hx⟩
    · exact Or.inr ⟨x / y, by simpa using h, div_mul_cancel₀ _ hy⟩
  | trans =>
    rintro x y z ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨b * a, V.mul_mem _ _ hb ha, by ring⟩
  | add =>
    rintro x y z ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, V.add_mem _ _ ha hb, by ring⟩
  | mul =>
    rintro x y z ⟨a, ha, rfl⟩
    exact ⟨a, ha, by ring⟩
  | zeroNotDvdOne =>
    rintro ⟨a, _, h⟩
    simp at h

/-- Reconstructing the valuation subring of its associated structure returns the subring. -/
@[simp]
theorem valuationSubringOfModel_valStructure :
    letI := Ring.compatibleRingOfRing K
    letI := V.valStructure
    letI := V.valStructure_isExpansionOn
    valuationSubringOfModel = V := by
  let := Ring.compatibleRingOfRing K
  let := V.valStructure
  let := V.valStructure_isExpansionOn
  ext x
  rw [mem_valuationSubringOfModel, V.valStructure_relMap_valDvd_one_iff]

end ValuationSubring
