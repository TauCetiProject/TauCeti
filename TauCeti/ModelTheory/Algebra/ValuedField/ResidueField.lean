/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.Ring.Hom
public import TauCeti.ModelTheory.Algebra.ValuedField.Language
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Interpreting the residue field in a valued field

Let `K` be a field with a valuation subring `V`, viewed as a `valLang`-structure through
`ValuationSubring.valStructure`, and let `k = IsLocalRing.ResidueField V`. The residue field is
interpretable in `K` without parameters: its elements are represented by the elements of `V`,
and two elements of `V` represent the same residue exactly when their difference is not a
unit of `V`, that is, when it does not divide `1`.

This file makes the interpretation explicit. For a formula `φ` in the language of rings,
`φ.toResidue` is the `valLang`-formula obtained by relativizing every quantifier to `V`,
written `1 ∣ x`, and replacing every equation `s = t` by `¬ (s - t ∣ 1)`. It is defined by
recursion on `φ`, uniformly in the valued field.

## Main results

* `FirstOrder.Language.BoundedFormula.realize_toResidue`: for elements of `V`, `φ.toResidue`
  holds in `K` exactly when `φ` holds in `k` at their residues.
* `FirstOrder.Language.Sentence.realize_toResidue`: a ring sentence `φ` holds in `k` exactly
  when the `valLang`-sentence `φ.toResidue` holds in `K`.
* `FirstOrder.Language.ElementarilyEquivalent.residueField`: elementarily equivalent valued
  fields have elementarily equivalent residue fields.

The interpretation is the first half of the passage from the theory of a valued field to the
theories of its residue field and value group, along which the Ax–Kochen–Ershov principle
compares valued fields.

## References

* L. van den Dries, *Lectures on the model theory of valued fields*, in *Model Theory in Algebra,
  Analysis and Arithmetic*, Lecture Notes in Math. 2111, Springer, 2014. The language `L_val`
  is its Definition 3.26.
-/

public section

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

namespace FirstOrder.Language.BoundedFormula

open TauCeti

variable {α : Type*}

/-- The interpretation of a ring formula in the residue field of a valued field. Quantifiers are
relativized to the valuation ring, the elements `x` with `1 ∣ x`, and an equation `s = t`
becomes `¬ (s - t ∣ 1)`: the difference of two elements of the valuation ring is a nonunit
exactly when they have the same residue. -/
def toResidue : ∀ {n}, Language.ring.BoundedFormula α n → valLang.BoundedFormula α n
  | _, falsum => falsum
  | _, equal t₁ t₂ =>
    ∼(valDvd.boundedFormula₂ (LHom.sumInl.onTerm (t₁ + -t₂)) (LHom.sumInl.onTerm 1))
  | _, rel R _ => isEmptyElim R
  | _, imp φ ψ => φ.toResidue.imp ψ.toResidue
  | n, all φ => ∀' (valDvd.boundedFormula₂ (LHom.sumInl.onTerm 1) (var (Sum.inr (Fin.last n))) ⟹
      φ.toResidue)

/-- `toResidue` sends `⊥` to `⊥`. -/
@[simp]
theorem toResidue_falsum {n : ℕ} :
    (falsum : Language.ring.BoundedFormula α n).toResidue = falsum := by
  rw [toResidue]

/-- `toResidue` sends an equation `t₁ = t₂` to `¬ (t₁ - t₂ ∣ 1)`. -/
@[simp]
theorem toResidue_equal {n : ℕ} (t₁ t₂ : Language.ring.Term (α ⊕ Fin n)) :
    (equal t₁ t₂).toResidue =
      ∼(valDvd.boundedFormula₂ (LHom.sumInl.onTerm (t₁ + -t₂)) (LHom.sumInl.onTerm 1)) := by
  rw [toResidue]

/-- `toResidue` commutes with implication. -/
@[simp]
theorem toResidue_imp {n : ℕ} (φ ψ : Language.ring.BoundedFormula α n) :
    (φ.imp ψ).toResidue = φ.toResidue.imp ψ.toResidue := by
  rw [toResidue]

/-- `toResidue` relativizes a universal quantifier to the elements `x` with `1 ∣ x`. -/
@[simp]
theorem toResidue_all {n : ℕ} (φ : Language.ring.BoundedFormula α (n + 1)) :
    φ.all.toResidue = ∀' (valDvd.boundedFormula₂ (LHom.sumInl.onTerm 1)
      (var (Sum.inr (Fin.last n))) ⟹ φ.toResidue) := by
  rw [toResidue]

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- Realizing a ring term of the valued field `K`, read as a `valLang`-term, at elements of `V`
gives an element of `V`: the realization of the term in `V`. -/
private theorem realize_onTerm_val {β : Type*} (t : Language.ring.Term β) (w : β → V) :
    @Term.realize valLang K V.valStructure β (Subtype.val ∘ w) (LHom.sumInl.onTerm t) =
      (t.realize w : V) := by
  let := V.valStructure
  have := V.valStructure_isExpansionOn
  rw [LHom.realize_onTerm]
  exact HomClass.realize_term V.subtype

/-- A difference of elements of a valuation ring is a nonunit exactly when the two elements have
the same residue; in `valLang`, the difference does not divide `1`. -/
private theorem not_relMap_valDvd_sub_one_iff (x y : V) :
    ¬ @Structure.RelMap valLang K V.valStructure 2 valDvd ![(↑(x + -y) : K), ((1 : V) : K)] ↔
      IsLocalRing.residue V x = IsLocalRing.residue V y := by
  rw [V.valStructure_relMap_valDvd_iff_exists, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_iff_exists_inv', not_iff_not, ← sub_eq_add_neg]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, ha⟩, Subtype.ext (by simpa using h)⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, b.property, by simpa using congrArg Subtype.val hb⟩

/-- The relativizing guard of `toResidue`: the new variable `x` satisfies `1 ∣ x` exactly when it
lies in `V`. -/
private theorem realize_valDvd_one_snoc_last {n : ℕ} (w : α → K) (ys : Fin n → K) (x : K) :
    @BoundedFormula.Realize valLang K V.valStructure α (n + 1)
        (valDvd.boundedFormula₂ (LHom.sumInl.onTerm 1) (var (Sum.inr (Fin.last n))))
        w (Fin.snoc ys x) ↔ x ∈ V := by
  let := V.valStructure
  have := V.valStructure_isExpansionOn
  rw [realize_rel₂, LHom.realize_onTerm, Ring.realize_one, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last]
  exact V.valStructure_relMap_valDvd_one_iff x

/-- **The residue field is interpretable.** For elements of the valuation ring `V`, the
`valLang`-formula `φ.toResidue` holds in the valued field `K` exactly when the ring formula `φ`
holds in the residue field at their residues. -/
@[simp]
theorem realize_toResidue {n : ℕ} (φ : Language.ring.BoundedFormula α n) (v : α → V)
    (xs : Fin n → V) :
    @BoundedFormula.Realize valLang K V.valStructure α n φ.toResidue (Subtype.val ∘ v)
        (Subtype.val ∘ xs) ↔
      φ.Realize (IsLocalRing.residue V ∘ v) (IsLocalRing.residue V ∘ xs) := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    let := V.valStructure
    rw [toResidue_equal, realize_not, realize_rel₂, ← Term.bdEqual, realize_bdEqual,
      ← Sum.comp_elim, realize_onTerm_val, realize_onTerm_val, ← Sum.comp_elim,
      HomClass.realize_term (IsLocalRing.residue V), HomClass.realize_term (IsLocalRing.residue V),
      Ring.realize_add, Ring.realize_neg, Ring.realize_one]
    exact not_relMap_valDvd_sub_one_iff V _ _
  | rel R _ => exact isEmptyElim R
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ xs) (ihψ xs)
  | all φ ih =>
    -- Quantifying over the elements `x` of `K` with `1 ∣ x` is quantifying over `V`, and every
    -- residue is the residue of an element of `V`.
    let := V.valStructure
    rw [toResidue_all, realize_all, realize_all]
    simp only [realize_imp, realize_valDvd_one_snoc_last]
    refine ⟨fun h ↦ IsLocalRing.residue_surjective.forall.2 fun y ↦ ?_, fun h x hx ↦ ?_⟩
    · rw [← Fin.comp_snoc, ← ih, Fin.comp_snoc]
      exact h y y.property
    · lift x to V using hx
      rw [← Fin.comp_snoc, ih, Fin.comp_snoc]
      exact h _

end FirstOrder.Language.BoundedFormula

namespace FirstOrder.Language

open TauCeti

variable {α : Type*} {K : Type*} [Field K] (V : ValuationSubring K)

/-- For elements of the valuation ring `V`, the `valLang`-formula `φ.toResidue` holds in the
valued field `K` exactly when the ring formula `φ` holds in the residue field at their
residues. -/
@[simp]
theorem Formula.realize_toResidue (φ : Language.ring.Formula α) (v : α → V) :
    @Formula.Realize valLang K V.valStructure α φ.toResidue (Subtype.val ∘ v) ↔
      φ.Realize (IsLocalRing.residue V ∘ v) := by
  let := V.valStructure
  rw [Formula.Realize, Formula.Realize, ← Unique.eq_default (Subtype.val ∘ (default : Fin 0 → V)),
    ← Unique.eq_default (IsLocalRing.residue V ∘ (default : Fin 0 → V))]
  exact BoundedFormula.realize_toResidue V φ v default

/-- **The residue field is interpretable.** A ring sentence `φ` holds in the residue field of a
valued field `K` exactly when the `valLang`-sentence `φ.toResidue` holds in `K`. -/
@[simp]
theorem Sentence.realize_toResidue (φ : Language.ring.Sentence) :
    @Sentence.Realize valLang K V.valStructure φ.toResidue ↔ IsLocalRing.ResidueField V ⊨ φ := by
  let := V.valStructure
  rw [Sentence.Realize, Sentence.Realize, ← Unique.eq_default (Subtype.val ∘ (default : Empty → V)),
    ← Unique.eq_default (IsLocalRing.residue V ∘ (default : Empty → V))]
  exact Formula.realize_toResidue V φ default

omit V in
/-- Elementarily equivalent valued fields have elementarily equivalent residue fields. -/
theorem ElementarilyEquivalent.residueField {K' : Type*} [Field K'] {V : ValuationSubring K}
    {V' : ValuationSubring K'}
    (h : @ElementarilyEquivalent valLang K K' V.valStructure V'.valStructure) :
    IsLocalRing.ResidueField V ≅[Language.ring] IsLocalRing.ResidueField V' := by
  refine elementarilyEquivalent_iff.2 fun φ ↦ ?_
  rw [← Sentence.realize_toResidue V, ← Sentence.realize_toResidue V']
  exact (@elementarilyEquivalent_iff valLang K K' V.valStructure V'.valStructure).1 h _

end FirstOrder.Language
