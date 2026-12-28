/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.OrderedGroup.Language
public import TauCeti.ModelTheory.Algebra.ValuedField.Language
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Interpreting the value group in a valued field

Let `K` be a field with a valuation subring `V`, viewed as a `valLang`-structure through
`ValuationSubring.valStructure`, and let `Γ = V.ValueGroupˣ` be its value group, an ordered abelian
group written multiplicatively with `|x| ≤ 1` on `V`. The value group is interpretable in `K`
without parameters: its elements are represented by the nonzero elements of `K`, and `|x| ≤ |y|`
exactly when `y` divides `x` in the sense of `V`.

This file makes the interpretation explicit. For a formula `φ` in the language of ordered groups,
`φ.toValueGroup` is the `valLang`-formula obtained by relativizing every quantifier to `x ≠ 0`,
replacing every inequality `s ≤ t` by `t ∣ s`, and every equation `s = t` by `t ∣ s ∧ s ∣ t`. The
language of fields used here has no symbol for the inverse, so a term `t` of the language of groups
is first written as a fraction of two ring terms, and denominators are cleared in `t ∣ s`
(`FirstOrder.Language.Term.valueLE`). The formula is defined by recursion on `φ`, uniformly in the
valued field.

## Main results

* `FirstOrder.Language.BoundedFormula.realize_toValueGroup`: for nonzero elements of `K`,
  `φ.toValueGroup` holds in `K` exactly when `φ` holds in `Γ` at their values.
* `FirstOrder.Language.Sentence.realize_toValueGroup`: a sentence `φ` in the language of ordered
  groups holds in `Γ` exactly when the `valLang`-sentence `φ.toValueGroup` holds in `K`.
* `FirstOrder.Language.ElementarilyEquivalent.valueGroup`: elementarily equivalent valued fields
  have elementarily equivalent value groups.

The companion interpretation of the residue field is `FirstOrder.Language.BoundedFormula.toResidue`.
Together they give the direction of the Ax–Kochen–Ershov principle that holds for every valued
field: its theory determines the theories of the residue field and of the value group.

## References

* L. van den Dries, *Lectures on the model theory of valued fields*, in *Model Theory in Algebra,
  Analysis and Arithmetic*, Lecture Notes in Math. 2111, Springer, 2014. The language `L_val`
  is its Definition 3.26.
-/

public section

open FirstOrder FirstOrder.Language TauCeti

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing orderedGroupStructure

namespace FirstOrder.Language

variable {α β : Type*} {n : ℕ} {K : Type*} [Field K] (V : ValuationSubring K)

namespace Term

/-- A term of the language of ordered groups as a fraction of ring terms: the pair of a numerator
and a denominator. At nonzero elements of a field, their quotient is the value of the term in the
multiplicative group. -/
private def toFraction : orderedGroup.Term β → Language.ring.Term β × Language.ring.Term β
  | var x => (var x, 1)
  | func (.inl .one) _ => (1, 1)
  | func (.inl .inv) ts => (ts 0).toFraction.swap
  | func (.inl .mul) ts =>
    ((ts 0).toFraction.1 * (ts 1).toFraction.1, (ts 0).toFraction.2 * (ts 1).toFraction.2)
  | func (.inr f) _ => isEmptyElim f

/-- At nonzero elements of `K`, the denominator of `t.toFraction` is nonzero, and the value of the
numerator is the realization of `t` in the value group times the value of the denominator. -/
private theorem realize_toFraction (t : orderedGroup.Term β) (w : β → Kˣ) :
    t.toFraction.2.realize (Units.val ∘ w) ≠ 0 ∧
      V.valuation (t.toFraction.1.realize (Units.val ∘ w)) =
        (t.realize (Units.map (V.valuation : K →* V.ValueGroup) ∘ w) : V.ValueGroupˣ) *
          V.valuation (t.toFraction.2.realize (Units.val ∘ w)) := by
  induction t with
  | var x => simp [toFraction]
  | func f ts ih =>
    rcases f with f | f
    · -- `simp` cannot apply `Term.realize_func` to the symbol `.inl f` of a sum of languages.
      have hf := (Term.realize_func (Units.map (V.valuation : K →* V.ValueGroup) ∘ w)
        (.inl f : orderedGroup.Functions _) ts).trans
          (congrFun (orderedGroupStructure_funMap f) _)
      cases f with
      | one => simp [toFraction, hf]
      | inv =>
        obtain ⟨h₀, h⟩ := ih 0
        have h₁ : (ts 0).toFraction.1.realize (Units.val ∘ w) ≠ 0 := by
          rw [← V.valuation.ne_zero_iff, h]
          simpa using h₀
        simp [toFraction, hf, h, h₁]
      | mul =>
        obtain ⟨h₀, h⟩ := ih 0
        obtain ⟨h₀', h'⟩ := ih 1
        simp [toFraction, hf, h, h', h₀, h₀', mul_mul_mul_comm]
    · exact isEmptyElim f

/-- The `valLang`-formula expressing `|s| ≤ |t|` for two terms `s`, `t` of the language of ordered
groups: `t` divides `s`, with denominators cleared. -/
def valueLE (s t : orderedGroup.Term (α ⊕ Fin n)) : valLang.BoundedFormula α n :=
  valDvd.boundedFormula₂ (LHom.sumInl.onTerm (t.toFraction.1 * s.toFraction.2))
    (LHom.sumInl.onTerm (s.toFraction.1 * t.toFraction.2))

/-- At nonzero elements of `K`, the formula `s.valueLE t` holds exactly when `s ≤ t` holds in the
value group at their values. -/
@[simp]
theorem realize_valueLE (s t : orderedGroup.Term (α ⊕ Fin n)) (v : α → Kˣ) (xs : Fin n → Kˣ) :
    @BoundedFormula.Realize valLang K V.valStructure α n (s.valueLE t) (Units.val ∘ v)
        (Units.val ∘ xs) ↔
      s.realize (Units.map (V.valuation : K →* V.ValueGroup) ∘ Sum.elim v xs) ≤
        t.realize (Units.map (V.valuation : K →* V.ValueGroup) ∘ Sum.elim v xs) := by
  let := V.valStructure
  have := V.valStructure_isExpansionOn
  obtain ⟨hs₀, hs⟩ := realize_toFraction V s (Sum.elim v xs)
  obtain ⟨ht₀, ht⟩ := realize_toFraction V t (Sum.elim v xs)
  rw [valueLE, BoundedFormula.realize_rel₂, LHom.realize_onTerm, LHom.realize_onTerm,
    ← Sum.comp_elim, V.valStructure_relMap_valDvd_iff_valuation_le]
  -- The common factor of the two sides is the product of the values of the denominators.
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Ring.realize_mul, Ring.realize_mul, map_mul, map_mul, hs, ht, mul_assoc, mul_assoc,
    mul_comm (V.valuation (t.toFraction.2.realize _)),
    mul_le_mul_iff_left₀ (by simp [pos_iff_ne_zero, hs₀, ht₀]), Units.val_le_val]

end Term

namespace BoundedFormula

/-- The interpretation of a formula of the language of ordered groups in the value group of a
valued field. Quantifiers are relativized to the nonzero elements, an inequality `s ≤ t` becomes
the divisibility `t ∣ s`, and an equation `s = t` the two divisibilities `t ∣ s` and `s ∣ t`. -/
def toValueGroup : ∀ {n}, orderedGroup.BoundedFormula α n → valLang.BoundedFormula α n
  | _, falsum => falsum
  | _, equal s t => s.valueLE t ⊓ t.valueLE s
  | _, rel (.inl R) _ => isEmptyElim R
  | _, rel (.inr .le) ts => (ts 0).valueLE (ts 1)
  | _, imp φ ψ => φ.toValueGroup.imp ψ.toValueGroup
  | n, all φ => ∀' (∼((var (Sum.inr (Fin.last n))).bdEqual (LHom.sumInl.onTerm 0)) ⟹
      φ.toValueGroup)

/-- `toValueGroup` sends `⊥` to `⊥`. -/
@[simp]
theorem toValueGroup_falsum : (falsum : orderedGroup.BoundedFormula α n).toValueGroup = falsum := by
  rw [toValueGroup]

/-- `toValueGroup` sends an equation `s = t` to the two inequalities `|s| ≤ |t|` and
`|t| ≤ |s|`. -/
@[simp]
theorem toValueGroup_equal (s t : orderedGroup.Term (α ⊕ Fin n)) :
    (equal s t).toValueGroup = s.valueLE t ⊓ t.valueLE s := by
  rw [toValueGroup]

/-- `toValueGroup` sends an inequality `s ≤ t` to `|s| ≤ |t|`. -/
@[simp]
theorem toValueGroup_rel_le (ts : Fin 2 → orderedGroup.Term (α ⊕ Fin n)) :
    ((leSymb : orderedGroup.Relations 2).boundedFormula ts).toValueGroup =
      (ts 0).valueLE (ts 1) := by
  exact toValueGroup.eq_def _ (leSymb.boundedFormula ts)

/-- `toValueGroup` commutes with implication. -/
@[simp]
theorem toValueGroup_imp (φ ψ : orderedGroup.BoundedFormula α n) :
    (φ.imp ψ).toValueGroup = φ.toValueGroup.imp ψ.toValueGroup := by
  rw [toValueGroup]

/-- `toValueGroup` relativizes a universal quantifier to the nonzero elements. -/
@[simp]
theorem toValueGroup_all (φ : orderedGroup.BoundedFormula α (n + 1)) :
    φ.all.toValueGroup = ∀' (∼((var (Sum.inr (Fin.last n))).bdEqual (LHom.sumInl.onTerm 0)) ⟹
      φ.toValueGroup) := by
  rw [toValueGroup]

/-- The relativizing guard of `toValueGroup`: it says that the new variable is nonzero. -/
private theorem realize_ne_zero_snoc_last (w : α → K) (ys : Fin n → K) (x : K) :
    @BoundedFormula.Realize valLang K V.valStructure α (n + 1)
        (∼((var (Sum.inr (Fin.last n))).bdEqual (LHom.sumInl.onTerm 0))) w (Fin.snoc ys x) ↔
      x ≠ 0 := by
  let := V.valStructure
  have := V.valStructure_isExpansionOn
  rw [realize_not, realize_bdEqual, LHom.realize_onTerm, Ring.realize_zero, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last]

/-- The case of an inequality in `realize_toValueGroup`. -/
private theorem realize_toValueGroup_rel_le (ts : Fin 2 → orderedGroup.Term (α ⊕ Fin n))
    (v : α → Kˣ) (xs : Fin n → Kˣ) :
    @BoundedFormula.Realize valLang K V.valStructure α n
        ((leSymb : orderedGroup.Relations 2).boundedFormula ts).toValueGroup (Units.val ∘ v)
        (Units.val ∘ xs) ↔
      ((leSymb : orderedGroup.Relations 2).boundedFormula ts).Realize
        (Units.map (V.valuation : K →* V.ValueGroup) ∘ v)
        (Units.map (V.valuation : K →* V.ValueGroup) ∘ xs) := by
  rw [toValueGroup_rel_le, Term.realize_valueLE, realize_rel, relMap_leSymb, Sum.comp_elim]

/-- **The value group is interpretable.** For nonzero elements of `K`, the `valLang`-formula
`φ.toValueGroup` holds in the valued field `K` exactly when the formula `φ` of the language of
ordered groups holds in the value group at their values. -/
@[simp]
theorem realize_toValueGroup (φ : orderedGroup.BoundedFormula α n) (v : α → Kˣ)
    (xs : Fin n → Kˣ) :
    @BoundedFormula.Realize valLang K V.valStructure α n φ.toValueGroup (Units.val ∘ v)
        (Units.val ∘ xs) ↔
      φ.Realize (Units.map (V.valuation : K →* V.ValueGroup) ∘ v)
        (Units.map (V.valuation : K →* V.ValueGroup) ∘ xs) := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t =>
    let := V.valStructure
    rw [toValueGroup_equal, realize_inf, Term.realize_valueLE, Term.realize_valueLE,
      ← le_antisymm_iff, Sum.comp_elim]
    exact Iff.rfl
  | rel R ts =>
    rcases R with R | R
    · exact isEmptyElim R
    · cases R
      exact realize_toValueGroup_rel_le V ts v xs
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ xs) (ihψ xs)
  | all φ ih =>
    -- Quantifying over the nonzero elements of `K` is quantifying over `Kˣ`, and every element of
    -- the value group is the value of a nonzero element.
    let := V.valStructure
    rw [toValueGroup_all, realize_all, realize_all]
    simp only [realize_imp, realize_ne_zero_snoc_last]
    refine ⟨fun h ↦ V.unitsMap_valuation_surjective.forall.2 fun x ↦ ?_, fun h x hx ↦ ?_⟩
    · rw [← Fin.comp_snoc, ← ih, Fin.comp_snoc]
      exact h x x.ne_zero
    · lift x to Kˣ using hx.isUnit
      rw [← Fin.comp_snoc, ih, Fin.comp_snoc]
      exact h _

end BoundedFormula

/-- For nonzero elements of `K`, the `valLang`-formula `φ.toValueGroup` holds in the valued field
`K` exactly when the formula `φ` of the language of ordered groups holds in the value group at their
values. -/
@[simp]
theorem Formula.realize_toValueGroup (φ : orderedGroup.Formula α) (v : α → Kˣ) :
    @Formula.Realize valLang K V.valStructure α φ.toValueGroup (Units.val ∘ v) ↔
      φ.Realize (Units.map (V.valuation : K →* V.ValueGroup) ∘ v) := by
  let := V.valStructure
  rw [Formula.Realize, Formula.Realize, ← Unique.eq_default (Units.val ∘ (default : Fin 0 → Kˣ)),
    ← Unique.eq_default
      (Units.map (V.valuation : K →* V.ValueGroup) ∘ (default : Fin 0 → Kˣ))]
  exact BoundedFormula.realize_toValueGroup V φ v default

/-- **The value group is interpretable.** A sentence `φ` of the language of ordered groups holds in
the value group of a valued field `K` exactly when the `valLang`-sentence `φ.toValueGroup` holds in
`K`. -/
@[simp]
theorem Sentence.realize_toValueGroup (φ : orderedGroup.Sentence) :
    @Sentence.Realize valLang K V.valStructure φ.toValueGroup ↔ V.ValueGroupˣ ⊨ φ := by
  let := V.valStructure
  rw [Sentence.Realize, Sentence.Realize, ← Unique.eq_default (Units.val ∘ (default : Empty → Kˣ)),
    ← Unique.eq_default
      (Units.map (V.valuation : K →* V.ValueGroup) ∘ (default : Empty → Kˣ))]
  exact Formula.realize_toValueGroup V φ default

/-- Elementarily equivalent valued fields have elementarily equivalent value groups. -/
theorem ElementarilyEquivalent.valueGroup {K' : Type*} [Field K'] {V : ValuationSubring K}
    {V' : ValuationSubring K'}
    (h : @ElementarilyEquivalent valLang K K' V.valStructure V'.valStructure) :
    V.ValueGroupˣ ≅[orderedGroup] V'.ValueGroupˣ := by
  refine elementarilyEquivalent_iff.2 fun φ ↦ ?_
  rw [← Sentence.realize_toValueGroup V, ← Sentence.realize_toValueGroup V']
  exact (@elementarilyEquivalent_iff valLang K K' V.valStructure V'.valStructure).1 h _

end FirstOrder.Language
