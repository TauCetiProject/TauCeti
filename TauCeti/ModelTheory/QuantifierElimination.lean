/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Equivalence

/-!
# Quantifier elimination

Using Mathlib's `BoundedFormula.IsQF` and `Theory.Iff`, we define
`Theory.IsQFEquivalent` and `Theory.HasQuantifierElimination`.
The criterion `Theory.hasQuantifierElimination_iff_finite_isQFEquivalent` reduces quantifier
elimination to formulas over finite types of free variables.
-/

public section

universe w u v

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}}

/-- A bounded formula is `IsQFEquivalent` over `T` if it is equivalent in every model of `T`
to a quantifier-free bounded formula with the same variable types. -/
def IsQFEquivalent (T : L.Theory) {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) : Prop :=
  ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ ⇔[T] ψ)

/-- A theory has `HasQuantifierElimination` if every formula is equivalent over it to a
quantifier-free formula. -/
def HasQuantifierElimination (T : L.Theory) : Prop :=
  ∀ {α : Type w} (φ : L.Formula α), T.IsQFEquivalent φ

/-- To prove `HasQuantifierElimination`, it suffices to eliminate quantifiers from formulas
whose free-variable type is finite. -/
theorem hasQuantifierElimination_iff_finite_isQFEquivalent (T : L.Theory) :
    HasQuantifierElimination.{w} T ↔
      ∀ {α : Type w} [Finite α] (φ : L.Formula α), T.IsQFEquivalent φ := by
  constructor
  · intro h α _ φ
    exact h φ
  · intro hFinite α φ
    classical
    let φ' : L.Formula φ.freeVarFinset := φ.restrictFreeVar id
    obtain ⟨ψ, hψ, hEquiv⟩ := hFinite φ'
    let incl : (↑φ.freeVarFinset : Type w) → α := Subtype.val
    have hQF : (Formula.relabel incl ψ).IsQF := hψ.relabel (Sum.inl ∘ incl)
    refine ⟨Formula.relabel incl ψ, hQF, ?_⟩
    intro M v xs
    have hRestrict : φ'.Realize (v ∘ incl) ↔ φ.Realize v :=
      BoundedFormula.realize_restrictFreeVar v (fun _ => rfl)
    have hRelabel : (Formula.relabel incl ψ).Realize v ↔ Formula.Realize ψ (v ∘ incl) :=
      Formula.realize_relabel
    have hRealize : φ.Realize v ↔ (Formula.relabel incl ψ).Realize v :=
      hRestrict.symm.trans (hEquiv.realize_iff.trans hRelabel.symm)
    rw [Subsingleton.elim xs (Fin.elim0 : Fin 0 → M)]
    exact Formula.realize_iff.mpr hRealize

end FirstOrder.Language.Theory
