/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Complexity

/-!
# Quantifier elimination

Using Mathlib's `BoundedFormula.IsQF` and `Theory.Iff`, we define
`Theory.IsQFEquivalent` and `Theory.HasQuantifierElimination`.
The criterion `Theory.hasQuantifierElimination_iff_finite_isQFEquivalent` reduces quantifier
elimination to formulas over finite types of free variables. The defining equivalences
`isQFEquivalent_iff` and `hasQuantifierElimination_iff` expose the representative API.
-/

public section

universe w u v

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}}

/-- A bounded formula is `IsQFEquivalent` over `T` if it is equivalent in every model of `T`
to a quantifier-free bounded formula with the same variable types. -/
def IsQFEquivalent (T : L.Theory) {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) : Prop :=
  ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ ⇔[T] ψ)

/-- A bounded formula has `IsQFEquivalent` exactly when it has a quantifier-free
representative modulo the theory. This is not a simp lemma so that simplification
keeps `IsQFEquivalent` in its abstract form. -/
theorem isQFEquivalent_iff (T : L.Theory) {α : Type w} {n : ℕ}
    (φ : L.BoundedFormula α n) :
    T.IsQFEquivalent φ ↔ ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ ⇔[T] ψ) :=
  Iff.rfl

/-- An equivalent quantifier-free bounded formula witnesses `IsQFEquivalent`. -/
theorem IsQFEquivalent.of_isQF {T : L.Theory} {α : Type w} {n : ℕ}
    {φ ψ : L.BoundedFormula α n} (hQF : ψ.IsQF) (hEquiv : φ ⇔[T] ψ) :
    T.IsQFEquivalent φ :=
  (isQFEquivalent_iff T φ).2 ⟨ψ, hQF, hEquiv⟩

/-- A bounded formula satisfying `IsQFEquivalent` admits a quantifier-free representative. -/
theorem IsQFEquivalent.exists_representative {T : L.Theory} {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : T.IsQFEquivalent φ) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ ⇔[T] ψ) :=
  (isQFEquivalent_iff T φ).1 h

/-- A theory has `HasQuantifierElimination` if every formula is equivalent over it to a
quantifier-free formula. -/
def HasQuantifierElimination (T : L.Theory) : Prop :=
  ∀ {α : Type w} (φ : L.Formula α), T.IsQFEquivalent φ

/-- A theory has `HasQuantifierElimination` exactly when each formula has a
quantifier-free representative modulo the theory. This is not a simp lemma so that
simplification keeps `HasQuantifierElimination` in its abstract form. -/
theorem hasQuantifierElimination_iff (T : L.Theory) :
    HasQuantifierElimination.{w} T ↔ ∀ {α : Type w} (φ : L.Formula α), T.IsQFEquivalent φ :=
  Iff.rfl

/-- Specializing `HasQuantifierElimination` gives `IsQFEquivalent` for any formula. -/
theorem HasQuantifierElimination.isQFEquivalent {T : L.Theory}
    (h : HasQuantifierElimination.{w} T) {α : Type w} (φ : L.Formula α) :
    T.IsQFEquivalent φ :=
  (hasQuantifierElimination_iff T).1 h φ

/-- To prove `HasQuantifierElimination`, it suffices to eliminate quantifiers from formulas
whose free-variable type is finite. -/
theorem hasQuantifierElimination_iff_finite_isQFEquivalent (T : L.Theory) :
    HasQuantifierElimination.{w} T ↔
      ∀ {α : Type w} [Finite α] (φ : L.Formula α), T.IsQFEquivalent φ := by
  constructor
  · intro h α _ φ
    exact h.isQFEquivalent φ
  · intro hFinite
    refine (hasQuantifierElimination_iff T).2 ?_
    intro α φ
    classical
    let φ' : L.Formula φ.freeVarFinset := φ.restrictFreeVar id
    obtain ⟨ψ, hψ, hEquiv⟩ := (hFinite φ').exists_representative
    let incl : (↑φ.freeVarFinset : Type w) → α := Subtype.val
    have hQF : (Formula.relabel incl ψ).IsQF := hψ.relabel (Sum.inl ∘ incl)
    refine IsQFEquivalent.of_isQF hQF ?_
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
