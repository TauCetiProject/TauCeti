/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.DeltaZero

/-!
# The Lévy hierarchy of formulas of set theory

The Lévy hierarchy classifies the formulas of set theory by their unbounded quantifiers. The
`Σ_0` and the `Π_0` formulas are the `Δ₀` formulas, all of whose quantifiers are bounded by
membership. A `Σ_{n+1}` formula is a string of existential quantifiers `∃ x₁ ⋯ ∃ xₗ` in front of a
`Π_n` formula, and a `Π_{n+1}` formula is a string of universal quantifiers in front of a `Σ_n`
formula.

These are conditions on the formula itself, not on its equivalence class in some theory. In this
sense the negation of a `Σ_n` formula need not be `Π_n`, but every formula `φ` has a companion
`FirstOrder.Language.BoundedFormula.pushNot φ`, which holds exactly when `φ` fails, in every
structure, and which is `Π_n` when `φ` is `Σ_n` and `Σ_n` when `φ` is `Π_n`. Every formula is
equivalent, in all nonempty structures, to a formula of the hierarchy, namely its prenex normal
form.

## Main declarations

* `FirstOrder.Language.BoundedFormula.IsLevySigma`,
  `FirstOrder.Language.BoundedFormula.IsLevyPi`: the `Σ_n` and the `Π_n` formulas.
* `FirstOrder.Language.BoundedFormula.IsLevySigma.mono`,
  `FirstOrder.Language.BoundedFormula.IsLevySigma.isLevyPi_of_lt` and their duals: a `Σ_n`
  formula is `Σ_m` for every `m ≥ n` and `Π_m` for every `m > n`.
* `FirstOrder.Language.BoundedFormula.isLevySigma_succ_iff_exists_exs`,
  `FirstOrder.Language.BoundedFormula.isLevyPi_succ_iff_exists_alls`: a formula without bound
  positions is `Σ_{n+1}` exactly when it is a string of existential quantifiers in front of a `Π_n`
  formula, and dually.
* `FirstOrder.Language.BoundedFormula.IsLevySigma.relabel`,
  `FirstOrder.Language.BoundedFormula.IsLevySigma.subst`,
  `FirstOrder.Language.BoundedFormula.IsLevySigma.toFormula` and their duals: the classes are
  closed under changes of the free variables.
* `FirstOrder.Language.BoundedFormula.pushNot`: the negation of a formula, with the negation moved
  inside the unbounded quantifiers in front of it.
* `FirstOrder.Language.BoundedFormula.exists_isLevySigma_toPrenex`: the prenex normal form of every
  formula is `Σ_n` for some `n`.

## References

* Azriel Lévy, *A hierarchy of formulas in set theory*, Memoirs of the American Mathematical
  Society 57 (1965).
* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 13 (the Lévy
  hierarchy).

## Implementation notes

The negation `FirstOrder.Language.BoundedFormula.pushNot` follows
`TauCeti.SecondOrder.BoundedFormula.pushNot`, which plays the same role for the arithmetical
hierarchy of the language of second-order arithmetic.
-/

public section

namespace FirstOrder.Language.BoundedFormula

variable {α β : Type*} {n m k : ℕ}

/-! ### The classes `Σ_n` and `Π_n` -/

mutual

/-- The `Σ_n` formulas of set theory: the `Σ_0` formulas are the `Δ₀` formulas, and a `Σ_{n+1}`
formula is a `Π_n` formula preceded by any number, possibly zero, of existential quantifiers. -/
inductive IsLevySigma : ℕ → ∀ {k : ℕ}, Language.set.BoundedFormula α k → Prop
  | zero {k : ℕ} {φ : Language.set.BoundedFormula α k} (h : φ.IsDeltaZero) : IsLevySigma 0 φ
  | of_pi {n k : ℕ} {φ : Language.set.BoundedFormula α k} (h : IsLevyPi n φ) :
      IsLevySigma (n + 1) φ
  | ex {n k : ℕ} {φ : Language.set.BoundedFormula α (k + 1)} (h : IsLevySigma (n + 1) φ) :
      IsLevySigma (n + 1) φ.ex

/-- The `Π_n` formulas of set theory: the `Π_0` formulas are the `Δ₀` formulas, and a `Π_{n+1}`
formula is a `Σ_n` formula preceded by any number, possibly zero, of universal quantifiers. -/
inductive IsLevyPi : ℕ → ∀ {k : ℕ}, Language.set.BoundedFormula α k → Prop
  | zero {k : ℕ} {φ : Language.set.BoundedFormula α k} (h : φ.IsDeltaZero) : IsLevyPi 0 φ
  | of_sigma {n k : ℕ} {φ : Language.set.BoundedFormula α k} (h : IsLevySigma n φ) :
      IsLevyPi (n + 1) φ
  | all {n k : ℕ} {φ : Language.set.BoundedFormula α (k + 1)} (h : IsLevyPi (n + 1) φ) :
      IsLevyPi (n + 1) φ.all

end

variable {φ : Language.set.BoundedFormula α k}

/-- The `Σ_0` formulas are the `Δ₀` formulas. -/
@[simp]
theorem isLevySigma_zero_iff : φ.IsLevySigma 0 ↔ φ.IsDeltaZero :=
  ⟨fun | .zero h => h, .zero⟩

/-- The `Π_0` formulas are the `Δ₀` formulas. -/
@[simp]
theorem isLevyPi_zero_iff : φ.IsLevyPi 0 ↔ φ.IsDeltaZero :=
  ⟨fun | .zero h => h, .zero⟩

mutual

/-- A `Σ_n` formula is `Σ_{n+1}`. -/
theorem IsLevySigma.succ : ∀ {n k : ℕ} {φ : Language.set.BoundedFormula α k},
    φ.IsLevySigma n → φ.IsLevySigma (n + 1)
  | _, _, _, .zero h => .of_pi (.zero h)
  | _, _, _, .of_pi h => .of_pi h.succ
  | _, _, _, .ex h => h.succ.ex

/-- A `Π_n` formula is `Π_{n+1}`. -/
theorem IsLevyPi.succ : ∀ {n k : ℕ} {φ : Language.set.BoundedFormula α k},
    φ.IsLevyPi n → φ.IsLevyPi (n + 1)
  | _, _, _, .zero h => .of_sigma (.zero h)
  | _, _, _, .of_sigma h => .of_sigma h.succ
  | _, _, _, .all h => h.succ.all

end

/-- A `Σ_n` formula is `Σ_m` for every `m ≥ n`. -/
theorem IsLevySigma.mono (h : φ.IsLevySigma n) (hnm : n ≤ m) : φ.IsLevySigma m := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- A `Π_n` formula is `Π_m` for every `m ≥ n`. -/
theorem IsLevyPi.mono (h : φ.IsLevyPi n) (hnm : n ≤ m) : φ.IsLevyPi m := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- A `Σ_n` formula is `Π_m` for every `m > n`. -/
theorem IsLevySigma.isLevyPi_of_lt (h : φ.IsLevySigma n) (hnm : n < m) : φ.IsLevyPi m :=
  (IsLevyPi.of_sigma h).mono hnm

/-- A `Π_n` formula is `Σ_m` for every `m > n`. -/
theorem IsLevyPi.isLevySigma_of_lt (h : φ.IsLevyPi n) (hnm : n < m) : φ.IsLevySigma m :=
  (IsLevySigma.of_pi h).mono hnm

/-! ### Changes of the free variables -/

mutual

/-- Relabelling the free variables of a `Σ_n` formula, possibly as bound variables, gives a `Σ_n`
formula. -/
theorem IsLevySigma.relabel (g : α → β ⊕ Fin m) :
    ∀ {n k : ℕ} {φ : Language.set.BoundedFormula α k},
      φ.IsLevySigma n → (φ.relabel g).IsLevySigma n
  | _, _, _, .zero h => .zero (h.relabel g)
  | _, _, _, .of_pi h => .of_pi (h.relabel g)
  | _, _, _, .ex h => by
    rw [relabel_ex]
    exact (h.relabel g).ex

/-- Relabelling the free variables of a `Π_n` formula, possibly as bound variables, gives a `Π_n`
formula. -/
theorem IsLevyPi.relabel (g : α → β ⊕ Fin m) :
    ∀ {n k : ℕ} {φ : Language.set.BoundedFormula α k},
      φ.IsLevyPi n → (φ.relabel g).IsLevyPi n
  | _, _, _, .zero h => .zero (h.relabel g)
  | _, _, _, .of_sigma h => .of_sigma (h.relabel g)
  | _, _, _, .all h => by
    rw [relabel_all]
    exact (h.relabel g).all

end

mutual

/-- Substituting terms for the free variables of a `Σ_n` formula gives a `Σ_n` formula. -/
theorem IsLevySigma.subst (f : α → Language.set.Term β) :
    ∀ {n k : ℕ} {φ : Language.set.BoundedFormula α k},
      φ.IsLevySigma n → (φ.subst f).IsLevySigma n
  | _, _, _, .zero h => .zero (h.subst f)
  | _, _, _, .of_pi h => .of_pi (h.subst f)
  | _, _, _, .ex h => (h.subst f).ex

/-- Substituting terms for the free variables of a `Π_n` formula gives a `Π_n` formula. -/
theorem IsLevyPi.subst (f : α → Language.set.Term β) :
    ∀ {n k : ℕ} {φ : Language.set.BoundedFormula α k},
      φ.IsLevyPi n → (φ.subst f).IsLevyPi n
  | _, _, _, .zero h => .zero (h.subst f)
  | _, _, _, .of_sigma h => .of_sigma (h.subst f)
  | _, _, _, .all h => (h.subst f).all

end

mutual

/-- Turning the bound positions of a `Σ_n` formula into free variables gives a `Σ_n` formula. -/
theorem IsLevySigma.toFormula :
    ∀ {n k : ℕ} {φ : Language.set.BoundedFormula α k},
      φ.IsLevySigma n → φ.toFormula.IsLevySigma n
  | _, _, _, .zero h => .zero h.toFormula
  | _, _, _, .of_pi h => .of_pi h.toFormula
  | _, _, _, .ex h => by
    rw [toFormula_ex]
    exact (h.toFormula.relabel _).ex

/-- Turning the bound positions of a `Π_n` formula into free variables gives a `Π_n` formula. -/
theorem IsLevyPi.toFormula :
    ∀ {n k : ℕ} {φ : Language.set.BoundedFormula α k},
      φ.IsLevyPi n → φ.toFormula.IsLevyPi n
  | _, _, _, .zero h => .zero h.toFormula
  | _, _, _, .of_sigma h => .of_sigma h.toFormula
  | _, _, _, .all h => (h.toFormula.relabel _).all

end

/-! ### Strings of quantifiers -/

/-- The `Σ_{n+1}` formulas are closed under strings of existential quantifiers. -/
theorem IsLevySigma.exs : ∀ {k : ℕ} {φ : Language.set.BoundedFormula α k},
    φ.IsLevySigma (n + 1) → φ.exs.IsLevySigma (n + 1)
  | 0, _, h => h
  | _ + 1, _, h => h.ex.exs

/-- The `Π_{n+1}` formulas are closed under strings of universal quantifiers. -/
theorem IsLevyPi.alls : ∀ {k : ℕ} {φ : Language.set.BoundedFormula α k},
    φ.IsLevyPi (n + 1) → φ.alls.IsLevyPi (n + 1)
  | 0, _, h => h
  | _ + 1, _, h => h.all.alls

private theorem IsLevySigma.exists_exs_eq : ∀ {k : ℕ} {φ : Language.set.BoundedFormula α k},
    φ.IsLevySigma (n + 1) →
      ∃ (l : ℕ) (ψ : Language.set.BoundedFormula α l), ψ.IsLevyPi n ∧ φ.exs = ψ.exs
  | _, _, .of_pi h => ⟨_, _, h, rfl⟩
  | _, _, .ex h => h.exists_exs_eq

private theorem IsLevyPi.exists_alls_eq : ∀ {k : ℕ} {φ : Language.set.BoundedFormula α k},
    φ.IsLevyPi (n + 1) →
      ∃ (l : ℕ) (ψ : Language.set.BoundedFormula α l), ψ.IsLevySigma n ∧ φ.alls = ψ.alls
  | _, _, .of_sigma h => ⟨_, _, h, rfl⟩
  | _, _, .all h => h.exists_alls_eq

/-- A formula without bound positions is `Σ_{n+1}` exactly when it is a string of existential
quantifiers in front of a `Π_n` formula. -/
theorem isLevySigma_succ_iff_exists_exs {φ : Language.set.Formula α} :
    IsLevySigma (n + 1) φ ↔
      ∃ (l : ℕ) (ψ : Language.set.BoundedFormula α l), ψ.IsLevyPi n ∧ φ = ψ.exs :=
  ⟨fun h ↦ h.exists_exs_eq, fun ⟨_, _, h, hφ⟩ ↦ hφ ▸ (IsLevySigma.of_pi h).exs⟩

/-- A formula without bound positions is `Π_{n+1}` exactly when it is a string of universal
quantifiers in front of a `Σ_n` formula. -/
theorem isLevyPi_succ_iff_exists_alls {φ : Language.set.Formula α} :
    IsLevyPi (n + 1) φ ↔
      ∃ (l : ℕ) (ψ : Language.set.BoundedFormula α l), ψ.IsLevySigma n ∧ φ = ψ.alls :=
  ⟨fun h ↦ h.exists_alls_eq, fun ⟨_, _, h, hφ⟩ ↦ hφ ▸ (IsLevyPi.of_sigma h).alls⟩

/-! ### Negation -/

open Classical in
/-- The negation of a formula of set theory, with the negation moved inside the string of unbounded
quantifiers in front of it: `¬ ∃ x, ∀ y, φ` becomes `∀ x, ∃ y, ¬ φ`. The negation stops at the first
`Δ₀` subformula or connective that it meets. This is a negation of `φ` in every structure
(`FirstOrder.Language.BoundedFormula.realize_pushNot`), and it exchanges the `Σ_n` and the `Π_n`
formulas. -/
noncomputable def pushNot : ∀ {k : ℕ}, Language.set.BoundedFormula α k →
    Language.set.BoundedFormula α k
  | _, all φ => if φ.all.IsDeltaZero then φ.all.not else φ.pushNot.ex
  | _, imp (all (imp φ falsum)) falsum =>
    if φ.ex.IsDeltaZero then φ.ex.not else φ.pushNot.all
  | _, φ => φ.not

/-- `pushNot (∀ x, φ)` is `¬ ∀ x, φ` when `∀ x, φ` is `Δ₀`, and `∃ x, pushNot φ` otherwise. -/
theorem pushNot_all (φ : Language.set.BoundedFormula α (k + 1)) [Decidable φ.all.IsDeltaZero] :
    φ.all.pushNot = if φ.all.IsDeltaZero then φ.all.not else φ.pushNot.ex := by
  rw [BoundedFormula.pushNot]
  congr

/-- `pushNot (∃ x, φ)` is `¬ ∃ x, φ` when `∃ x, φ` is `Δ₀`, and `∀ x, pushNot φ` otherwise. -/
theorem pushNot_ex (φ : Language.set.BoundedFormula α (k + 1)) [Decidable φ.ex.IsDeltaZero] :
    φ.ex.pushNot = if φ.ex.IsDeltaZero then φ.ex.not else φ.pushNot.all := by
  -- Unfold `∃ x, φ` to the pattern `¬ ∀ x, ¬ φ` of the definition of `pushNot`.
  change (imp (all (imp φ falsum)) falsum).pushNot = _
  rw [BoundedFormula.pushNot]
  congr

/-- On `Δ₀` formulas, `FirstOrder.Language.BoundedFormula.pushNot` is the negation. -/
theorem IsDeltaZero.pushNot_eq (h : φ.IsDeltaZero) : φ.pushNot = φ.not := by
  classical
  fun_cases BoundedFormula.pushNot φ with
  | case1 _ φ => rw [pushNot_all, ite_eq_left h]
  | case2 _ φ h' => exact (h' h).elim
  | case3 _ φ => exact (pushNot_ex φ).trans (ite_eq_left h)
  | case4 _ φ h' => exact (h' h).elim
  | case5 => rw [BoundedFormula.pushNot] <;> assumption

mutual

/-- The negation `FirstOrder.Language.BoundedFormula.pushNot` of a `Σ_n` formula is `Π_n`. -/
theorem IsLevySigma.pushNot :
    ∀ {n k : ℕ} {φ : Language.set.BoundedFormula α k}, φ.IsLevySigma n → φ.pushNot.IsLevyPi n
  | _, _, _, .zero h => .zero (h.pushNot_eq ▸ h.not)
  | _, _, _, .of_pi h => .of_sigma h.pushNot
  | n + 1, _, _, .ex (φ := φ) h => by
    classical
    rw [pushNot_ex]
    split_ifs with h'
    · exact (isLevyPi_zero_iff.2 h'.not).mono (Nat.zero_le _)
    · exact h.pushNot.all

/-- The negation `FirstOrder.Language.BoundedFormula.pushNot` of a `Π_n` formula is `Σ_n`. -/
theorem IsLevyPi.pushNot :
    ∀ {n k : ℕ} {φ : Language.set.BoundedFormula α k}, φ.IsLevyPi n → φ.pushNot.IsLevySigma n
  | _, _, _, .zero h => .zero (h.pushNot_eq ▸ h.not)
  | _, _, _, .of_sigma h => .of_pi h.pushNot
  | n + 1, _, _, .all (φ := φ) h => by
    classical
    rw [pushNot_all]
    split_ifs with h'
    · exact (isLevySigma_zero_iff.2 h'.not).mono (Nat.zero_le _)
    · exact h.pushNot.ex

end

/-- In every structure, `FirstOrder.Language.BoundedFormula.pushNot φ` holds exactly when `φ`
fails. -/
@[simp]
theorem realize_pushNot {M : Type*} [Language.set.Structure M] {v : α → M} {xs : Fin k → M} :
    φ.pushNot.Realize v xs ↔ ¬φ.Realize v xs := by
  classical
  fun_induction BoundedFormula.pushNot φ with
  | case1 => simp
  | case2 _ _ _ ih => simp [ih]
  | case3 => rfl
  | case4 _ φ _ ih =>
    -- The pattern of this case is the definition of `∃ x, φ`.
    change _ ↔ ¬φ.ex.Realize v xs
    simp [ih]
  | case5 => simp

/-! ### Prenex formulas -/

/-- A formula in prenex normal form is `Σ_n` for some `n`. -/
theorem IsPrenex.exists_isLevySigma (h : φ.IsPrenex) : ∃ n, φ.IsLevySigma n := by
  induction h with
  | of_isQF h => exact ⟨0, .zero h.isDeltaZero⟩
  | all _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 2, .of_pi (IsLevyPi.of_sigma h).all⟩
  | ex _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, h.succ.ex⟩

/-- The prenex normal form of a formula, which is equivalent to it in every nonempty structure by
`FirstOrder.Language.BoundedFormula.realize_toPrenex`, is `Σ_n` for some `n`. -/
theorem exists_isLevySigma_toPrenex (φ : Language.set.BoundedFormula α k) :
    ∃ n, φ.toPrenex.IsLevySigma n :=
  φ.toPrenex_isPrenex.exists_isLevySigma

end FirstOrder.Language.BoundedFormula
