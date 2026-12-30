/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Syntax

/-!
# The first-order language of set theory

The language of pure set theory has no function symbols and a single binary relation symbol,
membership; equality is the logical equality of first-order logic. Formulas of set theory are
Mathlib's bounded formulas `FirstOrder.Language.BoundedFormula` over this language, so relabelling,
lifting and substitution of variables come from Mathlib's syntax.

## Main declarations

* `FirstOrder.Language.set`: the language of set theory.
* `FirstOrder.Language.mem`: its membership symbol.
* `FirstOrder.Language.card_set_le_aleph0`: the language of set theory has countably many symbols.
-/

@[expose] public section

namespace FirstOrder

namespace Language

/-- The relation symbols of the language of set theory: a single binary relation, membership. -/
inductive setRel : ℕ → Type
  | mem : setRel 2
  deriving DecidableEq

/-- The language of set theory: no function symbols and a single binary relation symbol,
membership. -/
protected def set : Language := ⟨fun _ ↦ Empty, setRel⟩
  deriving IsRelational

/-- The membership symbol of the language of set theory. -/
abbrev mem : Language.set.Relations 2 := .mem

namespace set

/-- The language of set theory has no function symbols. -/
instance instIsEmptyFunctions {n : ℕ} : IsEmpty (Language.set.Functions n) :=
  inferInstanceAs (IsEmpty Empty)

instance instSubsingletonRelations {n : ℕ} : Subsingleton (Language.set.Relations n) :=
  ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩

end set

/-- The language of set theory has countably many symbols. -/
theorem card_set_le_aleph0 : Language.set.card ≤ Cardinal.aleph0 :=
  Cardinal.mk_le_aleph0

end Language

end FirstOrder
