/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Syntax
import Mathlib.Data.Fin.Tuple.Reflection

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
* `FirstOrder.Language.set.relMap_mem_iff_vec`: membership on a binary tuple agrees with
  membership on its expanded pair.
* `FirstOrder.Language.set.relMap_mem_map_iff`: strong homomorphisms preserve and reflect
  membership on pairs.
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

instance instSubsingletonRelations {n : ℕ} : Subsingleton (Language.set.Relations n) :=
  ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩

/-- Membership on a binary tuple `v` in a structure for the language of set theory agrees with
membership on `![v 0, v 1]`. -/
theorem relMap_mem_iff_vec {X : Type*} [Language.set.Structure X] (v : Fin 2 → X) :
    Structure.RelMap mem v ↔ Structure.RelMap mem ![v 0, v 1] :=
  (congrArg (Structure.RelMap mem) (FinVec.etaExpand_eq v).symm).to_iff

/-- A strong homomorphism of structures for the language of set theory preserves and reflects
membership on pairs. -/
@[simp]
theorem relMap_mem_map_iff {X Y F : Type*} [Language.set.Structure X] [Language.set.Structure Y]
    [FunLike F X Y] [StrongHomClass Language.set F X Y] (g : F) (a b : X) :
    Structure.RelMap mem ![g a, g b] ↔ Structure.RelMap mem ![a, b] := by
  have h : ⇑g ∘ ![a, b] = ![g a, g b] := (FinVec.map_eq g ![a, b]).symm
  rw [← h]
  exact StrongHomClass.map_rel g mem ![a, b]

end set

/-- The language of set theory has countably many symbols. -/
theorem card_set_le_aleph0 : Language.set.card ≤ Cardinal.aleph0 :=
  Cardinal.mk_le_aleph0

end Language

end FirstOrder
