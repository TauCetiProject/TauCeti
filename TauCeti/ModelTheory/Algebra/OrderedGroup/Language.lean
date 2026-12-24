/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.Group.Basic
public import TauCeti.ModelTheory.Order

/-!
# The language of ordered groups

`TauCeti.orderedGroup` is the language of groups, written multiplicatively, together with a binary
relation symbol `≤`. A type with group operations and an order is a structure in this language
through `TauCeti.orderedGroupStructure`: the group symbols denote the operations and `≤` denotes
the order. This is the language in which ordered abelian groups, and in particular the value
groups of valued fields, are compared up to elementary equivalence.
-/

public section

namespace TauCeti

open FirstOrder FirstOrder.Language

/-- The language of ordered groups, written multiplicatively: the language of groups with a binary
relation symbol `≤`. -/
abbrev orderedGroup : Language := Language.group.sum Language.order

/-- The `orderedGroup`-structure of a type with group operations and an order: the group symbols
denote the operations and the symbol `≤` denotes the order. -/
@[instance_reducible]
def orderedGroupStructure (Γ : Type*) [One Γ] [Inv Γ] [Mul Γ] [LE Γ] : orderedGroup.Structure Γ :=
  @sumStructure Language.group Language.order Γ (Group.structureOfGroup Γ) (orderStructure Γ)

variable {Γ : Type*} [One Γ] [Inv Γ] [Mul Γ] [LE Γ]

/-- Along `LHom.sumInl`, `orderedGroupStructure Γ` expands the usual group structure on `Γ`. -/
theorem orderedGroupStructure_isExpansionOn :
    @LHom.IsExpansionOn Language.group orderedGroup LHom.sumInl Γ
      (Group.structureOfGroup Γ) (orderedGroupStructure Γ) := by
  infer_instance

/-- The group operations in `orderedGroupStructure Γ` are those of `Group.structureOfGroup`. -/
@[simp]
theorem orderedGroupStructure_funMap {n : ℕ} (f : Language.group.Functions n) :
    @Structure.funMap orderedGroup Γ (orderedGroupStructure Γ) n (.inl f) =
      @Structure.funMap Language.group Γ (Group.structureOfGroup Γ) n f := by
  exact Eq.refl _

/-- The symbol `≤` denotes the order of `Γ` in `orderedGroupStructure Γ`. -/
instance orderedStructure_orderedGroupStructure :
    @OrderedStructure orderedGroup Γ _ _ (orderedGroupStructure Γ) :=
  let := Group.structureOfGroup Γ
  let := orderStructure Γ
  orderedStructure_sum

section Realize

attribute [local instance] orderedGroupStructure

variable {α : Type*} (v : α → Γ)

/-- The identity symbol, as a term of the language of ordered groups, denotes `1`. -/
@[simp]
theorem orderedGroup.realize_func_one (ts : Fin 0 → orderedGroup.Term α) :
    (Term.func (.inl Group.oneFunc) ts : orderedGroup.Term α).realize v = 1 := by
  exact (congrFun (orderedGroupStructure_funMap _) _).trans (Group.funMap_one _)

/-- The inverse symbol, applied to a term of the language of ordered groups, denotes the
inverse. -/
@[simp]
theorem orderedGroup.realize_func_inv (ts : Fin 1 → orderedGroup.Term α) :
    (Term.func (.inl Group.invFunc) ts : orderedGroup.Term α).realize v =
      ((ts 0).realize v)⁻¹ := by
  exact (congrFun (orderedGroupStructure_funMap _) _).trans (Group.funMap_inv _)

/-- The multiplication symbol, applied to two terms of the language of ordered groups, denotes the
product. -/
@[simp]
theorem orderedGroup.realize_func_mul (ts : Fin 2 → orderedGroup.Term α) :
    (Term.func (.inl Group.mulFunc) ts : orderedGroup.Term α).realize v =
      (ts 0).realize v * (ts 1).realize v := by
  exact (congrFun (orderedGroupStructure_funMap _) _).trans (Group.funMap_mul _)

end Realize

end TauCeti
