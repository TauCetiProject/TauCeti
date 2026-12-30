/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.Group.Basic
public import TauCeti.ModelTheory.Order
public import Mathlib.Algebra.Group.PUnit
import Mathlib.Tactic.FinCases

/-!
# The language of ordered groups

`TauCeti.orderedGroup` is the language of groups, written multiplicatively, together with a binary
relation symbol `≤`. A type with group operations and an order is a structure in this language
through `TauCeti.orderedGroupStructure`: the group symbols denote the operations and `≤` denotes
the order. Conversely, a structure whose symbols are interpreted by the operations and the order is
`TauCeti.orderedGroupStructure` (`TauCeti.orderedGroupStructure_eq`). The trivial group embeds into
every group with a preorder (`TauCeti.orderedGroupPUnitEmbedding`). This is the language in which
ordered abelian groups, and in particular the value groups of valued fields, are compared up to
elementary equivalence.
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

/-- A term headed by a group symbol `f` is evaluated in `orderedGroupStructure Γ` by applying the
group operation `f` to the values of its arguments. -/
@[simp]
theorem orderedGroupStructure_realize_func {α : Type*} {n : ℕ} (f : Language.group.Functions n)
    (ts : Fin n → orderedGroup.Term α) (v : α → Γ) :
    @Term.realize orderedGroup Γ (orderedGroupStructure Γ) α v (.func (.inl f) ts) =
      @Structure.funMap Language.group Γ (Group.structureOfGroup Γ) n f fun i =>
        @Term.realize orderedGroup Γ (orderedGroupStructure Γ) α v (ts i) :=
  let := orderedGroupStructure Γ
  (Term.realize_func v _ ts).trans (congrFun (orderedGroupStructure_funMap f) _)

/-- The symbol `≤` denotes the order of `Γ` in `orderedGroupStructure Γ`. -/
instance orderedStructure_orderedGroupStructure :
    @OrderedStructure orderedGroup Γ _ _ (orderedGroupStructure Γ) :=
  let := Group.structureOfGroup Γ
  let := orderStructure Γ
  orderedStructure_sum

/-- An `orderedGroup`-structure is `orderedGroupStructure Γ` as soon as the operations and the order
of `Γ` are the interpretations of its symbols. -/
theorem orderedGroupStructure_eq [S : orderedGroup.Structure Γ]
    (one : (1 : Γ) = Structure.funMap (L := orderedGroup) (Sum.inl Group.oneFunc) ![])
    (inv : ∀ x : Γ, x⁻¹ = Structure.funMap (L := orderedGroup) (Sum.inl Group.invFunc) ![x])
    (mul : ∀ x y : Γ,
      x * y = Structure.funMap (L := orderedGroup) (Sum.inl Group.mulFunc) ![x, y])
    (le : ∀ x y : Γ, x ≤ y ↔ Structure.RelMap (leSymb : orderedGroup.Relations 2) ![x, y]) :
    orderedGroupStructure Γ = S := by
  apply Language.Structure.ext
  · funext n f xs
    rcases f with f | f
    · -- `LHom.reduct` interprets each group symbol as its image under `LHom.sumInl`, by definition.
      rw [orderedGroupStructure_funMap]
      exact congrArg (fun T : Language.group.Structure Γ => T.funMap f xs)
        (Group.structureOfGroup_eq (S := (LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ)
          one inv mul)
    · exact isEmptyElim f
  · funext n r xs
    rcases r with r | r
    · exact isEmptyElim r
    · cases r
      refine propext ((relMap_leSymb xs).trans ((le _ _).trans (iff_of_eq (congrArg _ ?_))))
      exact funext fun i => by fin_cases i <;> rfl

section PUnit

attribute [local instance] Group.structureOfGroup orderedGroupStructure

universe v

/-- The trivial group embeds into every group with a preorder, in the language of ordered groups. -/
def orderedGroupPUnitEmbedding (Γ : Type*) [Group Γ] [Preorder Γ] :
    PUnit.{v + 1} ↪[orderedGroup] Γ where
  toFun _ := 1
  inj' := Function.injective_of_subsingleton _
  map_fun' {n} f xs := by
    rcases f with f | f
    · rw [orderedGroupStructure_funMap]
      cases f <;> simp
    · exact isEmptyElim f
  map_rel' {n} r xs := by
    rcases r with r | r
    · exact isEmptyElim r
    · cases r
      exact iff_of_true ((relMap_leSymb _).2 le_rfl) ((relMap_leSymb _).2 le_rfl)

/-- The embedding of the trivial group sends its element to the identity. -/
@[simp]
theorem orderedGroupPUnitEmbedding_apply (Γ : Type*) [Group Γ] [Preorder Γ] (x : PUnit.{v + 1}) :
    orderedGroupPUnitEmbedding Γ x = 1 :=
  (rfl)

end PUnit

end TauCeti
