/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Functor

/-!
# Transport of a strict double category along cell equivalences

Replacing the cells on each fixed boundary by equivalent types transports identities,
both pastings, and all strict double-category laws. The resulting double category is
strictly double isomorphic to the original, with identity maps on objects and edges.
This allows a change of square coordinates, such as taking mates, without reproving
interchange in the new coordinates.
-/

public section

universe s t u h v

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

namespace DoubleCategoryStruct

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : DoubleCategoryStruct.{s} O H V)
  {C : {a b c d : O} → Edge H a b → Edge H c d → Edge V a c → Edge V b d → Type t}
  (e : ∀ {a b c d : O} {p : Edge H a b} {q : Edge H c d} {l : Edge V a c}
    {r : Edge V b d}, D.Cell p q l r ≃ C p q l r)

/-- Replace each cell type by an equivalent type, conjugating the two pastings by the
equivalences. The body is exposed so that the replacement cell indices compute. -/
@[expose, simps]
def transport : DoubleCategoryStruct O H V where
  Cell := C
  hId f := e (D.hId f)
  vId f := e (D.vId f)
  hComp α β := e (D.hComp (e.symm α) (e.symm β))
  vComp α β := e (D.vComp (e.symm α) (e.symm β))

/-- A boundary-indexed equivalence commutes with equality transport of cells. -/
@[simp]
theorem transport_cast {a b c d : O} {p p' : Edge H a b} {q q' : Edge H c d}
    {l l' : Edge V a c} {r r' : Edge V b d}
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r') (α : D.Cell p q l r) :
    e (α.cast hp hq hl hr) =
      Cell.cast (D := D.transport e) hp hq hl hr (e α) := by
  subst hp hq hl hr
  rfl

end DoubleCategoryStruct

namespace StrictDoubleCategory

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)
  {C : {a b c d : O} → Edge H a b → Edge H c d → Edge V a c → Edge V b d → Type t}
  (e : ∀ {a b c d : O} {p : Edge H a b} {q : Edge H c d} {l : Edge V a c}
    {r : Edge V b d}, D.Cell p q l r ≃ C p q l r)

/-- Transport a strict double category along equivalences on each fixed boundary.
Every law follows from the corresponding original law, with the same boundary transports. -/
@[expose, simps! Cell hId vId hComp vComp]
def transport : StrictDoubleCategory O H V where
  toDoubleCategoryStruct := D.toDoubleCategoryStruct.transport e
  hId_hComp α := by
    obtain ⟨α, rfl⟩ := e.surjective α
    simp only [DoubleCategoryStruct.transport, Equiv.symm_apply_apply, D.hId_hComp]
    exact D.toDoubleCategoryStruct.transport_cast e _ _ _ _ _
  hComp_hId α := by
    obtain ⟨α, rfl⟩ := e.surjective α
    simp only [DoubleCategoryStruct.transport, Equiv.symm_apply_apply, D.hComp_hId]
    exact D.toDoubleCategoryStruct.transport_cast e _ _ _ _ _
  vId_vComp α := by
    obtain ⟨α, rfl⟩ := e.surjective α
    simp only [DoubleCategoryStruct.transport, Equiv.symm_apply_apply, D.vId_vComp]
    exact D.toDoubleCategoryStruct.transport_cast e _ _ _ _ _
  vComp_vId α := by
    obtain ⟨α, rfl⟩ := e.surjective α
    simp only [DoubleCategoryStruct.transport, Equiv.symm_apply_apply, D.vComp_vId]
    exact D.toDoubleCategoryStruct.transport_cast e _ _ _ _ _
  hComp_assoc α β γ := by
    obtain ⟨α, rfl⟩ := e.surjective α
    obtain ⟨β, rfl⟩ := e.surjective β
    obtain ⟨γ, rfl⟩ := e.surjective γ
    simp only [DoubleCategoryStruct.transport, Equiv.symm_apply_apply, D.hComp_assoc]
    exact D.toDoubleCategoryStruct.transport_cast e _ _ _ _ _
  vComp_assoc α β γ := by
    obtain ⟨α, rfl⟩ := e.surjective α
    obtain ⟨β, rfl⟩ := e.surjective β
    obtain ⟨γ, rfl⟩ := e.surjective γ
    simp only [DoubleCategoryStruct.transport, Equiv.symm_apply_apply, D.vComp_assoc]
    exact D.toDoubleCategoryStruct.transport_cast e _ _ _ _ _
  interchange α β γ δ := by
    simp [DoubleCategoryStruct.transport, D.interchange]
  hId_comp f g := by simp [DoubleCategoryStruct.transport, D.hId_comp]
  vId_comp f g := by simp [DoubleCategoryStruct.transport, D.vId_comp]
  hId_id a := by simp [DoubleCategoryStruct.transport, D.hId_id]

/-- The canonical double isomorphism from a strict double category to its transported
cell coordinates. Both inverse laws are equalities of strict double functors. -/
@[expose, simps! -isSimp]
def transportIso : StrictDoubleIso D (D.transport e) :=
  StrictDoubleIso.ofCellEquiv e (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun α β ↦ by
      dsimp only [transport, DoubleCategoryStruct.transport]
      exact congrArg e (congrArg₂ D.hComp (e.symm_apply_apply α).symm
        (e.symm_apply_apply β).symm))
    (fun α β ↦ by
      dsimp only [transport, DoubleCategoryStruct.transport]
      exact congrArg e (congrArg₂ D.vComp (e.symm_apply_apply α).symm
        (e.symm_apply_apply β).symm))

end StrictDoubleCategory

end TauCeti
