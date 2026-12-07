/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import TauCeti.CategoryTheory.FiberedCategory.HomLift

/-!
# Based categories and functors

Supplements to Mathlib's `BasedCategory` and `BasedFunctor` API, including the opposite
construction sending a based category over `𝒮` to a based category over `𝒮ᵒᵖ` together with its
action on based functors and based natural transformations.

## Main declarations

* `CategoryTheory.BasedFunctor.toFunctor_injective`: a based functor is determined by its
  underlying functor.
* `CategoryTheory.BasedCategory.op`: the opposite of a based category over `𝒮`, viewed as a
  based category over `𝒮ᵒᵖ`.
* `CategoryTheory.BasedFunctor.op`: the opposite of a based functor `𝒳 ⥤ᵇ 𝒴` as a based
  functor `𝒳.op ⥤ᵇ 𝒴.op`.
* `CategoryTheory.BasedNatTrans.op`: the opposite of a based natural transformation `F ⟶ G`
  as a based natural transformation `G.op ⟶ F.op`.
-/

public section

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace CategoryTheory.BasedFunctor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : BasedCategory.{v₂, u₂} 𝒮}
  {𝒴 : BasedCategory.{v₃, u₃} 𝒮}

/-- A based functor is determined by its underlying functor. -/
lemma toFunctor_injective : Function.Injective (toFunctor (𝒳 := 𝒳) (𝒴 := 𝒴)) := by
  rintro ⟨F, _⟩ ⟨G, _⟩ (rfl : F = G)
  rfl

end CategoryTheory.BasedFunctor

open Opposite

namespace CategoryTheory

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

namespace BasedCategory

/-- The opposite of a based category over `𝒮`, viewed as a based category over `𝒮ᵒᵖ`. -/
-- The body is exposed so `𝒳.op.obj` and `𝒳.op.p` reduce definitionally in `BasedFunctor` types.
@[expose]
def op (𝒳 : BasedCategory.{v₂, u₂} 𝒮) : BasedCategory.{v₂, u₂} 𝒮ᵒᵖ where
  obj := 𝒳.objᵒᵖ
  p := 𝒳.p.op

@[simp]
lemma op_obj (𝒳 : BasedCategory.{v₂, u₂} 𝒮) : 𝒳.op.obj = 𝒳.objᵒᵖ :=
  (rfl)

@[simp]
lemma op_p (𝒳 : BasedCategory.{v₂, u₂} 𝒮) : 𝒳.op.p = 𝒳.p.op :=
  (rfl)

@[simp]
lemma op_ofFunctor (p : 𝒳 ⥤ 𝒮) : (BasedCategory.ofFunctor p).op = BasedCategory.ofFunctor p.op :=
  rfl

end BasedCategory

namespace BasedFunctor

variable {𝒳 : BasedCategory.{v₂, u₂} 𝒮} {𝒴 : BasedCategory.{v₃, u₃} 𝒮}

/-- The opposite of a based functor `F : 𝒳 ⥤ᵇ 𝒴`, as a based functor `𝒳.op ⥤ᵇ 𝒴.op`. -/
-- Exposed: the statements of `BasedFunctor.op_map` and `BasedNatTrans.op_toNatTrans` only
-- typecheck when `BasedFunctor.op` unfolds.
@[expose]
def op (F : 𝒳 ⥤ᵇ 𝒴) : 𝒳.op ⥤ᵇ 𝒴.op where
  toFunctor := F.toFunctor.op
  w := by
    rw [BasedCategory.op_p, BasedCategory.op_p]
    exact congrArg Functor.op F.w

@[simp]
lemma op_toFunctor (F : 𝒳 ⥤ᵇ 𝒴) : F.op.toFunctor = F.toFunctor.op :=
  (rfl)

lemma op_obj (F : 𝒳 ⥤ᵇ 𝒴) (a : 𝒳.op.obj) : F.op.obj a = Opposite.op (F.obj a.unop) :=
  (rfl)

lemma op_map (F : 𝒳 ⥤ᵇ 𝒴) {a b : 𝒳.op.obj} (φ : a ⟶ b) : F.op.map φ = (F.map φ.unop).op :=
  (rfl)

@[simp]
lemma op_id (𝒳 : BasedCategory.{v₂, u₂} 𝒮) : (BasedFunctor.id 𝒳).op = BasedFunctor.id 𝒳.op :=
  rfl

@[simp]
lemma op_comp {𝒵 : BasedCategory.{v₄, u₄} 𝒮} (F : 𝒳 ⥤ᵇ 𝒴) (G : 𝒴 ⥤ᵇ 𝒵) :
    (F ⋙ G).op = F.op ⋙ G.op :=
  rfl

end BasedFunctor

namespace BasedNatTrans

variable {𝒳 : BasedCategory.{v₂, u₂} 𝒮} {𝒴 : BasedCategory.{v₃, u₃} 𝒮}

/-- The opposite of a based natural transformation `α : F ⟶ G`. -/
def op {F G : 𝒳 ⥤ᵇ 𝒴} (α : F ⟶ G) : G.op ⟶ F.op where
  toNatTrans := NatTrans.op α.toNatTrans
  isHomLift' a := IsHomLift.op (𝟙 (𝒳.p.obj a.unop)) (α.toNatTrans.app a.unop)

@[simp]
lemma op_toNatTrans {F G : 𝒳 ⥤ᵇ 𝒴} (α : F ⟶ G) :
    (BasedNatTrans.op α).toNatTrans = NatTrans.op α.toNatTrans :=
  (rfl)

@[simp]
lemma op_id (F : 𝒳 ⥤ᵇ 𝒴) :
    BasedNatTrans.op (BasedNatTrans.id F) = BasedNatTrans.id F.op :=
  (rfl)

@[simp]
lemma op_comp {F G H : 𝒳 ⥤ᵇ 𝒴} (α : F ⟶ G) (β : G ⟶ H) :
    BasedNatTrans.op (BasedNatTrans.comp α β) =
      BasedNatTrans.comp (BasedNatTrans.op β) (BasedNatTrans.op α) :=
  (rfl)

end BasedNatTrans

end CategoryTheory
