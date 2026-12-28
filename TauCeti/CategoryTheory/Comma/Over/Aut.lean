/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Right actions on an object over a base

Let `f : X ⟶ S` be a morphism and `G` a group. A family of endomorphisms `φ g : X ⟶ X` over `S` with
`φ 1 = 𝟙 X` and `φ (g * h) = φ g ≫ φ h` is a right action of `G` on `X` over `S`. This file packages
it as a homomorphism from `G` to the opposite of the group of automorphisms of `X` over `S`, by
viewing it as an action of `Gᵐᵒᵖ` on `Over.mk f` and applying Mathlib's `Action.ρAut`.

## Main definitions

* `CategoryTheory.Over.toAutMkOp`: the homomorphism `G →* (Aut (Over.mk f))ᵐᵒᵖ`.
-/

public section

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] {G : Type*} [Group G] {X S : C}

/-- **A right action on `X` over `S` as a homomorphism.** Endomorphisms `φ g` of `X` over `S` with
`φ 1 = 𝟙 X` and `φ (g * h) = φ g ≫ φ h` give a homomorphism from `G` to the opposite of the group of
automorphisms of `X` over `S`. The inverse of `φ g` is `φ g⁻¹`. -/
def toAutMkOp (f : X ⟶ S) (φ : G → (X ⟶ X)) (map_one : φ 1 = 𝟙 X)
    (map_mul : ∀ g h, φ (g * h) = φ g ≫ φ h) (comp_hom : ∀ g, φ g ≫ f = f) :
    G →* (Aut (Over.mk f))ᵐᵒᵖ :=
  let A : Action (Over S) Gᵐᵒᵖ :=
    { V := Over.mk f
      ρ :=
        { toFun g := .of (Over.homMk (φ g.unop) (comp_hom g.unop))
          map_one' := End.ext (Over.OverMorphism.ext map_one)
          map_mul' g h := End.ext (Over.OverMorphism.ext (map_mul h.unop g.unop)) } }
  (MonoidHom.op A.ρAut).comp (MulEquiv.opOp G).toMonoidHom

/-- The automorphism `toAutMkOp f φ _ _ _ g` has underlying morphism `φ g`. -/
@[simp]
theorem toAutMkOp_apply_unop_asIso_hom_left (f : X ⟶ S) (φ : G → (X ⟶ X)) (map_one : φ 1 = 𝟙 X)
    (map_mul : ∀ g h, φ (g * h) = φ g ≫ φ h) (comp_hom : ∀ g, φ g ≫ f = f) (g : G) :
    (toAutMkOp f φ map_one map_mul comp_hom g).unop.asIso.hom.left = φ g :=
  (rfl)

end CategoryTheory.Over
