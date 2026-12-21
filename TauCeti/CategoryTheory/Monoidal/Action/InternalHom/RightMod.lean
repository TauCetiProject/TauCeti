/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.End

/-!
# The represented internal-Hom right-module functor

The existing right internal-End action packages into Mathlib's module category in the monoidal
opposite. Its objects and morphisms are the supplied representing right adjoint's values and
maps, with the proved right action. No monoidal structure on the acted-on category is needed.
Public projection lemmas describe its underlying objects, morphisms and forgetful comparison.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §7.9, Exercise 7.9.9 and equation (7.31).
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- The represented internal-Hom functor takes values in right modules over the internal End.
The monoidal opposite preserves the order of the textbook right action without braiding. -/
-- Exposure is needed to state the public equations with concrete R.obj carrier endpoints.
@[expose] noncomputable def internalHomRightModFunctor :
    letI := internalEndMonObj adj
    M ⥤ Mod Cᴹᵒᵖ (mop (R.obj m)) := by
  letI := internalEndMonObj adj
  exact
    { obj n :=
        { X := mop (R.obj n)
          mod :=
            { smul := (internalHomComp adj adj n).mop
              one_smul := by
                apply Quiver.Hom.unmop_inj
                -- Identify the opposite-module map with its unmopped internal Hom carrier.
                change R.obj n ◁ (internalEndMonObj adj).one ≫ internalHomComp adj adj n =
                  (ρ_ (R.obj n)).hom
                rw [internalEndMonObj_one, internalHomComp_one_right]
              mul_smul := by
                apply Quiver.Hom.unmop_inj
                -- Identify the opposite-module map with its unmopped internal Hom carrier.
                change R.obj n ◁ (internalEndMonObj adj).mul ≫ internalHomComp adj adj n =
                  (α_ (R.obj n) (R.obj m) (R.obj m)).inv ≫
                    internalHomComp adj adj n ▷ R.obj m ≫ internalHomComp adj adj n
                rw [internalEndMonObj_mul, internalHomComp_self_mul] } }
      map f := Mod.Hom.mk' (R.map f).mop (by
        apply Quiver.Hom.unmop_inj
        -- Identify the opposite-module map with its unmopped internal Hom carrier.
        change internalHomComp adj adj _ ≫ R.map f =
          R.map f ▷ R.obj m ≫ internalHomComp adj adj _
        simpa only [tensorHom_def, whiskerLeft_id, Category.comp_id] using
          internalHomComp_naturality adj adj f)
      map_id n := by
        apply Mod.hom_ext
        -- The module morphism carrier is the mopped map of the representing functor.
        change (R.map (𝟙 n)).mop = (𝟙 (R.obj n)).mop
        rw [R.map_id]
      map_comp f g := by
        apply Mod.hom_ext
        -- The module morphism carrier is the mopped map of the representing functor.
        change (R.map (f ≫ g)).mop = (R.map f ≫ R.map g).mop
        rw [R.map_comp] }

/-- The underlying right-module object is the represented internal Hom. -/
@[simp] theorem internalHomRightModFunctor_obj_X (n : M) :
    letI := internalEndMonObj adj
    ((internalHomRightModFunctor adj).obj n).X = mop (R.obj n) := (rfl)

/-- The right-module action is the canonical represented internal-End action. -/
@[simp] theorem internalHomRightModFunctor_obj_smul (n : M) :
    letI := internalEndMonObj adj
    ((internalHomRightModFunctor adj).obj n).mod.smul = (internalHomComp adj adj n).mop := (rfl)

/-- The underlying right-module morphism is the representing right adjoint's map. -/
@[simp] theorem internalHomRightModFunctor_map_hom {n p : M} (f : n ⟶ p) :
    letI := internalEndMonObj adj
    ((internalHomRightModFunctor adj).map f).hom = (R.map f).mop := (rfl)

/-- Forgetting the right-module structure recovers the supplied representing functor. -/
noncomputable def internalHomRightModFunctorForgetIso :
    letI := internalEndMonObj adj
    (internalHomRightModFunctor adj) ⋙ Mod.forget (mop (R.obj m)) ⋙ unmopFunctor C ≅ R :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro n p f
    -- Unfold the composite forgetful functors to the representing functor's map.
    change R.map f ≫ 𝟙 (R.obj p) = 𝟙 (R.obj n) ≫ R.map f
    simp)

/-- The forgetful comparison is the identity on each represented internal Hom. -/
@[simp] theorem internalHomRightModFunctorForgetIso_hom_app (n : M) :
    letI := internalEndMonObj adj
    (internalHomRightModFunctorForgetIso adj).hom.app n = 𝟙 (R.obj n) := (rfl)

/-- The inverse forgetful comparison is the identity on each represented internal Hom. -/
@[simp] theorem internalHomRightModFunctorForgetIso_inv_app (n : M) :
    letI := internalEndMonObj adj
    (internalHomRightModFunctorForgetIso adj).inv.app n = 𝟙 (R.obj n) := (rfl)

/-- Faithfulness of the representing functor implies faithfulness of its right-module lift. -/
instance internalHomRightModFunctor_faithful [R.Faithful] :
    letI := internalEndMonObj adj
    (internalHomRightModFunctor adj).Faithful where
  map_injective := by
    let _ := internalEndMonObj adj
    intro n p f g h
    apply R.map_injective
    exact congrArg (fun k => k.hom.unmop) h

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
