/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Module morphisms as semimodule morphisms

The standard equivalence retains the underlying linear map in the forward direction.

A submodule whose only element is zero is a zero object of `ModuleCat R`
(`ModuleCat.isZero_of_forall_mem_eq_zero`).

An endomorphism that an isomorphism intertwines with an endomorphism acting by a scalar acts by
the same scalar (`ModuleCat.apply_eq_smul_of_iso`).

Whiskering `ModuleCat.smulNatTrans S` with a functor `Φ : C ⥤ ModuleCat S` defines the natural
`S`-action `CategoryTheory.Functor.moduleScalarAction Φ` on the underlying abelian-group functor
`Φ ⋙ forget₂ (ModuleCat S) AddCommGrpCat`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u v

/-- The forward module-to-semimodule functor retains the underlying linear map. -/
@[simp]
theorem equivalenceSemimoduleCat_map_hom {R : Type u} [Ring R] {M N : ModuleCat.{v} R}
    (f : M ⟶ N) : (equivalenceSemimoduleCat.functor.map f).hom = f.hom := (rfl)

/-- A submodule whose only element is zero is a zero object of `ModuleCat R`. -/
theorem isZero_of_forall_mem_eq_zero {R : Type u} [Ring R] {M : Type v} [AddCommGroup M]
    [Module R M] {p : Submodule R M} (h : ∀ x ∈ p, x = 0) : IsZero (ModuleCat.of R p) :=
  have : Subsingleton p := Submodule.subsingleton_iff_eq_bot.2 ((Submodule.eq_bot_iff p).2 h)
  isZero_of_subsingleton _

/-- If an isomorphism `e : M ≅ N` intertwines an endomorphism `f` of `M` with an endomorphism `g`
of `N` that acts as multiplication by `r`, then `f` also acts as multiplication by `r`. -/
theorem apply_eq_smul_of_iso {R : Type u} [Ring R] {M N : ModuleCat.{v} R} (e : M ≅ N)
    {f : M ⟶ M} {g : N ⟶ N} {r : R} (hnat : f ≫ e.hom = e.hom ≫ g)
    (hg : ∀ y : N, g y = r • y) (z : M) : f z = r • z :=
  calc
    f z = e.inv ((f ≫ e.hom) z) := (e.hom_inv_id_apply (f z)).symm
    _ = e.inv (g (e.hom z)) := by rw [hnat, comp_apply]
    _ = r • z := by rw [hg, map_smul, e.hom_inv_id_apply]

end ModuleCat

namespace CategoryTheory.Functor

universe w v u

/-- The natural `S`-action on the underlying abelian-group functor of `Φ : C ⥤ ModuleCat S`,
obtained by whiskering `ModuleCat.smulNatTrans S` with `Φ`. -/
def moduleScalarAction {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) :
    S →+* End (Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}) where
  toFun s := End.of (Φ.whiskerLeft (ModuleCat.smulNatTrans S s).asHom)
  map_one' := End.ext <| by simp
  map_mul' _ _ := End.ext <| by simp
  map_zero' := End.ext <| by ext c; simp
  map_add' _ _ := End.ext <| by ext c; simp

/-- Evaluation of `moduleScalarAction` on an object is `ModuleCat.smul`. -/
@[simp]
theorem moduleScalarAction_app {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) (s : S) (c : C) :
    (moduleScalarAction Φ s).asHom.app c = ((Φ.obj c).smul s).asHom := by rfl

/-- Evaluation of `moduleScalarAction` on an element is the scalar multiplication. -/
theorem moduleScalarAction_app_apply {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) (s : S) (c : C) (x : Φ.obj c) :
    ((moduleScalarAction Φ s).asHom.app c) x = s • x := by
  rw [moduleScalarAction_app]
  rfl

end CategoryTheory.Functor
