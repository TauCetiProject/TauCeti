/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.CategoryTheory.Retract.Equivariant
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Checks for equivariant retracts

The identity maps of an object form an equivariant retract for any indexed family, and forgetting
the equations gives `Retract.refl`. The integers with multiplication by `1` are not an equivariant
retract of the integers with multiplication by `2`: identity inclusion and retraction fail, and in
fact no inclusion and retraction succeed.
-/

open CategoryTheory TauCeti

-- Identity maps on `A` give an equivariant retract of `A` onto itself, whose underlying retract
-- is `Retract.refl A`.
example {C : Type*} [Category C] (A : C) (f : ℕ → (A ⟶ A)) :
    (EquivariantRetract.refl f).toRetract = Retract.refl A := by
  simp

example {C : Type*} [Category C] (A : C) (f : ℕ → (A ⟶ A)) :
    (EquivariantRetract.refl f).i = 𝟙 A ∧ (EquivariantRetract.refl f).r = 𝟙 A := by
  simp

-- Multiplication by `n` on `ℤ` is `ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ n)` in `ModuleCat ℤ`.
-- Identity inclusion and retraction do not form an equivariant retract between `ℤ` with
-- multiplication by `1` and `ℤ` with multiplication by `2`.
example (h : EquivariantRetract (X := ModuleCat.of ℤ ℤ) (Y := ModuleCat.of ℤ ℤ)
      (fun _ : Unit ↦ ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ 1))
      (fun _ ↦ ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ 2))) :
    ¬ (h.i = 𝟙 _ ∧ h.r = 𝟙 _) := by
  rintro ⟨hi, hr⟩
  have := congr($(h.i_comp_comp_r ()).hom 1)
  simp [hi, hr] at this

-- Indeed no equivariant retract of this kind exists: equivariance forces `i 1 = 2 * i 1`, so
-- `i = 0`, contradicting `i ≫ r = 𝟙`.
example : IsEmpty (EquivariantRetract (X := ModuleCat.of ℤ ℤ) (Y := ModuleCat.of ℤ ℤ)
    (fun _ : Unit ↦ ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ 1))
    (fun _ ↦ ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ 2))) := by
  refine ⟨fun h ↦ ?_⟩
  have hi : h.i.hom 1 = 2 * h.i.hom 1 := by
    simpa using congr($(h.i_w ()).hom 1)
  have h0 : h.i.hom 1 = 0 := by lia -filterFacts
  have hr := congr($(h.retract).hom 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, h0, map_zero, ModuleCat.hom_id,
    LinearMap.id_apply] at hr
  exact zero_ne_one hr
