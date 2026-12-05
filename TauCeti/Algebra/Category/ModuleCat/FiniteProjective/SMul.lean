/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.Linear.FullSubcategory
public import TauCeti.RingTheory.Finiteness.Nakayama.SMul
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Non-units acting invertibly on finitely generated projective modules

Over a domain `R`, a finitely generated projective module is torsion-free, so if multiplication
by a non-unit `r` of `R` is invertible on it, then it is zero
(`Module.subsingleton_of_surjective_smul`). This file states this for objects of
`finiteProjectiveModules R`: `TauCeti.subsingleton_obj_of_isIso_smul`, and
`TauCeti.subsingleton_obj_of_isIso_of_forall_eq_smul` for any automorphism acting as `r`. For
`R = ℤ` this applies to finitely generated free abelian groups.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {R : Type u} [CommRing R] [IsDomain R]
  (P : (finiteProjectiveModules R).FullSubcategory) {r : R}

/-- A finitely generated projective module over a domain is zero if it has an automorphism `f`
that acts as multiplication by a non-unit `r`. -/
theorem subsingleton_obj_of_isIso_of_forall_eq_smul (hr : ¬ IsUnit r) (f : P ⟶ P) [IsIso f]
    (hf : ∀ x, f.hom.hom x = r • x) : Subsingleton P.obj := by
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp P.property
  -- `r • (f⁻¹ x) = f (f⁻¹ x) = x`.
  refine Module.subsingleton_of_surjective_smul hr fun x ↦
    ⟨(inv f).hom.hom x, (hf _).symm.trans ?_⟩
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← ObjectProperty.FullSubcategory.comp_hom,
    IsIso.inv_hom_id, ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id, LinearMap.id_apply]

/-- A finitely generated projective module over a domain on which a non-unit `r` acts invertibly
is zero. -/
theorem subsingleton_obj_of_isIso_smul (hr : ¬ IsUnit r) [IsIso (r • 𝟙 P)] :
    Subsingleton P.obj :=
  subsingleton_obj_of_isIso_of_forall_eq_smul P hr (r • 𝟙 P) fun _ ↦ by simp

end TauCeti
