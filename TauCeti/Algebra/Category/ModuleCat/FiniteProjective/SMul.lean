/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.Linear.FullSubcategory

/-!
# Non-units acting invertibly on finitely generated projective modules

Over a principal ideal domain `R`, a finitely generated projective module is free. So if
multiplication by a non-unit `r` of `R` is invertible on it, then it is zero
(`TauCeti.subsingleton_obj_of_isIso_smul`, and
`TauCeti.subsingleton_obj_of_isIso_of_forall_eq_smul` for any automorphism acting as `r`): the
inverse `g` gives `r * g(bᵢ)ᵢ = 1` in the
coordinate of a basis vector `bᵢ`. For `R = ℤ` this applies to finitely generated free abelian
groups.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  (P : (finiteProjectiveModules R).FullSubcategory) {r : R}

/-- A finitely generated projective module over a principal ideal domain is zero if it has an
automorphism `f` that acts as multiplication by a non-unit `r`. -/
theorem subsingleton_obj_of_isIso_of_forall_eq_smul (hr : ¬ IsUnit r) (f : P ⟶ P) [IsIso f]
    (hf : ∀ x, f.hom.hom x = r • x) : Subsingleton P.obj := by
  -- `P` is free, since it is finitely generated and projective over a principal ideal domain.
  have : Module.Free R P.obj := Module.free_of_finite_type_torsion_free'
  by_contra hns
  have := not_subsingleton_iff_nontrivial.1 hns
  let b := Module.Free.chooseBasis R P.obj
  obtain ⟨i⟩ := b.index_nonempty
  have hu := congr(b.repr (($(IsIso.inv_hom_id f)).hom.hom (b i)) i)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    hf, map_smul, ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id, LinearMap.id_apply,
    Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at hu
  exact hr (isUnit_of_dvd_one ⟨_, hu.symm⟩)

/-- A finitely generated projective module over a principal ideal domain on which a non-unit `r`
acts invertibly is zero. -/
theorem subsingleton_obj_of_isIso_smul (hr : ¬ IsUnit r) [IsIso (r • 𝟙 P)] :
    Subsingleton P.obj :=
  subsingleton_obj_of_isIso_of_forall_eq_smul P hr (r • 𝟙 P) fun _ ↦ rfl

end TauCeti
