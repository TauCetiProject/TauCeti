/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Automorphisms of an object with scalar endomorphisms

Let `X` be an object of an `R`-linear category whose endomorphisms are exactly the scalars, that is,
the structure map `R → End X` is bijective. Then the automorphisms of `X` are exactly the units of
`R`, acting by multiplication.

## Main definitions

* `CategoryTheory.Aut.unitsEquivAut`: the group isomorphism `Rˣ ≃* Aut X`.

## Main statements

* `CategoryTheory.Aut.unitsEquivAut_apply_asIso_hom` and
  `CategoryTheory.Aut.unitsEquivAut_apply_asIso_inv`: the automorphism of a unit `u` is
  multiplication by `u`, and its inverse is multiplication by `u⁻¹`.
* `CategoryTheory.Aut.unitsEquivAut_symm_apply_smul_id` and
  `CategoryTheory.Aut.inv_unitsEquivAut_symm_apply_smul_id`: an automorphism is multiplication by
  its unit, and its inverse is multiplication by the inverse of that unit.
* `CategoryTheory.Iso.existsUnique_hom_eq_units_smul`: two isomorphisms `X ≅ Y` differ by a unique
  unit.
-/

public section

namespace CategoryTheory.Aut

universe w v u

variable {R : Type w} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {X : C} (h : Function.Bijective (algebraMap R (End X)))

/-- If the endomorphisms of `X` are exactly the scalars, the automorphisms of `X` are the units of
`R`. The unit `u` corresponds to multiplication by `u`. -/
noncomputable def unitsEquivAut : Rˣ ≃* Aut X :=
  (Units.mapEquiv (RingEquiv.ofBijective _ h).toMulEquiv).trans (unitsEndEquivAut X)

/-- The automorphism that corresponds to a unit `u` is multiplication by `u`. -/
@[simp]
theorem unitsEquivAut_apply_asIso_hom (u : Rˣ) :
    (unitsEquivAut h u).asIso.hom = (u : R) • 𝟙 X :=
  -- By definition the automorphism of a unit has the image under `algebraMap` as its morphism.
  End.algebraMap_asHom _

/-- The inverse of the automorphism that corresponds to a unit `u` is multiplication by `u⁻¹`. -/
@[simp]
theorem unitsEquivAut_apply_asIso_inv (u : Rˣ) :
    (unitsEquivAut h u).asIso.inv = ((u⁻¹ : Rˣ) : R) • 𝟙 X := by
  rw [← unitsEquivAut_apply_asIso_hom h, map_inv, inv_asIso, Iso.symm_hom]

/-- An automorphism `f` is multiplication by the unit that corresponds to it. -/
@[simp]
theorem unitsEquivAut_symm_apply_smul_id (f : Aut X) :
    (((unitsEquivAut h).symm f : Rˣ) : R) • 𝟙 X = f.asIso.hom := by
  rw [← unitsEquivAut_apply_asIso_hom h, MulEquiv.apply_symm_apply]

/-- The inverse of an automorphism `f` is multiplication by the inverse of the unit that corresponds
to `f`. -/
@[simp]
theorem inv_unitsEquivAut_symm_apply_smul_id (f : Aut X) :
    ((((unitsEquivAut h).symm f)⁻¹ : Rˣ) : R) • 𝟙 X = f.asIso.inv := by
  rw [← unitsEquivAut_apply_asIso_inv h, MulEquiv.apply_symm_apply]

end CategoryTheory.Aut

namespace CategoryTheory.Iso

universe w v u

variable {R : Type w} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {X Y : C}

/-- If the endomorphisms of `X` are exactly the scalars, two isomorphisms `X ≅ Y` differ by a unique
unit of `R`. -/
theorem existsUnique_hom_eq_units_smul (e : X ≅ Y) (h : Function.Bijective (algebraMap R (End X)))
    (e' : X ≅ Y) : ∃! t : Rˣ, e.hom = (t : R) • e'.hom := by
  have key (t : Rˣ) : e.hom = (t : R) • e'.hom ↔ Aut.unitsEquivAut h t = .of (e ≪≫ e'.symm) := by
    rw [← Category.id_comp e'.hom, ← Linear.smul_comp, ← Iso.comp_inv_eq,
      ← Aut.unitsEquivAut_apply_asIso_hom h]
    exact ⟨fun ht ↦ Aut.ext (Iso.ext ht.symm), fun ht ↦ congrArg (fun f ↦ f.asIso.hom) ht.symm⟩
  simpa only [key] using (Aut.unitsEquivAut h).bijective.existsUnique _

end CategoryTheory.Iso
