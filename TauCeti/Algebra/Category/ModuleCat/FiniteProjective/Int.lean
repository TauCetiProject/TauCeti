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
# Finitely generated projective abelian groups

A finitely generated projective abelian group is free. So if multiplication by a non-unit `n` of
`ℤ` is invertible on it, then it is zero (`TauCeti.subsingleton_obj_of_isIso_zsmul`): the inverse
`g` gives `n * g(bᵢ)ᵢ = 1` in the coordinate of a basis vector `bᵢ`.
-/

public section

open CategoryTheory

namespace TauCeti

/-- A finitely generated free abelian group on which a non-unit `n` acts invertibly is zero. -/
theorem subsingleton_obj_of_isIso_zsmul
    (P : (finiteProjectiveModules.{0} ℤ).FullSubcategory) {n : ℤ} (hn : ¬ IsUnit n)
    (h : IsIso (n • 𝟙 P)) : Subsingleton P.obj := by
  -- `P` is a free abelian group, since it is finitely generated and projective.
  have : Module.Free ℤ P.obj := Module.free_of_finite_type_torsion_free'
  by_contra hns
  have := not_subsingleton_iff_nontrivial.1 hns
  let b := Module.Free.chooseBasis ℤ P.obj
  obtain ⟨i⟩ := b.index_nonempty
  have hu := IsIso.inv_hom_id (n • 𝟙 P)
  rw [Preadditive.comp_zsmul, Category.comp_id] at hu
  have hu' := congr(b.repr (($hu).hom.hom (b i)) i)
  simp only [ObjectProperty.zsmul_hom, ModuleCat.hom_zsmul, ObjectProperty.FullSubcategory.id_hom,
    ModuleCat.hom_id, LinearMap.id_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at hu'
  -- Here `n • L` is the `zsmul` of the additive group of linear maps, which `LinearMap.smul_apply`
  -- (stated for the module action) does not match syntactically; it is evaluated pointwise.
  rw [show ∀ (L : P.obj →ₗ[ℤ] P.obj) x, (n • L) x = n • L x from fun _ _ ↦ rfl, map_zsmul,
    Finsupp.smul_apply, smul_eq_mul] at hu'
  exact hn (isUnit_of_dvd_one ⟨_, hu'.symm⟩)

end TauCeti
