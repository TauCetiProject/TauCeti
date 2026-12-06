/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic

/-!
# Radical endomorphisms of the regular module over a local ring

Over a commutative local ring `R`, a radical endomorphism `f` of `R` in `FGModuleCat R` sends `1`
into the maximal ideal (`FGModuleCat.hom_one_mem_maximalIdeal_of_mem_jacobsonRadical`): if `f 1`
were a unit `u`, then `u⁻¹ • f = 𝟙`, which is not radical.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace FGModuleCat

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Over a local ring `R`, a radical endomorphism `f` of `R` in `mod R` sends `1` into the maximal
ideal: if `f 1` were a unit `u`, then `f ≫ u⁻¹ = 𝟙`, which is not radical. -/
theorem hom_one_mem_maximalIdeal_of_mem_jacobsonRadical
    {f : FGModuleCat.of R R ⟶ FGModuleCat.of R R} (hf : f ∈ jacobsonRadical _ _) :
    f.hom.hom 1 ∈ _root_.IsLocalRing.maximalIdeal R := by
  refine (_root_.IsLocalRing.mem_maximalIdeal _).2 fun hu ↦ ?_
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h1 : v • f = 𝟙 _ := by
    ext
    simp only [FGModuleCat.hom_hom_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm v, hv,
      ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id, LinearMap.id_coe, id_eq]
  have h0 : 𝟙 _ - f ≫ (v • 𝟙 (FGModuleCat.of R R)) = 0 := by
    rw [Linear.comp_smul, Category.comp_id, h1, sub_self]
  have := mem_jacobsonRadical_iff_isIso_id_sub_comp_right.1 hf (v • 𝟙 _)
  rw [h0] at this
  exact (FGModuleCat.indecomposable_self R).1 ((isIsoZero_iff_source_target_isZero _ _).1 this).1

end FGModuleCat
