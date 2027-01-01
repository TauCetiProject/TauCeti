/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
import Mathlib.Algebra.Module.Torsion.Field
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Pivotal transposition of self-dualities

A monoidal isomorphism from the identity to the double right dual makes
`f ↦ j_X ≫ fᘁ` an involution on morphisms from an object to its right dual.
This follows from naturality and the Freyd–Yetter identity
`CategoryTheory.Iso.hom_app_rightDual_of_doubleRightDual`.
When endomorphisms are scalars over a field and tensoring is linear in both
variables, every isomorphism to the right dual is therefore symmetric or
skew-symmetric under this transposition.
-/

public section

open CategoryTheory TauCeti

namespace CategoryTheory.Iso

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C] {X : C}

/-- Transposing a morphism to the right dual twice recovers the morphism. -/
@[simp]
theorem pivotalTranspose_pivotalTranspose (j : 𝟭 C ≅ doubleRightDualFunctor C)
    [NatTrans.IsMonoidal j.hom] (f : X ⟶ Xᘁ) :
    j.hom.app X ≫ (j.hom.app X ≫ fᘁ)ᘁ = f := by
  have hn := j.hom.naturality f
  rw [Functor.id_map, doubleRightDualFunctor_map] at hn
  -- The functor object agrees with the iterated right dual after unfolding.
  erw [comp_rightAdjointMate, ← Category.assoc, ← hn, Category.assoc,
    j.hom_app_rightDual_of_doubleRightDual]
  erw [← comp_rightAdjointMate, j.hom_inv_id_app, rightAdjointMate_id, Category.comp_id]

variable [Preadditive C] [MonoidalPreadditive C]

/-- If pivotal transposition multiplies a morphism to the right dual by a scalar, then the
square of that scalar fixes the morphism. -/
theorem mul_self_smul_eq_of_pivotalTranspose {k : Type*} [Semiring k] [Linear k C]
    [MonoidalLinear k C] (j : 𝟭 C ≅ doubleRightDualFunctor C) [NatTrans.IsMonoidal j.hom]
    {f : X ⟶ Xᘁ} {c : k} (h : j.hom.app X ≫ fᘁ = c • f) : (c * c) • f = f := by
  calc
    (c * c) • f = j.hom.app X ≫ (c • f)ᘁ := by
      -- As above, matching the source of the mate unfolds the double dual functor.
      erw [mul_smul, rightAdjointMate_smul, Linear.comp_smul, h]
    _ = f := by rw [← h]; exact j.pivotalTranspose_pivotalTranspose f

/-- If pivotal transposition multiplies an isomorphism `r : X ≅ Xᘁ` by a scalar `c`, then the
transposition `g ↦ gᘁ ≫ j_X⁻¹` of morphisms `Xᘁ ⟶ X` multiplies `r⁻¹` by the same scalar. -/
theorem rightAdjointMate_inv_comp_inv_app_eq_smul {k : Type*} [Semiring k] [Linear k C]
    [MonoidalLinear k C] (j : 𝟭 C ≅ doubleRightDualFunctor C) [NatTrans.IsMonoidal j.hom]
    {r : X ≅ Xᘁ} {c : k} (h : j.hom.app X ≫ r.homᘁ = c • r.hom) :
    r.invᘁ ≫ j.inv.app X = c • r.inv := by
  have hc : (c * c) • r.hom = r.hom := j.mul_self_smul_eq_of_pivotalTranspose h
  -- Retype the component of `j` with target `Xᘁᘁ`, so that the composites below are well typed.
  let φ : X ≅ (Xᘁ)ᘁ := j.app X
  change φ.hom ≫ r.homᘁ = c • r.hom at h
  change r.invᘁ ≫ φ.inv = c • r.inv
  clear_value φ
  calc r.invᘁ ≫ φ.inv = r.invᘁ ≫ φ.inv ≫ ((c * c) • r.hom) ≫ r.inv := by simp [hc]
    _ = r.invᘁ ≫ φ.inv ≫ (c • r.hom) ≫ (c • r.inv) := by simp [smul_smul]
    _ = (r.hom ≫ r.inv)ᘁ ≫ (c • r.inv) := by rw [← h, comp_rightAdjointMate]; simp
    _ = c • r.inv := by simp

/-- In a monoidally linear category over a field, a self-duality of an object with
scalar endomorphisms is fixed or negated by pivotal transposition. -/
theorem exists_sign_pivotalTranspose_of_surjective {k : Type*} [Field k] [Linear k C]
    [MonoidalLinear k C] (j : 𝟭 C ≅ doubleRightDualFunctor C) [NatTrans.IsMonoidal j.hom]
    (r : X ≅ Xᘁ) (hX : Function.Surjective (algebraMap k (End X))) :
    ∃ s : ℤˣ, j.hom.app X ≫ r.homᘁ = (s : ℤ) • r.hom := by
  obtain ⟨a, ha⟩ := r.exists_smul_hom_eq_of_surjective hX (j.hom.app X ≫ r.homᘁ)
  by_cases hz : r.hom = 0
  · exact ⟨1, by rw [← ha, hz, smul_zero, smul_zero]⟩
  have hsq : a ^ 2 = 1 := by
    apply smul_left_injective k hz
    simpa [sq] using j.mul_self_smul_eq_of_pivotalTranspose ha.symm
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact ⟨1, by simp [← ha, h]⟩
  · exact ⟨-1, by simp [← ha, h]⟩

end CategoryTheory.Iso
