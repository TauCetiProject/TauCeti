/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Fan
public import TauCeti.Geometry.Toric.Algebraic.Fan.OppositeRays

/-! # Gluing affine charts of the fan of two opposite rays

The overlap of the two ray charts is the torus chart. To compare two maps it suffices to
check agreement on scalars and common characters and the reciprocal-coordinate relation.
The elementary transformation uses this criterion to glue its contraction maps.
-/

public section

open AlgebraicGeometry CategoryTheory Limits AddMonoidAlgebra
open scoped AlgebraMonoidAlgebra TauCeti.Toric

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)
  {v : N} (hv : IsPrimitive v)

/-- The torus is the intersection of the positive and negative ray charts. -/
theorem isPullback_affineChartι_pos_neg :
    IsPullback
      (faceAffineChartMap R hi (bot_isFaceOf_rayCone i v))
      (faceAffineChartMap R hi (bot_isFaceOf_rayCone i (-v)))
      ((oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
      ((oppositeRays hi hv).affineChartι R
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) := by
  exact (oppositeRays hi hv).isPullback_faceAffineChartMap_of_eq_inf R
    ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩
    ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩
    (bot_isFaceOf_rayCone i v) (bot_isFaceOf_rayCone i (-v)) (rayCone_inf_rayCone_neg i v).symm

/-- Agreement on scalars and common characters, together with reciprocal ray coordinates,
gives equal maps to the toric scheme. -/
theorem comp_affineChartι_pos_eq_comp_affineChartι_neg
    {e : N →+ ℤ} (he : e v = 1) {P : Scheme.{u}}
    (f₀ : P ⟶ affineChart R hi (rayCone i v))
    (f₁ : P ⟶ affineChart R hi (rayCone i (-v)))
    (hR : ∀ r : R, f₀.specHomRingHom (algebraMap R _ r) = f₁.specHomRingHom (algebraMap R _ r))
    (hcommon : ∀ (a₀ : N →+ ℤ) (ha₀ : a₀ v = 0),
      f₀.specHomRingHom (single ⟨a₀, (mem_dualSemigroup_rayCone_iff hi v _).mpr (by omega)⟩ 1) =
      f₁.specHomRingHom (single ⟨a₀, (mem_dualSemigroup_rayCone_neg_iff hi v _).mpr (by omega)⟩ 1))
    (hinv : f₀.specHomRingHom (rayMonomial R hi e he) *
      f₁.specHomRingHom (rayMonomial R hi (v := -v) (-e) (by simp [he])) = 1) :
    f₀ ≫ (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ =
    f₁ ≫ (oppositeRays hi hv).affineChartι R
      ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ := by
  have he' : (-e) (-v) = 1 := by simp [he]
  let := rayToBotAlgebra R hi v; let := rayToBotAlgebra R hi (-v)
  have := instIsLocalizationAwayRayMonomial R hi e he
  have := instIsLocalizationAwayRayMonomial R hi (v := -v) (-e) he'
  let u₀ := IsUnit.of_mul_eq_one _ hinv; let u₁ := IsUnit.of_mul_eq_one_right _ hinv
  let β₀ := IsLocalization.Away.lift (S := affineChartRing R hi ⊥) (rayMonomial R hi e he) u₀
  let β₁ := IsLocalization.Away.lift (S := affineChartRing R hi ⊥)
    (rayMonomial R hi (v := -v) (-e) he') u₁
  have hβ₀ (x) := IsLocalization.Away.lift_eq (S := affineChartRing R hi ⊥)
    (rayMonomial R hi e he) u₀ x
  have hβ₁ (x) := IsLocalization.Away.lift_eq (S := affineChartRing R hi ⊥)
    (rayMonomial R hi (v := -v) (-e) he') u₁ x
  have hβ : β₀ = β₁ := bot_hom_eq_of_common_and_inv R hi he
    (fun r ↦ by
      have h0 := hβ₀ (algebraMap R _ r); have h1 := hβ₁ (algebraMap R _ r)
      rw [algebraMap_rayToBot] at h0 h1
      rw [AlgHom.commutes] at h0 h1; exact h0.trans ((hR r).trans h1.symm))
    (fun a₀ ha₀ ↦ by
      have h0 := hβ₀ (single ⟨a₀, (mem_dualSemigroup_rayCone_iff hi v _).mpr (by omega)⟩ 1)
      have h1 := hβ₁ (single ⟨a₀, (mem_dualSemigroup_rayCone_neg_iff hi v _).mpr (by omega)⟩ 1)
      rw [algebraMap_rayToBot, faceAffineChartRingMap_bot_single] at h0 h1
      exact h0.trans ((hcommon a₀ ha₀).trans h1.symm))
    (by
      have h0 := hβ₀ (rayMonomial R hi e he); have h1 := hβ₁ (rayMonomial R hi (v := -v) (-e) he')
      rw [algebraMap_rayToBot] at h0 h1
      rw [faceAffineChartRingMap_rayMonomial] at h0 h1; exact (congrArg₂ (· * ·) h0 h1).trans hinv)
  have hf₀ : f₀ = P.toSpecΓ ≫ Spec.map (CommRingCat.ofHom β₀) ≫
      faceAffineChartMap R hi (bot_isFaceOf_rayCone i v) := by
    apply Scheme.Hom.ext_of_specHomRingHom_eq
    exact (RingHom.ext hβ₀).symm.trans
      (specHomRingHom_toSpecΓ_comp_SpecMap_comp_faceAffineChartMap R hi
        (bot_isFaceOf_rayCone i v) β₀).symm
  have hf₁ : f₁ = P.toSpecΓ ≫ Spec.map (CommRingCat.ofHom β₁) ≫
      faceAffineChartMap R hi (bot_isFaceOf_rayCone i (-v)) := by
    apply Scheme.Hom.ext_of_specHomRingHom_eq
    exact (RingHom.ext hβ₁).symm.trans
      (specHomRingHom_toSpecΓ_comp_SpecMap_comp_faceAffineChartMap R hi
        (bot_isFaceOf_rayCone i (-v)) β₁).symm
  rw [hf₀, hf₁, hβ, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    (isPullback_affineChartι_pos_neg R hi hv).w]

end TauCeti.Toric.Fan
