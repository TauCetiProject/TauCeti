/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.RingTheory.Kaehler.Basic
import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# Differentials and formally unramified morphisms to a product

Let `Spec B` map to `U` through `Spec A` and to `V` through `Spec C`. If the resulting morphism
`Spec B ⟶ U × V` is formally unramified, then the differentials of the functions on `Spec C`
generate the differentials of `B` over `A`
(`AlgebraicGeometry.FormallyUnramified.span_D_image_range_algebraMap_eq_top`). This is the
geometric form of
`TauCeti.KaehlerDifferential.span_range_D_algebraMap_one_tmul_eq_top_of_formallyUnramified`.
-/

public section

open CategoryTheory Limits TensorProduct

universe u

namespace AlgebraicGeometry

/-- If the morphism `Spec B ⟶ U × V` given by `Spec A ⟶ U` and `Spec C ⟶ V` is formally
unramified, the differentials of the elements of `C` generate `Ω[B⁄A]`. -/
theorem FormallyUnramified.span_D_image_range_algebraMap_eq_top {U V : Scheme.{u}} {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra C B] (a : Spec (.of A) ⟶ U)
    (c : Spec (.of C) ⟶ V)
    [FormallyUnramified (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ a)
      (Spec.map (CommRingCat.ofHom (algebraMap C B)) ≫ c))] :
    Submodule.span B (KaehlerDifferential.D A B '' Set.range (algebraMap C B)) = ⊤ := by
  let φ : A ⊗[ℤ] C →ₐ[A] B :=
    Algebra.TensorProduct.lift (Algebra.ofId A B) (algebraMap C B).toIntAlgHom fun _ _ ↦ .all _ _
  algebraize [φ.toRingHom]
  have : IsScalarTower A (A ⊗[ℤ] C) B := .of_algHom φ
  have hφ (x : C) : algebraMap (A ⊗[ℤ] C) B (1 ⊗ₜ x) = algebraMap C B x := by
    simp [RingHom.algebraMap_toAlgebra, φ]
  -- `Spec B ⟶ U × V` factors through `Spec (A ⊗ C)`.
  have : FormallyUnramified (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      prod.lift (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[ℤ] C))) ≫ a)
        (Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := ℤ) (A := A) (B := C)).toRingHom) ≫ c)) := by
    have hA : φ.toRingHom.comp (algebraMap A (A ⊗[ℤ] C)) = algebraMap A B := φ.comp_algebraMap
    have hC : φ.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := A) (B := C)).toRingHom =
          algebraMap C B := by
      ext x
      simp [φ]
    rwa [prod.comp_lift, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hA, hC]
  have := FormallyUnramified.of_comp (Spec.map (CommRingCat.ofHom φ.toRingHom))
    (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[ℤ] C))) ≫ a) (Spec.map
      (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := A) (B := C)).toRingHom) ≫ c))
  have : Algebra.FormallyUnramified (A ⊗[ℤ] C) B :=
    RingHom.formallyUnramified_algebraMap.1 (HasRingHomProperty.Spec_iff.1 this)
  simpa only [hφ, ← Set.range_comp, Function.comp_def] using
    TauCeti.KaehlerDifferential.span_range_D_algebraMap_one_tmul_eq_top_of_formallyUnramified
      ℤ A C B

end AlgebraicGeometry
