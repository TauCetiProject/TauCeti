/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.ComoduleAlgebra

/-!
# Inflation between affine quotients

For an equivariant map of coordinate algebras `A → B`, restriction to coinvariants gives
a morphism `Spec B // G ⟶ Spec A // G`. This morphism commutes with the quotient projections.
It preserves identities and reverses the order of composition of coordinate maps.

For inclusions of finite-wild pieces the coordinate maps point from the larger piece to
the smaller one. Thus inflation on the quotients points from the smaller piece to the larger.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.ComoduleAlgebra.AffineQuotient

universe u

variable {R : Type*} {H A B C : Type u} [CommRing R] [CommRing H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommRing B] [Algebra R B] [ComoduleAlgebra R H B]
  [CommRing C] [Algebra R C] [ComoduleAlgebra R H C]

variable (φ : A →ₐ[R] B)
  (hφ : ∀ a : A, Comodule.coact (R := R) (C := H) (φ a) =
    Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))

/-- The morphism of affine quotients induced by an equivariant algebra map. -/
noncomputable def map : quotient R H B ⟶ quotient R H A :=
  Spec.map (CommRingCat.ofHom (coinvariantsMap φ hφ).toRingHom)

/-- The map on affine quotients is the spectrum of the restriction to coinvariants. -/
theorem map_def : map φ hφ = Spec.map (CommRingCat.ofHom (coinvariantsMap φ hφ).toRingHom) :=
  (rfl)

/-- The quotient projection is natural for equivariant algebra maps. -/
@[reassoc (attr := simp)]
theorem projection_map :
    projection R H B ≫ map φ hφ =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ projection R H A := by
  rw [map_def, projection_def, projection_def, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  exact coe_coinvariantsMap φ hφ a

/-- The identity on coordinates gives the identity on the quotient. -/
@[simp]
theorem map_id :
    map (H := H) (AlgHom.id R A) (by intro a; simp) = 𝟙 (quotient R H A) := by
  apply hom_ext
  rw [projection_map, Category.comp_id]
  change Spec.map (𝟙 (CommRingCat.of A)) ≫ _ = _
  rw [Spec.map_id, Category.id_comp]

/-- Composition of equivariant maps on coordinates reverses on affine quotients. -/
theorem map_comp (ψ : B →ₐ[R] C)
    (hψ : ∀ b : B, Comodule.coact (R := R) (C := H) (ψ b) =
      Algebra.TensorProduct.map ψ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) b))
    : map (H := H) (ψ.comp φ) (by
        intro a
        rw [AlgHom.comp_apply, hψ, hφ]
        have e := Algebra.TensorProduct.map_comp ψ φ (AlgHom.id R H) (AlgHom.id R H)
        rw [AlgHom.id_comp] at e
        rw [e, AlgHom.comp_apply]) = map ψ hψ ≫ map φ hφ := by
  apply hom_ext
  rw [projection_map, projection_map_assoc, projection_map, ← Category.assoc, ← Spec.map_comp]
  rfl

end TauCeti.ComoduleAlgebra.AffineQuotient
