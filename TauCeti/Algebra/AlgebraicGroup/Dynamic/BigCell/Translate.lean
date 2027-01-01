/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
public import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion

/-!
# Translates of the dynamic big cell

Let `λ` be a cocharacter of an affine group `G` over a commutative ring `R`, and let `g ∈ G(R)`.
Multiplication `U_G(-λ) × Z_G(λ) × U_G(λ) → G` followed by left translation by `g` is the morphism
`(v, z, u) ↦ g v z u`. This file records its points with values in every commutative `R`-algebra,
and that it is an open immersion if `G` is smooth.

## Main declarations

* `BialgHom.translatedBigCellCoordinateMap`: the coordinate morphism of `(v, z, u) ↦ g v z u`.
* `BialgHom.exists_comp_translatedBigCellCoordinateMap_eq_iff`: a point of `G` factors through it
  exactly when it is a product `g v z u`.
* `BialgHom.isOpenImmersion_specMap_translatedBigCellCoordinateMap`: it is an open immersion if `G`
  is smooth.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Cocharacter TauCeti.HopfAlgebra WithConv

universe u v

namespace BialgHom

variable {R : Type v} {H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] R))

/-- The coordinate morphism of the translate `(v, z, u) ↦ g v z u` of the multiplication map
`U_G(-λ) × Z_G(λ) × U_G(λ) → G` by a rational point `g` of `G`. -/
noncomputable def translatedBigCellCoordinateMap : H →ₐ[R] l.TripleBigCellRing :=
  l.tripleBigCellCoordinateMap.comp (leftTranslationAlgEquiv g).toAlgHom

/-- The coordinate morphism of `(v, z, u) ↦ g v z u` is that of left translation by `g`, followed by
that of `(v, z, u) ↦ v z u`. -/
theorem translatedBigCellCoordinateMap_def :
    l.translatedBigCellCoordinateMap g =
      l.tripleBigCellCoordinateMap.comp (leftTranslationAlgEquiv g).toAlgHom :=
  (rfl)

/-- Translation by the identity does not change the big cell. -/
@[simp]
theorem translatedBigCellCoordinateMap_one :
    l.translatedBigCellCoordinateMap 1 = l.tripleBigCellCoordinateMap := by
  ext x
  simp [translatedBigCellCoordinateMap_def]

/-- Composing a point of the product with the translated coordinate morphism multiplies the
corresponding point of the big cell by `g` on the left. -/
theorem toConv_comp_translatedBigCellCoordinateMap {A : Type*} [CommRing A] [Algebra R A]
    (f : l.TripleBigCellRing →ₐ[R] A) :
    toConv (f.comp (l.translatedBigCellCoordinateMap g)) =
      AlgHom.mapValue (Algebra.ofId R A) g * toConv (f.comp l.tripleBigCellCoordinateMap) := by
  rw [translatedBigCellCoordinateMap_def, ← AlgHom.comp_assoc]
  exact toConv_comp_leftTranslationAlgEquiv g (toConv (f.comp l.tripleBigCellCoordinateMap))

/-- **The points of a translate of the big cell.** A point of `G` factors through the translate by
`g` exactly when it is a product `g v z u` with `v ∈ U_G(-λ)`, `z ∈ Z_G(λ)` and `u ∈ U_G(λ)`. -/
theorem exists_comp_translatedBigCellCoordinateMap_eq_iff {A : Type*} [CommRing A] [Algebra R A]
    {x : H →ₐ[R] A} :
    (∃ f : l.TripleBigCellRing →ₐ[R] A, f.comp (l.translatedBigCellCoordinateMap g) = x) ↔
      ∃ v ∈ unipotent A l.oppositeCocharacter, ∃ z ∈ levi A l, ∃ u ∈ unipotent A l,
        AlgHom.mapValue (Algebra.ofId R A) g * (v * z * u) = toConv x := by
  have h := l.exists_comp_tripleBigCellCoordinateMap_eq_iff
    (g := ((AlgHom.mapValue (Algebra.ofId R A) g)⁻¹ * toConv x).ofConv)
  simp only [toConv_ofConv, eq_inv_mul_iff_mul_eq] at h
  refine .trans (exists_congr fun f ↦ toConv_injective.eq_iff.symm.trans ?_) h
  rw [toConv_comp_translatedBigCellCoordinateMap, ← eq_inv_mul_iff_mul_eq,
    ← ofConv_injective.eq_iff, ofConv_toConv]

/-- **The translates of the big cell are open**: for a smooth affine group `G` over a commutative
ring, `(v, z, u) ↦ g v z u` is an open immersion `U_G(-λ) × Z_G(λ) × U_G(λ) → G`. -/
instance isOpenImmersion_specMap_translatedBigCellCoordinateMap [Algebra.Smooth R H] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (S := l.TripleBigCellRing)
      (l.translatedBigCellCoordinateMap g).toRingHom)) := by
  have h : CommRingCat.ofHom (S := l.TripleBigCellRing)
      (l.translatedBigCellCoordinateMap g).toRingHom =
        (leftTranslationAlgEquiv g).toRingEquiv.toCommRingCatIso.hom ≫
          CommRingCat.ofHom (S := l.TripleBigCellRing) l.tripleBigCellCoordinateMap.toRingHom := by
    ext x
    simp [translatedBigCellCoordinateMap_def]
  have := l.isOpenImmersion_specMap_tripleBigCellCoordinateMap
  rw [h, Spec.map_comp]
  infer_instance

end BialgHom
