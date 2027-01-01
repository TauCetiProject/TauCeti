/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.Bialgebra.ProductIdeal

/-!
# Orbit maps of closed subgroups on coordinate algebras

Let `G = Spec H` be an affine group scheme over a commutative ring `R`, `N ⊆ G` the closed subgroup
defined by a Hopf ideal `I`, and `x` a point of `G` with values in a commutative `R`-algebra `B`.
This file studies the algebra map `H →ₐ[R] B ⊗[R] H ⧸ I` of the morphism `Spec B × N ⟶ G`,
`(b, n) ↦ x b * n`.

## Main definitions

* `CommHopfAlgCat.orbitCoordinateMap`: the algebra map of `(b, n) ↦ x b * n`.

## Main results

* `CommHopfAlgCat.toConv_comp_orbitCoordinateMap`: on points, the map is `(b, n) ↦ x b * n`.
* `CommHopfAlgCat.exists_comp_orbitCoordinateMap_eq_iff`: a point `y` of `G` factors through the map
  exactly when it lies in a coset `x b * N`.
* `CommHopfAlgCat.orbitCoordinateMap_extendPoint_mul`: the effect of translating `x` on the left by
  a point of `G` over `R`.
* `CommHopfAlgCat.orbitCoordinateMap_mk`: for the inclusion of a closed subscheme, the map is
  `TauCeti.Bialgebra.productCoordinateMap`.
-/

public section

open CategoryTheory TensorProduct

universe u v w

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

noncomputable section

variable {R : Type u} [CommRing R] (H : CommHopfAlgCat.{v} R) (I : HopfIdeal R H)

/-- For a point `x` of the affine group scheme `Spec H` with values in `B`, the algebra map of the
morphism `(b, n) ↦ x b * n` from the product of `Spec B` and the subgroup defined by `I`. -/
def orbitCoordinateMap {B : CommAlgCat.{w} R} (x : HopfAlgebra.points (R := R) (H := H) B) :
    H →ₐ[R] B ⊗[R] quotient H I :=
  (Algebra.TensorProduct.map x.ofConv (mkQuotient H I).hom.toAlgHom).comp
    (Bialgebra.comulAlgHom R H)

/-- The orbit coordinate map is the comultiplication followed by the tensor product of the point and
the quotient map. -/
theorem orbitCoordinateMap_def {B : CommAlgCat.{w} R}
    (x : HopfAlgebra.points (R := R) (H := H) B) :
    orbitCoordinateMap H I x =
      (Algebra.TensorProduct.map x.ofConv (mkQuotient H I).hom.toAlgHom).comp
        (Bialgebra.comulAlgHom R H) :=
  (rfl)

/-- The value of the orbit coordinate map at a function on the group. -/
theorem orbitCoordinateMap_apply {B : CommAlgCat.{w} R}
    (x : HopfAlgebra.points (R := R) (H := H) B) (a : H) : orbitCoordinateMap H I x a =
      Algebra.TensorProduct.map x.ofConv (mkQuotient H I).hom.toAlgHom
        (Coalgebra.comul (R := R) a) := by
  rw [orbitCoordinateMap_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]

/-- For the inclusion of a closed subscheme, the orbit coordinate map is the coordinate map of the
product of that subscheme and the subgroup. -/
theorem orbitCoordinateMap_mk (J : Ideal H) :
    orbitCoordinateMap H I (B := CommAlgCat.of R (H ⧸ J))
      (WithConv.toConv (Ideal.Quotient.mkₐ R J)) =
      Bialgebra.productCoordinateMap R J I.toIdeal := by
  rw [orbitCoordinateMap_def, hom_mkQuotient, Bialgebra.Quotient.mkBialgHom_toAlgHom,
    Bialgebra.productCoordinateMap_def]

/-- A point `(b, n)` of the product is sent to `x b * n`. -/
theorem toConv_comp_orbitCoordinateMap {A B : CommAlgCat.{w} R}
    (x : HopfAlgebra.points (R := R) (H := H) B) (f : B ⊗[R] quotient H I →ₐ[R] A) :
    WithConv.toConv (f.comp (orbitCoordinateMap H I x)) =
      HopfAlgebra.mapPoints (H := H)
        (CommAlgCat.ofHom (f.comp Algebra.TensorProduct.includeLeft)) x *
      WithConv.toConv ((f.comp Algebra.TensorProduct.includeRight).comp
        (mkQuotient H I).hom.toAlgHom) := by
  rw [orbitCoordinateMap_def, ← AlgHom.comp_assoc, AlgHom.toConv_comp_comulAlgHom,
    HopfAlgebra.mapPoints_apply, CommAlgCat.hom_ofHom]
  simp only [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight]

/-- A point `y` of the group factors through the orbit coordinate map of `x` exactly when it lies in
the coset `x b * N` for some point `b` of `B`. -/
theorem exists_comp_orbitCoordinateMap_eq_iff {A B : CommAlgCat.{w} R}
    (x : HopfAlgebra.points (R := R) (H := H) B) (y : HopfAlgebra.points (R := R) (H := H) A) :
    (∃ f : B ⊗[R] quotient H I →ₐ[R] A, f.comp (orbitCoordinateMap H I x) = y.ofConv) ↔
      ∃ b : B ⟶ A, (HopfAlgebra.mapPoints (H := H) b x)⁻¹ * y ∈ quotientPointsSubgroup H I A := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨CommAlgCat.ofHom (f.comp Algebra.TensorProduct.includeLeft),
      (mem_quotientPointsSubgroup_iff_exists_mapValue_universalPoint H I A _).2
        ⟨f.comp Algebra.TensorProduct.includeRight, ?_⟩⟩
    rw [eq_inv_mul_iff_mul_eq, AlgHom.mapValue_apply, ofConv_universalPoint,
      ← toConv_comp_orbitCoordinateMap, hf, WithConv.toConv_ofConv]
  · rintro ⟨b, hb⟩
    obtain ⟨r, hr⟩ := (mem_quotientPointsSubgroup_iff_exists_mapValue_universalPoint H I A _).1 hb
    rw [eq_inv_mul_iff_mul_eq, AlgHom.mapValue_apply, ofConv_universalPoint] at hr
    refine ⟨Algebra.TensorProduct.productMap b.hom r, WithConv.toConv_injective ?_⟩
    rw [toConv_comp_orbitCoordinateMap, Algebra.TensorProduct.productMap_left,
      Algebra.TensorProduct.productMap_right, CommAlgCat.ofHom_hom, hr, WithConv.toConv_ofConv]

/-- Left translation of a point by a point over the ground ring composes its orbit coordinate map
with the automorphism of the coordinate algebra given by that translation. -/
theorem orbitCoordinateMap_extendPoint_mul {B : CommAlgCat.{w} R}
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (x : HopfAlgebra.points (R := R) (H := H) B) :
    orbitCoordinateMap H I (HopfAlgebra.extendPoint H B g * x) =
      (orbitCoordinateMap H I x).comp (HopfAlgebra.leftTranslationAlgEquiv g).toAlgHom := by
  have hx : (HopfAlgebra.extendPoint H B g * x).ofConv =
      x.ofConv.comp (HopfAlgebra.leftTranslationAlgEquiv g).toAlgHom := by
    rw [HopfAlgebra.extendPoint_apply, ← AlgHom.mapValue_apply,
      ← HopfAlgebra.toConv_comp_leftTranslationAlgEquiv, WithConv.ofConv_toConv]
  rw [orbitCoordinateMap_def, orbitCoordinateMap_def, hx, AlgHom.comp_assoc,
    ← HopfAlgebra.map_leftTranslationAlgEquiv_id_comp_comulAlgHom, ← AlgHom.comp_assoc,
    ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

end

end CommHopfAlgCat
