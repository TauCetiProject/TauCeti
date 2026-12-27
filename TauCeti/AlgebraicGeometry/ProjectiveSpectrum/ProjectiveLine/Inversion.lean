/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import TauCeti.AlgebraicGeometry.Morphisms.Dominant.AffineChart
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Coordinate.Map

/-!
# The inversion of the projective line

Over a commutative ring `R`, exchanging the two coordinates of `R²` defines an automorphism
`[x₀ : x₁] ↦ [x₁ : x₀]` of the projective line `ℙ¹_R = Proj (Sym R²)`, the inversion. It exchanges
the two standard affine charts, sending the point with affine coordinate `a` in one chart to the
point with affine coordinate `a` in the other, and it is an involution. Over a domain it pulls the
rational function `X₁ / X₀` back to its inverse `X₀ / X₁`: on rational functions it is `x ↦ 1 / x`.

## Main declarations

* `TauCeti.AlgebraicGeometry.projectiveLine.coordSwap`: the exchange of the two coordinates of
  `R²`.
* `TauCeti.AlgebraicGeometry.projectiveLine.inversion`: the automorphism `[x₀ : x₁] ↦ [x₁ : x₀]`
  of `ℙ¹_R`.
* `TauCeti.AlgebraicGeometry.projectiveLine.polynomialPoint_comp_inversion`: it exchanges the two
  polynomial charts.
* `TauCeti.AlgebraicGeometry.projectiveLine.inversion_hom_comp_inversion_hom`: it is an
  involution.
* `TauCeti.AlgebraicGeometry.projectiveLine.functionFieldMap_inversion_coordinateFunction`: over a
  domain, it pulls the affine coordinate `x = X₁ / X₀` back to `x⁻¹`.
-/

public section

open CategoryTheory HomogeneousLocalization
open TauCeti.SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry Polynomial

universe u

variable (R : Type u) [CommRing R]

local notation "𝒜" => homogeneousSubmodule R (Fin 2 → R)

/-- The exchange `(m₀, m₁) ↦ (m₁, m₀)` of the two coordinates of `R²`. -/
noncomputable def coordSwap : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
  LinearEquiv.funCongrLeft R R (Equiv.swap 0 1)

/-- The coordinate exchange reads a coordinate from the other index. -/
@[simp]
lemma coordSwap_apply (m : Fin 2 → R) (i : Fin 2) : coordSwap R m i = m i.rev := by
  rw [coordSwap, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  fin_cases i <;> simp

/-- The coordinate exchange is its own inverse. -/
@[simp]
lemma coordSwap_symm : (coordSwap R).symm = coordSwap R := by
  rw [coordSwap, LinearEquiv.funCongrLeft_symm, Equiv.symm_swap]

/-- **The inversion of the projective line**, `[x₀ : x₁] ↦ [x₁ : x₀]`: the automorphism of
`ℙ¹_R` given by exchanging the two homogeneous coordinates. -/
noncomputable def inversion : projectiveLine R ≅ projectiveLine R :=
  Proj.symmetricAlgebraMapIso R (coordSwap R)

/-- The inversion preserves the structure morphism to the coefficient scheme. -/
@[reassoc]
lemma inversion_hom_over :
    (inversion R).hom ≫ (projectiveLine R ↘ Spec (.of R)) = projectiveLine R ↘ Spec (.of R) := by
  simpa only [inversion, SymmetricAlgebra.over_eq_projToSpec] using
    Proj.symmetricAlgebraMapIso_hom_projToSpec R (coordSwap R)

instance : (inversion R).hom.IsOver (Spec (.of R)) :=
  ⟨inversion_hom_over R⟩

/-- **The inversion is an involution**: its inverse is itself. -/
@[simp]
lemma inversion_symm : (inversion R).symm = inversion R := by
  rw [inversion, ← Proj.symmetricAlgebraMapIso_symm, coordSwap_symm]

/-- The inverse of the inversion is the inversion. -/
@[simp]
lemma inversion_inv : (inversion R).inv = (inversion R).hom :=
  congrArg Iso.hom (inversion_symm R)

/-- The inversion composed with itself is the identity. -/
@[reassoc (attr := simp)]
lemma inversion_hom_comp_inversion_hom : (inversion R).hom ≫ (inversion R).hom = 𝟙 _ := by
  simpa only [inversion_inv] using (inversion R).inv_hom_id

variable {A : Type u} [CommRing A]

/-- The coordinate exchange moves the normalized coordinates of the point with affine coordinate
`a` in the chart `D₊(Xᵢ)` to those of the point with affine coordinate `a` in the other chart. -/
lemma pointCoordinates_comp_coordSwap (f : R →+* A) (i : Fin 2) (a : A) :
    (pointCoordinates R f i a).comp
        (_root_.SymmetricAlgebra.gradedMap R (coordSwap R).toLinearMap).toRingHom =
      pointCoordinates R f i.rev a := by
  ext r
  · simp [pointCoordinates_algebraMap]
  · simp only [RingHom.comp_apply, _root_.SymmetricAlgebra.gradedMap_toRingHom,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.SymmetricAlgebra.map_apply_ι,
      pointCoordinates_ι, LinearEquiv.coe_toLinearMap, coordSwap_apply, Fin.rev_rev]

/-- **The inversion exchanges the two charts**: it sends the point with affine coordinate `a` in
the chart `D₊(Xᵢ)` to the point with affine coordinate `a` in the other chart. -/
@[reassoc]
lemma polynomialPoint_comp_inversion (f : R →+* A) (i : Fin 2) (a : A) :
    polynomialPoint R f i a ≫ (inversion R).hom = polynomialPoint R f i.rev a := by
  rw [inversion, Proj.symmetricAlgebraMapIso_hom, polynomialPoint_eq_fromGlobalSections,
    Proj.fromOfGlobalSections_map]
  simp only [RingHom.comp_assoc, pointCoordinates_comp_coordSwap]
  exact (polynomialPoint_eq_fromGlobalSections R _ i.rev _).symm

/-- The inversion carries the polynomial chart of `D₊(Xᵢ)` to that of the other chart. -/
@[reassoc]
lemma polynomialChartι_comp_inversion (i : Fin 2) :
    polynomialChartι R i ≫ (inversion R).hom = polynomialChartι R i.rev := by
  rw [← polynomialPoint_X, polynomialPoint_comp_inversion, polynomialPoint_X]

/-! ### The inversion on rational functions -/

section FunctionField

variable [IsDomain R]

/-- The function `X` of the chart ring `R[X]` of `D₊(Xᵢ)` and the affine coordinate of that chart
have the same germ in the function field. -/
private lemma germToFunctionField_chartSectionsEquiv_symm_X (i : Fin 2) :
    (projectiveLine R).germToFunctionField (awayι R i ''ᵁ ⊤)
        (((awayι R i).appIso ⊤).inv ((Scheme.ΓSpecIso _).inv ((awayEquivPolynomial R i).symm X))) =
      (projectiveLine R).germToFunctionField (Proj.basicOpen 𝒜 (coord R i))
        (affineCoordinate R i) := by
  have h : ((awayι R i).appIso ⊤).inv ((Scheme.ΓSpecIso _).inv ((awayEquivPolynomial R i).symm X)) =
      (chartSectionsEquiv R i).symm X := by
    apply (chartSectionsEquiv R i).injective
    rw [RingEquiv.apply_symm_apply, chartSectionsEquiv_apply, Iso.inv_hom_id_apply,
      Iso.inv_hom_id_apply, AlgEquiv.apply_symm_apply]
  rw [h, chartSectionsEquiv_symm_X_eq_affineCoordinate]
  exact TopCat.Presheaf.germ_res_apply (projectiveLine R).presheaf
    (eqToHom (image_awayι_top R i)) _ _ _

/-- **The inversion acts on rational functions by `x ↦ 1 / x`**: over a domain, it pulls the affine
coordinate `x = X₁ / X₀` of the projective line back to `x⁻¹ = X₀ / X₁`. -/
@[simp]
theorem functionFieldMap_inversion_coordinateFunction :
    (inversion R).hom.functionFieldMap (coordinateFunction R) = (coordinateFunction R)⁻¹ := by
  -- on the standard charts, the inversion is the identification of both chart rings with `R[X]`
  let φ : CommRingCat.of (Away 𝒜 (coord R 0)) ⟶ CommRingCat.of (Away 𝒜 (coord R 1)) :=
    (awayEquivPolynomial R 0).toRingEquiv.toCommRingCatIso.hom ≫
      (awayEquivPolynomial R 1).toRingEquiv.toCommRingCatIso.inv
  have hφ : awayι R 1 ≫ (inversion R).hom = Spec.map φ ≫ awayι R 0 := by
    have h := polynomialChartι_comp_inversion R 1
    rw [show (1 : Fin 2).rev = 0 from rfl, polynomialChartι_def, polynomialChartι_def,
      Category.assoc] at h
    rw [Spec.map_comp, Category.assoc, ← h, ← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id,
      Spec.map_id, Category.id_comp]
  have key := Scheme.Hom.functionFieldMap_germToFunctionField_of_comp_eq (inversion R).hom
    (awayι R 1) (awayι R 0) φ hφ ((awayEquivPolynomial R 0).symm X)
  have hφX : φ ((awayEquivPolynomial R 0).symm X) = (awayEquivPolynomial R 1).symm X := by
    simp [φ, -awayEquivPolynomial_symm_X]
  rw [hφX, germToFunctionField_chartSectionsEquiv_symm_X,
    germToFunctionField_chartSectionsEquiv_symm_X, germToFunctionField_affineCoordinate_zero,
    germToFunctionField_affineCoordinate_one] at key
  exact key

end FunctionField

end TauCeti.AlgebraicGeometry.projectiveLine
