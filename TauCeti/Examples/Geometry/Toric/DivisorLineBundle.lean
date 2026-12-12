/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.LineBundle

/-!
# Examples: toric divisor line bundles on the projective line

Checks on `TauCeti.Toric.projectiveLineFan` verifying the algebraic behavior of
`TauCeti.Toric.Fan.cartierTransitionUnit`,
`TauCeti.Toric.Fan.isInvertible_divisorSheaf_of_isRegular`,
`TauCeti.Toric.Fan.divisorInvertibleSheaf`, and `TauCeti.Toric.Fan.divisorSheafZeroIso` for
`O(d D₋)` and `O(0)` on `ℙ¹`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory AddMonoidAlgebra TauCeti.Toric

namespace TauCeti.Examples.DivisorLineBundle

/-- The invariant divisor `d D₋` on `ℙ¹` supported at the negative ray `∞`. -/
def negRayDivisor (d : ℤ) (ρ : projectiveLineFan.Ray) : ℤ := by
  classical exact if ρ = projectiveLineNegativeRay then d else 0

@[simp]
theorem negRayDivisor_positive (d : ℤ) : negRayDivisor d projectiveLinePositiveRay = 0 := by
  classical simp [negRayDivisor, projectiveLinePositiveRay_ne_negativeRay]

@[simp]
theorem negRayDivisor_negative (d : ℤ) : negRayDivisor d projectiveLineNegativeRay = d := by
  classical simp [negRayDivisor]

/-- The positive affine chart cone of `ℙ¹`. -/
abbrev posCone : projectiveLineFan.cones :=
  ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩

/-- The negative affine chart cone of `ℙ¹`. -/
abbrev negCone : projectiveLineFan.cones :=
  ⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩

private theorem not_negativeRay_le_posCone :
    ¬ projectiveLineNegativeRay.toCone ≤ posCone := by
  intro h
  have hmem : (-(1 : Fin 1 → ℝ)) ∈ (affineRayCone : PointedCone ℝ (Fin 1 → ℝ)) :=
    h (by rw [toCone_projectiveLineNegativeRay, mem_negativeRayCone_iff]; norm_num)
  rw [mem_affineRayCone_iff] at hmem
  norm_num at hmem

private theorem not_positiveRay_le_negCone :
    ¬ projectiveLinePositiveRay.toCone ≤ negCone := by
  intro h
  have hmem : (1 : Fin 1 → ℝ) ∈ (negativeRayCone : PointedCone ℝ (Fin 1 → ℝ)) :=
    h (by rw [toCone_projectiveLinePositiveRay, mem_affineRayCone_iff]; norm_num)
  rw [mem_negativeRayCone_iff] at hmem
  norm_num at hmem

/-- On the positive chart of `ℙ¹`, character weight `0` gives a Cartier frame for `d D₋`. -/
theorem negRayDivisor_cartier_posCone (d : ℤ) :
    ∀ ρ : projectiveLineFan.Ray, ρ.toCone ≤ posCone →
      (0 : (Fin 1 → ℤ) →+ ℤ) ρ.primitiveGenerator = -negRayDivisor d ρ := by
  intro ρ hρ
  rcases projectiveLineFan_ray_eq_or ρ with rfl | rfl
  · simp
  · exact absurd hρ not_negativeRay_le_posCone

/-- On the negative chart of `ℙ¹`, character weight `d` gives a Cartier frame for `d D₋`. -/
theorem negRayDivisor_cartier_negCone (d : ℤ) :
    ∀ ρ : projectiveLineFan.Ray, ρ.toCone ≤ negCone →
      (d • Pi.evalAddMonoidHom (fun _ : Fin 1 ↦ ℤ) 0) ρ.primitiveGenerator =
        -negRayDivisor d ρ := by
  intro ρ hρ
  rcases projectiveLineFan_ray_eq_or ρ with rfl | rfl
  · exact absurd hρ not_positiveRay_le_negCone
  · simp

/-- On the overlap `posCone ⊓ negCone` of `ℙ¹`, passing from the positive-chart frame of weight `0`
to the negative-chart frame of weight `d` is multiplication by `t^(-d)`. -/
theorem cartierTransitionUnit_projectiveLine_negRayDivisor (R : Type*) [CommSemiring R] (d : ℤ) :
    mapDomain Subtype.val
        (Fan.cartierTransitionUnit R (negRayDivisor_cartier_posCone d)
          (negRayDivisor_cartier_negCone d) :
          affineChartRing R projectiveLineFan.lattice (posCone ⊓ negCone).val) =
      single (-(d • Pi.evalAddMonoidHom (fun _ : Fin 1 ↦ ℤ) 0)) (1 : R) := by
  simp

/-- Every integer invariant divisor on `ℙ¹` defines an invertible sheaf over any base ring `R`. -/
theorem isInvertible_divisorSheaf_projectiveLine (R : Type) [CommRing R]
    (a : projectiveLineFan.Ray → ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (projectiveLineFan.finiteFanScheme R) (projectiveLineFan.divisorSheaf R a) :=
  projectiveLineFan.isInvertible_divisorSheaf_of_isRegular R isRegular_projectiveLineFan a

/-- The packaged line bundle `O(d D₋)` on `ℙ¹` over any commutative ring `R`. -/
def negRayInvertibleSheaf (R : Type) [CommRing R] (d : ℤ) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf (projectiveLineFan.finiteFanScheme R) := by
  haveI := isInvertible_divisorSheaf_projectiveLine R (negRayDivisor d)
  exact projectiveLineFan.divisorInvertibleSheaf R (negRayDivisor d)

/-- The divisor `D = 0` on `ℙ¹` recovers the trivial line bundle `𝒪_{ℙ¹}`. -/
def projectiveLineDivisorSheafZeroIso (R : Type) [CommRing R] :
    (𝟙_ (projectiveLineFan.finiteFanScheme R).Modules) ≅ projectiveLineFan.divisorSheaf R 0 :=
  projectiveLineFan.divisorSheafZeroIso R

end TauCeti.Examples.DivisorLineBundle
