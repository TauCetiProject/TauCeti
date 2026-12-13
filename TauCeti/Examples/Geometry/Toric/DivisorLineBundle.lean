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

private theorem disjoint_projectiveLine_rays :
    Disjoint projectiveLinePositiveRay.toCone.val projectiveLineNegativeRay.toCone.val := by
  rw [toCone_projectiveLinePositiveRay, toCone_projectiveLineNegativeRay, disjoint_iff]
  exact affineRayCone_inf_negativeRayCone

/-- On the positive chart of `ℙ¹`, character weight `0` gives a Cartier frame for `d D₋`. -/
theorem negRayDivisor_cartier_posCone (d : ℤ) :
    ∀ ρ : projectiveLineFan.Ray, ρ.toCone ≤ projectiveLinePositiveRay.toCone →
      (0 : (Fin 1 → ℤ) →+ ℤ) ρ.primitiveGenerator = -negRayDivisor d ρ := by
  intro ρ hρ
  rcases projectiveLineFan_ray_eq_or ρ with rfl | rfl
  · simp
  · exact (Fan.Ray.toCone_ne_bot _ _ (disjoint_projectiveLine_rays.symm.eq_bot_of_le hρ)).elim

/-- On the negative chart of `ℙ¹`, character weight `d` gives a Cartier frame for `d D₋`. -/
theorem negRayDivisor_cartier_negCone (d : ℤ) :
    ∀ ρ : projectiveLineFan.Ray, ρ.toCone ≤ projectiveLineNegativeRay.toCone →
      (d • Pi.evalAddMonoidHom (fun _ : Fin 1 ↦ ℤ) 0) ρ.primitiveGenerator =
        -negRayDivisor d ρ := by
  intro ρ hρ
  rcases projectiveLineFan_ray_eq_or ρ with rfl | rfl
  · exact (Fan.Ray.toCone_ne_bot _ _ (disjoint_projectiveLine_rays.eq_bot_of_le hρ)).elim
  · simp

/-- On the overlap of the ray charts of `ℙ¹`, passing from the frame of weight `0` on the
positive chart to the frame of weight `d` on the negative chart multiplies by `t^(-d)`. -/
theorem cartierTransitionUnit_projectiveLine_negRayDivisor (R : Type*) [CommSemiring R] (d : ℤ) :
    mapDomain Subtype.val
        (Fan.cartierTransitionUnit R (negRayDivisor_cartier_posCone d)
          (negRayDivisor_cartier_negCone d) :
          affineChartRing R projectiveLineFan.lattice
            (projectiveLinePositiveRay.toCone ⊓ projectiveLineNegativeRay.toCone).val) =
      single (-(d • Pi.evalAddMonoidHom (fun _ : Fin 1 ↦ ℤ) 0)) (1 : R) := by
  simp [AddMonoidAlgebra.mapDomain_single]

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

example (R : Type) [CommRing R] :
    (𝟙_ (projectiveLineFan.finiteFanScheme R).Modules) ≅ projectiveLineFan.divisorSheaf R 0 :=
  projectiveLineFan.divisorSheafZeroIso R

end TauCeti.Examples.DivisorLineBundle
