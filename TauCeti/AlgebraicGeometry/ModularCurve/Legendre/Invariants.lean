/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.JLine
public import TauCeti.AlgebraicGeometry.ModularCurve.Legendre.Line
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# The `j`-invariant of the Legendre family

The Legendre curve `y² = x (x - 1) (x - λ)` over the λ-line, for a ring `R` in which `2` is
invertible, has `j`-invariant `j = 256 u`, where `u = (λ² - λ + 1)³ / (λ² (λ - 1)²)`. Hence its
classifying morphism to the `j`-line `Spec R[j]` is the projection to the `u`-line followed by the
rescaling `j = 256 u`. Every geometric point of the `u`-line lifts to the λ-line.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 8.2.1.
* J. Igusa, *Fiber systems of Jacobian varieties III*, §2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Polynomial WeierstrassCurve

namespace TauCeti.AlgebraicGeometry

open LegendreRing

universe u

variable (R : Type u) [CommRing R]

local notation "A" => LegendreRing R

/-- The Legendre curve over the λ-line. -/
noncomputable def legendreCurve [Invertible (2 : R)] : EllipticCurveGeom (Spec (.of A)) :=
  (freyCurve (1 : A) (-lambda R)).toEllipticCurveGeom

/-- The Weierstrass model of the Legendre family has roots 0, 1 and λ. -/
theorem legendreCurve_def [Invertible (2 : R)] :
    legendreCurve R = (freyCurve (1 : A) (-lambda R)).toEllipticCurveGeom :=
  (rfl)

/-- The j-invariant of the Legendre family is 256 times the quotient coordinate. -/
@[simp] theorem legendreCurve_j [Invertible (2 : R)] :
    (legendreCurve R).j = (Scheme.ΓSpecIso (.of A)).inv (256 * algebraMap R[X] A X) := by
  rw [legendreCurve_def, j_toEllipticCurveGeom, freyCurve_one_neg_lambda_j]

/-- The classifying morphism of the Legendre family is the projection to the `u`-line, followed by
the rescaling `j = 256 u`. -/
theorem legendreCurve_toJLine [Invertible (2 : R)] :
    (legendreCurve R).toJLine (Spec.map (CommRingCat.ofHom (algebraMap R A))) =
      Spec.map (CommRingCat.ofHom (algebraMap R[X] A)) ≫
        Spec.map (CommRingCat.ofHom (compRingHom (256 * X))) := by
  apply Scheme.Hom.ext_toSpecPolynomial
  · rw [EllipticCurveGeom.toJLine_comp_SpecMap_C, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    simp [IsScalarTower.algebraMap_apply R R[X] A]
  · rw [EllipticCurveGeom.toJLine_appTop, eval₂_X, legendreCurve_j, ← Spec.map_comp,
      Spec.map_appTop_ΓSpecIso_inv]
    simp [map_ofNat (algebraMap R[X] A)]

/-- Every geometric point of the `u`-line lifts to the Legendre line. -/
theorem legendre_geometricPoints_surjective
    (K : Type u) [Field K] [IsAlgClosed K] :
    Function.Surjective (fun f : Spec (.of K) ⟶ Spec (.of A) ↦
      f ≫ Spec.map (CommRingCat.ofHom (algebraMap R[X] A))) := by
  rcases subsingleton_or_nontrivial R with h | h
  · intro v
    exact IsEmpty.elim (inferInstanceAs (IsEmpty (PrimeSpectrum R[X]))) (v default)
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := R[X]) (by
    rw [finrank_legendreRing]; decide)
  let i := Spec.map (CommRingCat.ofHom (algebraMap R[X] A))
  have : IsFinite i := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have : Surjective i := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  exact fun v ↦ (i.exists_comp_eq_iff_mem_range v).mpr (i.surjective _)

end TauCeti.AlgebraicGeometry
