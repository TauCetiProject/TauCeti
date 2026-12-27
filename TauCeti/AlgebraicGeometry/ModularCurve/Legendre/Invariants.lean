/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Ell
public import TauCeti.AlgebraicGeometry.ModularCurve.JLine
public import TauCeti.AlgebraicGeometry.ModularCurve.Legendre.Line
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.JLine
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Natural invariants on the Legendre family

Let `2` be invertible in `R`. Every scheme-valued natural invariant of elliptic curves restricts on
the Legendre family to a function of `u = j / 256`, the coordinate on the quotient of the λ-line.
This is the universal property of the `j`-line, read on the Legendre family.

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
local notation "B" => Spec (CommRingCat.of R)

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

/-- The Legendre line covers the `u`-line. -/
private theorem surjective_SpecMap_algebraMap_legendreRing :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap R[X] A))) := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨fun x ↦ isEmptyElim (α := PrimeSpectrum R[X]) x⟩
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := R[X]) (by
    rw [finrank_legendreRing]; decide)
  exact ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩

local notation "L" => (EllObj.mk (Spec (CommRingCat.of A))
  (Spec.map (CommRingCat.ofHom (algebraMap R A))) (legendreCurve R))

/-- The value of a natural invariant on the Legendre family is fixed by every
anharmonic substitution of λ. -/
theorem EllObj.SpecMap_anharmonicGroup_comp_invariant_legendre [Invertible (2 : R)]
    {T : Scheme.{u}}
    (t : ∀ X : EllObj B, X.base ⟶ T) (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W)
    (σ : anharmonicGroup R) :
    Spec.map (CommRingCat.ofHom σ.val.toRingEquiv.toRingHom) ≫ t L =
      t L := by
  let f := Spec.map (CommRingCat.ofHom σ.val.toRingEquiv.toRingHom)
  let s : Spec (.of A) ⟶ B := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let E := legendreCurve R
  have hs : f ≫ s = s :=
    Spec.map_algHom_comp_map_algebraMap (σ.val.restrictScalars R)
  have hj : (E.baseChange f).j = E.j := by
    rw [EllipticCurveGeom.j_baseChange]
    simp only [E, legendreCurve_j]
    rw [Spec.map_appTop_ΓSpecIso_inv]
    apply congrArg ((Scheme.ΓSpecIso (.of A)).inv ·)
    rw [map_mul, map_ofNat]
    -- The concrete category coercion hides the ring hom from simp. Apply the
    -- automorphism's scalar law directly to the remaining factor.
    exact congrArg (256 * ·) (σ.val.commutes X)
  exact (comp_invariant_baseChange t ht E f hs).trans
    (invariant_eq_of_j_eq t ht s hj)

/-- On the Legendre family every scheme-valued natural invariant factors uniquely
through the coordinate `u = j / 256` on the affine line. -/
theorem EllObj.existsUnique_invariant_legendre_desc [Invertible (2 : R)] {T : Scheme.{u}}
    (t : ∀ X : EllObj B, X.base ⟶ T) (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W) :
    ∃! k : Spec (.of R[X]) ⟶ T,
      Spec.map (CommRingCat.ofHom (algebraMap R[X] A)) ≫ k = t L := by
  obtain ⟨k, hk, -⟩ := existsUnique_toJLine_desc R t ht
  refine ⟨Spec.map (CommRingCat.ofHom (compRingHom (256 * X))) ≫ k, ?_, fun l hl ↦ ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (legendreCurve_toJLine R ▸ hk L)
  · have := surjective_SpecMap_algebraMap_legendreRing R
    have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R[X] A))) :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have := Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom (algebraMap R[X] A)))
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap R[X] A))), hl]
    exact ((Category.assoc _ _ _).symm.trans (legendreCurve_toJLine R ▸ hk L)).symm

/-- Every geometric point of the `u`-line lifts to the Legendre line. -/
theorem legendre_geometricPoints_surjective
    (K : Type u) [Field K] [IsAlgClosed K] :
    Function.Surjective (fun f : Spec (.of K) ⟶ Spec (.of A) ↦
      f ≫ Spec.map (CommRingCat.ofHom (algebraMap R[X] A))) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R[X] A))
  have : IsFinite i := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have : Surjective i := surjective_SpecMap_algebraMap_legendreRing R
  exact fun v ↦ (i.exists_comp_eq_iff_mem_range v).mpr (i.surjective _)

end TauCeti.AlgebraicGeometry
