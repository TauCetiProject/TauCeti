/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AffineSection
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
public import TauCeti.AlgebraicGeometry.GoodReduction.Subscheme
import TauCeti.AlgebraicGeometry.GoodReduction.GroupScheme
import TauCeti.AlgebraicGeometry.GoodReduction.Sections

/-!
# Good reduction of pairs of points on an elliptic curve

Let `E` be an elliptic curve over an integral scheme `S`, and `E'` its base change along a
scheme-theoretically dominant `j : T ⟶ S`, for instance the generic fibre. For two different points
`P` and `Q` of `E` over `S`, with base changes `P'` and `Q'`, the closed subscheme `{P'} ⊔ {Q'}` of
`E'` has good reduction at `s` exactly when `P` and `Q` have different values at `s`
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.hasGoodReductionAt_ker_inf_ker_iff`).

For `Q = P⁻¹`, in the multiplicative notation for the group of points, and `P` not killed by `2`,
the subscheme `{P'} ⊔ {P'⁻¹}` has good reduction at `s` exactly when `P ^ 2` does not meet the zero
section at `s`, that is, when the reduction of `P` at `s` is not killed by `2`
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.hasGoodReductionAt_ker_inf_ker_inv_iff`). This is
the case of an elliptic curve of the criterion for separated group schemes,
`TauCeti.GroupScheme.hasGoodReductionAt_ker_inf_ker_inv_iff`. Here `E` is an elliptic curve over all
of `S`, so a point `P` with `P ^ 2 ≠ 1` whose reduction at `s` is killed by `2` gives a closed
subscheme with bad reduction at `s` of an elliptic curve with good reduction there.

Let `W` be an elliptic Weierstrass curve over a Noetherian domain `R`, and `φ : R →+* R'` an
injective homomorphism, for instance the inclusion into the fraction field. For two different points
`(x, y)` and `(x', y')` of `W` with coordinates in `R`, the closed subscheme
`{(x, y)} ⊔ {(x', y')}` of the curve of `W.map φ` has good reduction at a prime `s` of `R` exactly
when the two points are not congruent modulo `s`
(`WeierstrassCurve.hasGoodReductionAt_ker_affineSection_inf_ker_affineSection_iff`). This follows
from the first criterion, since the two points have the same value at `s` exactly when they are
congruent modulo `s` (`WeierstrassCurve.affineSection_left_apply_eq_iff`).

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §2.5, pp. 55–56 (schematic closures over a Dedekind base).
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S T : Scheme.{u}} {E : EllipticCurveGeom S} {E' : EllipticCurveGeom T}
  {g : E'.carrier ⟶ E.carrier} {j : T ⟶ S}

section Pair

variable [IsIntegral S] [IsSchemeTheoreticallyDominant j]
  (hg : IsPullback g E'.structureMap E.structureMap j) (h0 : E'.zero ≫ g = j ≫ E.zero)

/-- **Good reduction of a pair of points of an elliptic curve.** Let `E` be an elliptic curve over
an integral scheme `S`, and `E'` its base change along a scheme-theoretically dominant `j : T ⟶ S`.
For two different points `P` and `Q` of `E` over `S`, the closed subscheme `{P'} ⊔ {Q'}` of `E'`,
given by the base changes of `P` and `Q`, has good reduction at `s` exactly when `P` and `Q` have
different values at `s`. -/
theorem hasGoodReductionAt_ker_inf_ker_iff {P Q : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hPQ : P ≠ Q)
    [LocallyOfFinitePresentation ((((pointsPullback hg h0 P).left.ker ⊓
      (pointsPullback hg h0 Q).left.ker).map g).subschemeι ≫ E.structureMap)] {s : S} :
    ((pointsPullback hg h0 P).left.ker ⊓ (pointsPullback hg h0 Q).left.ker).HasGoodReductionAt
      E.structureMap g s ↔ P.left s ≠ Q.left s :=
  Scheme.IdealSheafData.hasGoodReductionAt_ker_inf_ker_iff (S := S) (left_comp_structureMap P)
    (left_comp_structureMap Q) (fun h ↦ hPQ (Over.OverMorphism.ext h))
    (pointsPullback_left_comp hg h0 P) (pointsPullback_left_comp hg h0 Q)

/-- **Good reduction of `{P} ⊔ {-P}`.** Let `E` be an elliptic curve over an integral scheme `S`,
`E'` its base change along a scheme-theoretically dominant `j : T ⟶ S`, and `P` a point of `E` over
`S` that is not killed by `2`. The closed subscheme `{P'} ⊔ {P'⁻¹}` of `E'`, given by the base
change `P'` of `P`, has good reduction at `s` exactly when `P ^ 2` does not meet the zero section
at `s`. -/
theorem hasGoodReductionAt_ker_inf_ker_inv_iff {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hP : P ^ 2 ≠ 1)
    [LocallyOfFinitePresentation ((((pointsPullback hg h0 P).left.ker ⊓
      (pointsPullback hg h0 P)⁻¹.left.ker).map g).subschemeι ≫ E.structureMap)] {s : S} :
    ((pointsPullback hg h0 P).left.ker ⊓ (pointsPullback hg h0 P)⁻¹.left.ker).HasGoodReductionAt
      E.structureMap g s ↔ (P ^ 2).left s ≠ E.zero s := by
  have hinv : (pointsPullback hg h0 P)⁻¹.left ≫ g = j ≫ P⁻¹.left := by
    rw [← map_inv, pointsPullback_left_comp]
  have hs : (1 : 𝟙_ (Over S) ⟶ Over.mk E.structureMap).left s = E.zero s := by
    simp [hom_one_left]
  -- the structure morphism of `E`, as that of the group scheme `Over.mk E.structureMap`
  have : LocallyOfFinitePresentation ((((pointsPullback hg h0 P).left.ker ⊓
      (pointsPullback hg h0 P)⁻¹.left.ker).map g).subschemeι ≫ (Over.mk E.structureMap).hom) := ‹_›
  rw [← hs]
  exact GroupScheme.hasGoodReductionAt_ker_inf_ker_inv_iff (G := Over.mk E.structureMap) hP
    (pointsPullback_left_comp hg h0 P) hinv

end Pair

end TauCeti.AlgebraicGeometry.EllipticCurveGeom

namespace WeierstrassCurve

open TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic] {x y x' y' : R}

/-- **Good reduction of a pair of points with integral coordinates.** Let `W` be an elliptic
Weierstrass curve over a Noetherian domain `R`, and `φ : R →+* R'` injective, for instance the
inclusion into the fraction field. For two different points `(x, y)` and `(x', y')` of `W` over `R`,
the closed subscheme `{(x, y)} ⊔ {(x', y')}` of the curve of `W.map φ` has good reduction at a prime
`s` exactly when the two points are not congruent modulo `s`. -/
theorem hasGoodReductionAt_ker_affineSection_inf_ker_affineSection_iff [IsDomain R]
    [IsNoetherianRing R] {R' : Type u} [CommRing R'] (φ : R →+* R') (hφ : Function.Injective φ)
    (h : W.toAffine.Equation x y) (h' : W.toAffine.Equation x' y') (hne : ¬(x = x' ∧ y = y'))
    {s : Spec (.of R)} :
    (((W.map φ).affineSection (h.map φ)).left.ker ⊓
      ((W.map φ).affineSection (h'.map φ)).left.ker).HasGoodReductionAt
        W.toEllipticCurveGeom.structureMap
        ((toEllipticCurveGeomIso (W.map φ)).hom ≫ W.projModelBaseChange φ ≫
          (toEllipticCurveGeomIso W).inv) s ↔
      ¬(x - x' ∈ s.asIdeal ∧ y - y' ∈ s.asIdeal) := by
  have : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom φ)) :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr hφ
  have key := EllipticCurveGeom.hasGoodReductionAt_ker_inf_ker_iff
    (W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ)
    (W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ)
    (P := W.affineSection h) (Q := W.affineSection h')
    (fun e ↦ hne ((W.affineSection_inj).mp e)) (s := s)
  simpa only [pointsPullback_affineSection, ne_eq, affineSection_left_apply_eq_iff] using key

end WeierstrassCurve
