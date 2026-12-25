/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AffineSection
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
public import TauCeti.AlgebraicGeometry.GoodReduction.Subscheme
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveLevel
import TauCeti.AlgebraicGeometry.GoodReduction.Sections
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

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
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.hasGoodReductionAt_ker_inf_ker_inv_iff`). Here `E`
is an elliptic curve over all of `S`, so a point `P` with `P ^ 2 ≠ 1` whose reduction at `s` is
killed by `2` gives a closed subscheme with bad reduction at `s` of an elliptic curve with good
reduction there.

On the curve of a Weierstrass equation, two sections with affine coordinates have the same value at
`s` exactly when their coordinates are congruent modulo the prime ideal `s`
(`WeierstrassCurve.affineSection_left_apply_eq_iff`).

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

/-- Every closed subscheme of an elliptic curve over a locally Noetherian scheme is locally of
finite presentation over the base. -/
instance locallyOfFinitePresentation_subschemeι_comp_structureMap [IsLocallyNoetherian S]
    (I : E.carrier.IdealSheafData) :
    LocallyOfFinitePresentation (I.subschemeι ≫ E.structureMap) := by
  have := LocallyOfFiniteType.isLocallyNoetherian E.structureMap
  infer_instance

/-- **A point and its inverse have the same value at `s` exactly when twice the point vanishes at
`s`.** -/
theorem left_apply_eq_inv_left_apply_iff (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (s : S) :
    P.left s = P⁻¹.left s ↔ (P ^ 2).left s = E.zero s := by
  -- compare in the group of points of the fibre over `κ(s)`
  have h0 : (1 : 𝟙_ (Over S) ⟶ Over.mk E.structureMap).left s = E.zero s := by simp [hom_one_left]
  rw [← h0, ← pointsPullback_fromSpecResidueField_eq_iff,
    ← pointsPullback_fromSpecResidueField_eq_iff, map_inv, map_pow, map_one, pow_two,
    mul_eq_one_iff_eq_inv]

/-- If a point vanishes at `s`, so do its powers. -/
theorem pow_left_apply_eq_zero_of_left_apply_eq_zero {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    {s : S} (hP : P.left s = E.zero s) (n : ℕ) : (P ^ n).left s = E.zero s := by
  have h0 : (1 : 𝟙_ (Over S) ⟶ Over.mk E.structureMap).left s = E.zero s := by simp [hom_one_left]
  rw [← h0, ← pointsPullback_fromSpecResidueField_eq_iff] at hP ⊢
  rw [map_pow, hP, map_one, one_pow]

section Pair

variable [IsIntegral S] [IsSchemeTheoreticallyDominant j]
  (hg : IsPullback g E'.structureMap E.structureMap j) (h0 : E'.zero ≫ g = j ≫ E.zero)

/-- **Good reduction of a pair of points of an elliptic curve.** For two different points `P` and
`Q` of `E` over `S`, the closed subscheme `{P'} ⊔ {Q'}` of the base change `E'`, given by the base
changes of `P` and `Q`, has good reduction at `s` exactly when `P` and `Q` have different values
at `s`. -/
theorem hasGoodReductionAt_ker_inf_ker_iff {P Q : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hPQ : P ≠ Q)
    [LocallyOfFinitePresentation ((((pointsPullback hg h0 P).left.ker ⊓
      (pointsPullback hg h0 Q).left.ker).map g).subschemeι ≫ E.structureMap)] {s : S} :
    ((pointsPullback hg h0 P).left.ker ⊓ (pointsPullback hg h0 Q).left.ker).HasGoodReductionAt
      E.structureMap g s ↔ P.left s ≠ Q.left s :=
  Scheme.IdealSheafData.hasGoodReductionAt_ker_inf_ker_iff (S := S) (left_comp_structureMap P)
    (left_comp_structureMap Q) (fun h ↦ hPQ (Over.OverMorphism.ext h))
    (pointsPullback_left_comp hg h0 P) (pointsPullback_left_comp hg h0 Q)

/-- **Good reduction of `{P} ⊔ {-P}`.** Let `P` be a point of `E` over `S` that is not killed by
`2`. The closed subscheme `{P'} ⊔ {P'⁻¹}` of the base change `E'` has good reduction at `s` exactly
when `P ^ 2` does not meet the zero section at `s`. -/
theorem hasGoodReductionAt_ker_inf_ker_inv_iff {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hP : P ^ 2 ≠ 1)
    [LocallyOfFinitePresentation ((((pointsPullback hg h0 P).left.ker ⊓
      (pointsPullback hg h0 P)⁻¹.left.ker).map g).subschemeι ≫ E.structureMap)] {s : S} :
    ((pointsPullback hg h0 P).left.ker ⊓ (pointsPullback hg h0 P)⁻¹.left.ker).HasGoodReductionAt
      E.structureMap g s ↔ (P ^ 2).left s ≠ E.zero s := by
  have hne : P ≠ P⁻¹ := fun h ↦ hP (by rw [pow_two, mul_eq_one_iff_eq_inv, ← h])
  have hinv : (pointsPullback hg h0 P)⁻¹.left ≫ g = j ≫ P⁻¹.left := by
    rw [← map_inv, pointsPullback_left_comp]
  rw [ne_eq, ← left_apply_eq_inv_left_apply_iff]
  exact Scheme.IdealSheafData.hasGoodReductionAt_ker_inf_ker_iff (S := S) (left_comp_structureMap P)
    (left_comp_structureMap P⁻¹) (fun h ↦ hne (Over.OverMorphism.ext h))
    (pointsPullback_left_comp hg h0 P) hinv

end Pair

end TauCeti.AlgebraicGeometry.EllipticCurveGeom

namespace WeierstrassCurve

open TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic] {x y x' y' : R}

/-- **Where two sections given by coordinates meet**: the sections `[x : y : 1]` and `[x' : y' : 1]`
have the same value at a prime `s` of `R` exactly when `x ≡ x'` and `y ≡ y'` modulo `s`. -/
theorem affineSection_left_apply_eq_iff (h : W.toAffine.Equation x y)
    (h' : W.toAffine.Equation x' y') (s : Spec (.of R)) :
    (W.affineSection h).left s = (W.affineSection h').left s ↔
      x - x' ∈ s.asIdeal ∧ y - y' ∈ s.asIdeal := by
  have := s.isPrime
  let φ : R →+* s.asIdeal.ResidueField := algebraMap R s.asIdeal.ResidueField
  let t : Spec (.of s.asIdeal.ResidueField) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom φ)
  have hφ (a b : R) : φ a = φ b ↔ a - b ∈ s.asIdeal := by
    rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
  -- the values at `s` agree exactly when the base changes to the residue field of `s` agree
  let c : Spec (.of s.asIdeal.ResidueField) := IsLocalRing.closedPoint s.asIdeal.ResidueField
  have ht : t c = s := by
    refine PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)
    change φ a ∈ IsLocalRing.maximalIdeal s.asIdeal.ResidueField ↔ _
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, Ideal.algebraMap_residueField_eq_zero]
  have h₁ := comp_eq_comp_iff_of_section
    (EllipticCurveGeom.left_comp_structureMap (W.affineSection h))
    (EllipticCurveGeom.left_comp_structureMap (W.affineSection h')) t c
  have h₂ := EllipticCurveGeom.eq_pointsPullback_iff
    (W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ)
    (W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ) (P := W.affineSection h')
    (Q := (W.map φ).affineSection (h.map φ))
  rw [← pointsPullback_affineSection W φ h, EllipticCurveGeom.pointsPullback_left_comp,
    pointsPullback_affineSection, pointsPullback_affineSection, affineSection_inj, hφ, hφ] at h₂
  rw [ht] at h₁
  exact h₁.symm.trans h₂.symm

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
