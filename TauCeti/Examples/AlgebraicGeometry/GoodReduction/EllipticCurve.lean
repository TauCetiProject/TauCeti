/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
public import TauCeti.AlgebraicGeometry.GoodReduction.EllipticCurve
import Mathlib.Tactic.NormNum
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveLevel
import TauCeti.AlgebraicGeometry.GoodReduction.Sections

/-!
# Good and bad reduction of pairs of points on `y² + y = x³ - x`

Let `E` be the elliptic curve `y² + y = x³ - x` over `ℚ`, of discriminant `37`, and `P = (0, 0)`.
It has good reduction at every prime different from `37`: the same equation defines an elliptic
curve over every ring in which `37` is invertible. The base here is a Noetherian domain `R` with
fraction field `ℚ` in which `37` is invertible, such as `ℤ[1/37]` or its localization at a prime
different from `37`.

* The closed subscheme `{P} ⊔ {-P} = {(0, 0), (0, -1)}` of `E` has good reduction at every prime of
  `R` (`TauCeti.Examples.GoodReductionEllipticCurve.hasGoodReduction_pair`): the
  `y`-coordinates `0` and `-1` differ modulo every prime. Its closure is étale over `R`.
* The points `5P = (1/4, -5/8)` and `-5P = (1/4, -3/8)` are different, but both reduce to the origin
  at a prime `s` of `R` containing `2`. So the closed subscheme `{5P} ⊔ {-5P}` of `E` has bad
  reduction at `s` (`TauCeti.Examples.GoodReductionEllipticCurve.not_hasGoodReductionAt_fivefold`),
  although `E` has good reduction there and `{5P} ⊔ {-5P}` consists of two rational points.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj TauCeti.AlgebraicGeometry
  TauCeti.WorkedExamples WeierstrassCurve

namespace TauCeti.Examples.GoodReductionEllipticCurve

/-- The Weierstrass curve `y² + y = x³ - x` over a commutative ring. -/
abbrev curve (R : Type*) [CommRing R] : WeierstrassCurve R := curve37a1.baseChange R

/-- The coefficients of `y² + y = x³ - x`, over any commutative ring. -/
theorem curve_eq (R : Type*) [CommRing R] : curve R = ⟨0, 0, 1, -1, 0⟩ := by
  ext <;> simp [WeierstrassCurve.baseChange]

/-- The equation has the same form over every ring. -/
theorem map_curve {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') :
    (curve R).map φ = curve R' := by
  rw [curve_eq, curve_eq]
  ext <;> simp

variable (R : Type) [CommRing R] [Fact (IsUnit (37 : R))]

/-- Where `37` is invertible, `y² + y = x³ - x` is an elliptic curve. -/
instance isElliptic_curve : (curve R).IsElliptic :=
  isElliptic_baseChange_curve37a1_of_isUnit Fact.out

omit [Fact (IsUnit (37 : R))] in
/-- The point `(0, 0)` lies on the curve over `R`. -/
theorem equation_zero_zero : (curve R).toAffine.Equation 0 0 :=
  (equation_curve37a1_iff 0 0).mpr (by ring)

omit [Fact (IsUnit (37 : R))] in
/-- The point `(0, -1)` lies on the curve over `R`. -/
theorem equation_zero_neg_one : (curve R).toAffine.Equation 0 (-1) :=
  (equation_curve37a1_iff 0 (-1)).mpr (by ring)

variable [IsNoetherianRing R] [Algebra R ℚ] [IsFractionRing R ℚ]

/-- The inclusion of the generic fibre `E` into the elliptic curve over `R`. -/
noncomputable abbrev genericFiberι :
    ((curve R).map (algebraMap R ℚ)).toEllipticCurveGeom.carrier ⟶
      (curve R).toEllipticCurveGeom.carrier :=
  (toEllipticCurveGeomIso ((curve R).map (algebraMap R ℚ))).hom ≫
    (curve R).projModelBaseChange (algebraMap R ℚ) ≫ (toEllipticCurveGeomIso (curve R)).inv

omit [Fact (IsUnit (37 : R))] [IsNoetherianRing R] [IsFractionRing R ℚ] in
/-- An equation for `E` over `ℚ`, written on the base change of the curve over `R`. -/
theorem equation_iff_rat {x y : ℚ} :
    ((curve R).map (algebraMap R ℚ)).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - x := by
  rw [map_curve, equation_curve37a1_iff]

/-- The point `(x, y)` of `E` over `ℚ`, as a section of the generic fibre. -/
noncomputable abbrev ratPoint {x y : ℚ} (h : y ^ 2 + y = x ^ 3 - x) :
    𝟙_ (Over (Spec (.of ℚ))) ⟶
      Over.mk ((curve R).map (algebraMap R ℚ)).toEllipticCurveGeom.structureMap :=
  ((curve R).map (algebraMap R ℚ)).affineSection ((equation_iff_rat R).mpr h)

/-- **The subscheme `{(0, 0), (0, -1)}`, that is `{P} ⊔ {-P}`, has good reduction** at every prime
of `R`. -/
theorem hasGoodReduction_pair :
    ((ratPoint R (x := 0) (y := 0) (by norm_num)).left.ker ⊓
      (ratPoint R (x := 0) (y := -1) (by norm_num)).left.ker).HasGoodReduction
        (curve R).toEllipticCurveGeom.structureMap (genericFiberι R) := by
  have : IsDomain R := (IsFractionRing.injective R ℚ).isDomain (algebraMap R ℚ)
  refine Scheme.IdealSheafData.hasGoodReduction_iff_forall_hasGoodReductionAt.mpr fun s ↦ ?_
  have key := (hasGoodReductionAt_ker_affineSection_inf_ker_affineSection_iff (curve R)
    (algebraMap R ℚ) (IsFractionRing.injective R ℚ) (equation_zero_zero R)
    (equation_zero_neg_one R) (by simp) (s := s)).mpr
    fun h ↦ s.isPrime.one_notMem (by simpa using h.2)
  simpa only [map_zero, map_neg, map_one] using key

/-- The closure of `{P} ⊔ {-P}` is étale over `R`. -/
theorem etale_closure_pair :
    Etale ((((ratPoint R (x := 0) (y := 0) (by norm_num)).left.ker ⊓
      (ratPoint R (x := 0) (y := -1) (by norm_num)).left.ker).map
        (genericFiberι R)).subschemeι ≫ (curve R).toEllipticCurveGeom.structureMap) := by
  have : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R ℚ))) :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr (IsFractionRing.injective R ℚ)
  have e {x y : R} (h : (curve R).toAffine.Equation x y) :=
    EllipticCurveGeom.pointsPullback_left_comp
      ((curve R).isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap R ℚ))
      ((curve R).zero_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap R ℚ))
      ((curve R).affineSection h)
  simp only [pointsPullback_affineSection] at e
  refine (hasGoodReduction_pair R).etale_map_ker_inf_ker_subschemeι_comp (S := Spec (.of R))
    (j := Spec.map (CommRingCat.ofHom (algebraMap R ℚ)))
    (EllipticCurveGeom.left_comp_structureMap ((curve R).affineSection (equation_zero_zero R)))
    (EllipticCurveGeom.left_comp_structureMap
      ((curve R).affineSection (equation_zero_neg_one R))) ?_ ?_
  · simpa only [map_zero] using e (equation_zero_zero R)
  · simpa only [map_zero, map_neg, map_one] using e (equation_zero_neg_one R)

/-- The point `P = (0, 0)` of the elliptic curve over `R`. -/
noncomputable abbrev basePoint :
    𝟙_ (Over (Spec (.of R))) ⟶ Over.mk (curve R).toEllipticCurveGeom.structureMap :=
  (curve R).affineSection (equation_zero_zero R)

/-- The fifth multiple of `(0, 0)` on `y² + y = x³ - x` over `ℚ` is `(1/4, -5/8)`: the
multiples are `2P = (1, 0)`, `4P = (2, -3)` and `5P = 4P + P`. The curve is given with an equation,
so that the statement applies to the base change of the curve over `R`. -/
theorem five_nsmul_zero_zero {V : WeierstrassCurve ℚ} (hV : V = curve ℚ)
    (h : V.toAffine.Nonsingular 0 0) (h' : V.toAffine.Nonsingular (1 / 4) (-5 / 8)) :
    5 • Affine.Point.some 0 0 h = .some (1 / 4) (-5 / 8) h' := by
  subst hV
  have h₂ : (curve ℚ).toAffine.Nonsingular 1 0 := by
    norm_num [Affine.nonsingular_iff, Affine.equation_iff, curve_eq]
  have h₄ : (curve ℚ).toAffine.Nonsingular 2 (-3) := by
    norm_num [Affine.nonsingular_iff, Affine.equation_iff, curve_eq]
  have e₂ : Affine.Point.some 0 0 h + .some 0 0 h = .some 1 0 h₂ := by
    have hy : (0 : ℚ) ≠ (curve ℚ).toAffine.negY 0 0 := by norm_num [Affine.negY, curve_eq]
    rw [Affine.Point.add_self_of_Y_ne hy]
    simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, curve_eq]
    norm_num
  have e₄ : Affine.Point.some 1 0 h₂ + .some 1 0 h₂ = .some 2 (-3) h₄ := by
    have hy : (0 : ℚ) ≠ (curve ℚ).toAffine.negY 1 0 := by norm_num [Affine.negY, curve_eq]
    rw [Affine.Point.add_self_of_Y_ne hy]
    simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, curve_eq]
    norm_num
  have e₅ : Affine.Point.some 2 (-3) h₄ + .some 0 0 h = .some (1 / 4) (-5 / 8) h' := by
    have hx : (2 : ℚ) ≠ 0 := two_ne_zero
    rw [Affine.Point.add_of_X_ne hx]
    simp only [Affine.slope_of_X_ne hx, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY,
      curve_eq]
    norm_num
  rw [← e₅, ← e₄, ← e₂]
  abel

omit [IsNoetherianRing R] [IsFractionRing R ℚ] in
/-- The base change to `ℚ` of `5P` is the point `(1/4, -5/8)`. -/
theorem pointsPullback_basePoint_pow_five :
    EllipticCurveGeom.pointsPullback
        ((curve R).isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap R ℚ))
        ((curve R).zero_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap R ℚ))
        (basePoint R ^ 5) =
      ratPoint R (x := 1 / 4) (y := -5 / 8) (by norm_num) := by
  let V := (curve R).map (algebraMap R ℚ)
  have h₀ : V.toAffine.Nonsingular 0 0 :=
    Affine.equation_iff_nonsingular.mp ((equation_iff_rat R).mpr (by norm_num))
  have h₅ : V.toAffine.Nonsingular (1 / 4) (-5 / 8) :=
    Affine.equation_iff_nonsingular.mp ((equation_iff_rat R).mpr (by norm_num))
  apply V.toEllipticCurveGeomPointsMulEquiv.injective
  rw [map_pow, basePoint, pointsPullback_affineSection, map_pow]
  simp only [map_zero]
  rw [toEllipticCurveGeomPointsMulEquiv_affineSection V h₀,
    toEllipticCurveGeomPointsMulEquiv_affineSection V h₅, ← ofAdd_nsmul,
    five_nsmul_zero_zero (map_curve _)]

omit [IsNoetherianRing R] [IsFractionRing R ℚ] in
/-- The inverse of `(1/4, -5/8)` is `(1/4, -3/8)`. -/
theorem ratPoint_inv :
    (ratPoint R (x := 1 / 4) (y := -5 / 8) (by norm_num))⁻¹ =
      ratPoint R (x := 1 / 4) (y := -3 / 8) (by norm_num) := by
  rw [ratPoint, affineSection_inv, affineSection_inj]
  norm_num [map_curve, curve_eq]

omit [IsNoetherianRing R] [Algebra R ℚ] [IsFractionRing R ℚ] in
/-- **The multiple `5P` meets the zero section at every prime containing `2`.** -/
theorem basePoint_pow_five_left_apply_eq_zero {s : Spec (.of R)} (hs : (2 : R) ∈ s.asIdeal) :
    (basePoint R ^ 5).left s = (curve R).toEllipticCurveGeom.zero s := by
  have h := (affineSection_zpow_left_apply_eq_zero_iff (curve R)
    (equation_zero_zero R) 5 s).mpr (by
      have h5 : ((curve R).ΨSq 5).eval 0 = 2 ^ 2 := by
        rw [show (5 : ℤ) = 2 * 2 + 1 by norm_num, ΨSq_odd]
        norm_num [Ψ₂Sq, Ψ₃, preΨ₄, b₂, b₄, b₆, b₈, curve_eq]
      rw [h5]
      exact Ideal.pow_mem_of_mem _ hs 2 two_pos)
  exact_mod_cast h

/-- **The subscheme `{(1/4, -5/8), (1/4, -3/8)}`, that is `{5P} ⊔ {-5P}`, has bad reduction at
`2`**: at every prime `s` of `R` containing `2`. -/
theorem not_hasGoodReductionAt_fivefold {s : Spec (.of R)} (hs : (2 : R) ∈ s.asIdeal) :
    ¬((ratPoint R (x := 1 / 4) (y := -5 / 8) (by norm_num)).left.ker ⊓
      (ratPoint R (x := 1 / 4) (y := -3 / 8) (by norm_num)).left.ker).HasGoodReductionAt
        (curve R).toEllipticCurveGeom.structureMap (genericFiberι R) s := by
  have : IsDomain R := (IsFractionRing.injective R ℚ).isDomain (algebraMap R ℚ)
  have : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R ℚ))) :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr (IsFractionRing.injective R ℚ)
  have hinv := ratPoint_inv R
  have h5 := pointsPullback_basePoint_pow_five R
  have hne : (basePoint R ^ 5) ^ 2 ≠ 1 := by
    intro h
    have h' : basePoint R ^ 5 = (basePoint R ^ 5)⁻¹ := by
      rwa [pow_two, mul_eq_one_iff_eq_inv] at h
    have h'' := congrArg (EllipticCurveGeom.pointsPullback
      ((curve R).isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap R ℚ))
      ((curve R).zero_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap R ℚ))) h'
    rw [map_inv, h5, hinv, ratPoint, ratPoint, affineSection_inj] at h''
    norm_num at h''
  have key := EllipticCurveGeom.hasGoodReductionAt_ker_inf_ker_inv_iff
    ((curve R).isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap R ℚ))
    ((curve R).zero_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap R ℚ)) hne (s := s)
  simp only [h5, hinv] at key
  rw [key, not_not]
  exact EllipticCurveGeom.pow_left_apply_eq_zero_of_left_apply_eq_zero
    (basePoint_pow_five_left_apply_eq_zero R hs) 2

section Base

/-- `ℤ[1/37]`, the smallest subring of `ℚ` over which the equation defines an elliptic curve. -/
abbrev Base : Type := Localization.Away (37 : ℤ)

/-- `37` is invertible in `ℤ[1/37]`. -/
scoped instance fact_isUnit_base : Fact (IsUnit (37 : Base)) :=
  ⟨by simpa using IsLocalization.Away.algebraMap_isUnit (S := Base) (37 : ℤ)⟩

/-- The inclusion of `ℤ[1/37]` in `ℚ`. -/
noncomputable scoped instance algebraBaseRat : Algebra Base ℚ :=
  (IsLocalization.Away.lift (37 : ℤ) (g := algebraMap ℤ ℚ) (by norm_num)).toAlgebra

/-- `ℤ[1/37]` is a domain. -/
scoped instance isDomain_base : IsDomain Base :=
  Localization.Away.isDomain (by norm_num)

/-- The fraction field of `ℤ[1/37]` is `ℚ`. -/
scoped instance isFractionRing_base_rat : IsFractionRing Base ℚ :=
  have : @IsScalarTower ℤ Base ℚ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq (37 : ℤ) _ x).symm
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers (37 : ℤ)) Base ℚ

/-- Over `ℤ[1/37]`, the closure of `{P} ⊔ {-P}` is smooth. -/
example :
    ((ratPoint Base (x := 0) (y := 0) (by norm_num)).left.ker ⊓
      (ratPoint Base (x := 0) (y := -1) (by norm_num)).left.ker).HasGoodReduction
        (curve Base).toEllipticCurveGeom.structureMap (genericFiberι Base) :=
  hasGoodReduction_pair Base

/-- There is a prime of `ℤ[1/37]` containing `2`, and `{5P} ⊔ {-5P}` has bad reduction there. -/
example : ∃ s : Spec (.of Base), (2 : Base) ∈ s.asIdeal ∧
    ¬((ratPoint Base (x := 1 / 4) (y := -5 / 8) (by norm_num)).left.ker ⊓
      (ratPoint Base (x := 1 / 4) (y := -3 / 8) (by norm_num)).left.ker).HasGoodReductionAt
        (curve Base).toEllipticCurveGeom.structureMap (genericFiberι Base) s := by
  -- `2` is not invertible in `ℤ[1/37]`, because there is a ring homomorphism to `ZMod 2`
  have h2 : ¬IsUnit (2 : Base) := by
    intro h
    let φ : Base →+* ZMod 2 :=
      IsLocalization.Away.lift (37 : ℤ) (g := Int.castRingHom (ZMod 2)) (by decide)
    have := h.map φ
    rw [map_ofNat] at this
    exact absurd this (by decide)
  obtain ⟨m, hm, hm2⟩ := exists_max_ideal_of_mem_nonunits h2
  exact ⟨⟨m, hm.isPrime⟩, hm2, not_hasGoodReductionAt_fivefold Base hm2⟩

end Base

end TauCeti.Examples.GoodReductionEllipticCurve
