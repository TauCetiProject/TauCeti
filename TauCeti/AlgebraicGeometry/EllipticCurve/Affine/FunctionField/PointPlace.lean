/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Unique
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Place
public import TauCeti.FieldTheory.FunctionField.AffineModel.Prime
-- Proof-only: `Valuation.algebraMap_coordinateRing_le_one`, the integrality of the coordinate ring
-- at a valuation with no pole at `x`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.CoordinateRingIntegral
import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# Rational points as degree-one places of an elliptic function field

For an elliptic Weierstrass curve `W` over a field `F`, this file completes the point--place
dictionary.  It first packages the already constructed valuation at infinity as a normalized
`TauCeti.Place F W.FunctionField`.  A place at which `x` has no pole contains the whole coordinate
ring: the coordinate ring is integral over `F[X]`, while valuation rings are integrally closed.
The general affine-model correspondence therefore identifies it with the place of a unique
height-one prime.  If `x` does have a pole, uniqueness of the elliptic valuation at infinity
identifies the place with the one at infinity.

The place at infinity has degree one.  Together with the existing equivalence between equation
solutions and degree-one primes of the coordinate ring, the preceding dichotomy gives the desired
equivalence

```
W.Point ≃ {P : TauCeti.Place F W.FunctionField // P.degree = 1}.
```

The point at infinity is sent to the place at infinity, and an affine point `(x, y)` is sent to
the normalized adic place of the maximal ideal `(X - x, Y - y)`.

## Main definitions

* `TauCeti.Place.infinity`: the normalized place at infinity of an affine Weierstrass curve.
* `WeierstrassCurve.Affine.pointEquivDegreeOnePlace`: the point--place dictionary.

## Main results

* `TauCeti.Place.ord_infinity_genericX_sub_algebraMap` and
  `TauCeti.Place.ord_infinity_genericY_sub_algebraMap`: the orders `-2` of `x - c` and `-3` of
  `y - c` at infinity, for every constant `c`.
* `TauCeti.Place.exists_eq_ofPrime_iff_valuation_X_le_one`: a place is on the affine chart
  exactly when `x` has no pole there.
* `TauCeti.Place.eq_infinity_or_existsUnique_eq_ofPrime`: every place is either the place at
  infinity or the place of a unique height-one prime of the coordinate ring.
* `TauCeti.Place.valuation_algebraMap_le_one_of_ne_infinity`: the coordinate ring is regular at
  every place other than the place at infinity, for an arbitrary Weierstrass curve.
* `TauCeti.Place.exists_one_lt_valuation_algebraMap_iff_eq_infinity`: a place is infinite on the
  coordinate ring exactly when it is the place at infinity.
* `WeierstrassCurve.Affine.setOf_exists_notMem_integers_eq_singleton_infinity`: the same fact as an
  equality of sets.
* `TauCeti.Place.degree_infinity`: the place at infinity has degree one.
* `WeierstrassCurve.Affine.isIntegrallyClosedIn_functionField`: `F` is the exact field of constants
  of `F(W)`, also for a singular `W`.
* `WeierstrassCurve.Affine.valuation_pointEquivDegreeOnePlace_some_sub_lt_one`: the value at a
  rational point of a quotient of polynomials in `x` and `y` whose denominator does not vanish
  there.
* `WeierstrassCurve.Affine.coeff_ofPoint_pointEquivDegreeOnePlace`: the coefficient of the divisor
  `(P)` at the place of `R`, for points `P` and `R`.

## Provenance

Not ported.  The proof composes Tau Ceti's generic normalized-place and affine-model APIs with the
existing elliptic infinity valuation and affine point--prime dictionary.  Mathlib supplies the
coordinate ring, its finite `F[X]`-module structure, and the valuation machinery, but contains no
point--place equivalence for Weierstrass function fields.
-/

public section

open Polynomial Polynomial.Bivariate WeierstrassCurve IsDedekindDomain
open scoped RatFunc WithZero

namespace TauCeti

namespace Place

variable {F : Type*} [Field F]
variable (W : _root_.WeierstrassCurve.Affine F)

/-- The normalized place induced by `W.infinityPlace`, with value group `ℤᵐ⁰`. -/
noncomputable def infinity : Place F W.FunctionField where
  valuation := W.infinityPlace
  valuation_surjective := by
    intro z
    rcases GroupWithZero.eq_zero_or_unit z with rfl | ⟨z, rfl⟩
    · exact ⟨0, map_zero _⟩
    · refine ⟨(algebraMap W.CoordinateRing W.FunctionField
          (algebraMap F[X] W.CoordinateRing Polynomial.X) /
          algebraMap W.CoordinateRing W.FunctionField
            (WeierstrassCurve.Affine.CoordinateRing.mk W Y)) ^
          (-WithZero.log z.val), ?_⟩
      rw [map_zpow₀, WeierstrassCurve.Affine.infinityPlace.X_div_mk_Y W,
        ← WithZero.exp_zsmul]
      simp [WithZero.exp_log]
  isTrivialOn := inferInstance

@[simp]
theorem valuation_infinity : (infinity W).valuation = W.infinityPlace := by
  rw [infinity]

/-- The function `x - c`, for a constant `c`, has order `-2` at infinity. -/
@[simp]
theorem ord_infinity_genericX_sub_algebraMap (c : F) :
    (infinity W).ord (W.genericX - algebraMap F W.FunctionField c) = -2 := by
  rw [ord_def, valuation_infinity,
    WeierstrassCurve.Affine.infinityPlace_genericX_sub_algebraMap, WithZero.log_exp]

/-- The function `y - c`, for a constant `c`, has order `-3` at infinity. -/
@[simp]
theorem ord_infinity_genericY_sub_algebraMap (c : F) :
    (infinity W).ord (W.genericY - algebraMap F W.FunctionField c) = -3 := by
  rw [ord_def, valuation_infinity,
    WeierstrassCurve.Affine.infinityPlace_genericY_sub_algebraMap, WithZero.log_exp]

/-- Subtracting a suitable constant takes a rational function of non-positive `intDegree` to one
of strictly negative `intDegree` — or to `0`, whose `intDegree` is `0` rather than `-∞`, which is
why the conclusion is a disjunction. Equivalently, the residue of `A` at the infinite place of
`F(X)` is a constant: it is the Euclidean quotient of `A.num` by the monic `A.denom`, and what is
left over is the Euclidean remainder. -/
private theorem exists_sub_C_eq_zero_or_intDegree_neg (A : RatFunc F)
    (hA : A.intDegree ≤ 0) :
    ∃ c : F, A - RatFunc.C c = 0 ∨ (A - RatFunc.C c).intDegree < 0 := by
  have hden : A.denom.Monic := A.monic_denom
  have hdenMap0 : algebraMap F[X] (RatFunc F) A.denom ≠ 0 := by simpa using A.denom_ne_zero
  -- `A.intDegree ≤ 0` bounds the numerator's degree by the denominator's, so the Euclidean
  -- quotient of `A.num` by the monic `A.denom` is a constant `c`.
  obtain ⟨c, hc⟩ : ∃ c : F, A.num /ₘ A.denom = Polynomial.C c := by
    refine ⟨_, Polynomial.eq_C_of_natDegree_eq_zero ?_⟩
    rw [Polynomial.natDegree_divByMonic _ hden]
    rw [RatFunc.intDegree] at hA
    omega
  refine ⟨c, ?_⟩
  -- Subtracting `c` leaves exactly the Euclidean remainder over the denominator.
  have hnum : A.num %ₘ A.denom = A.num - Polynomial.C c * A.denom := by
    have h := Polynomial.modByMonic_add_div A.num A.denom
    rw [hc] at h
    linear_combination h
  -- `A.num = A * A.denom` in the function field: the defining property of `num` and `denom`,
  -- taken as a term so the identity below is closed by `ring` rather than by ordered rewriting.
  have hnumA : algebraMap F[X] (RatFunc F) A.num = A * algebraMap F[X] (RatFunc F) A.denom :=
    (div_eq_iff hdenMap0).mp (RatFunc.num_div_denom A)
  have key : A - RatFunc.C c = algebraMap F[X] (RatFunc F) (A.num %ₘ A.denom) /
      algebraMap F[X] (RatFunc F) A.denom := by
    rw [eq_div_iff hdenMap0, hnum]
    simp only [map_sub, map_mul, RatFunc.algebraMap_C, hnumA]
    ring
  rw [key]
  rcases eq_or_ne (A.num %ₘ A.denom) 0 with h0 | h0
  · exact Or.inl (by simp [h0])
  · refine Or.inr ?_
    rw [RatFunc.intDegree_div (by simpa using h0) hdenMap0, RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial]
    have h := Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_modByMonic_lt A.num hden)
    omega

variable {W}

/-- A normalized place of `F(W) / F` lies on the affine chart exactly when `x` has no pole at
that place. -/
theorem exists_eq_ofPrime_iff_valuation_X_le_one [IsDedekindDomain W.CoordinateRing]
    (P : Place F W.FunctionField) :
    (∃ 𝔭 : HeightOneSpectrum W.CoordinateRing,
        ofPrime F W.FunctionField 𝔭 = P) ↔
      P.valuation (algebraMap F[X] W.FunctionField Polynomial.X) ≤ 1 := by
  rw [exists_eq_ofPrime_iff]
  constructor
  · intro hR
    simpa only [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField] using
      P.mem_integers_iff.mp (hR (algebraMap F[X] W.CoordinateRing Polynomial.X))
  · intro hx r
    exact P.mem_integers_iff.mpr (P.valuation.algebraMap_coordinateRing_le_one hx r)

/-- If the coordinate ring is Dedekind, every normalized place of a Weierstrass function field is
either the place at infinity or the place of a unique height-one prime of the coordinate ring. -/
theorem eq_infinity_or_existsUnique_eq_ofPrime [IsDedekindDomain W.CoordinateRing]
    (P : Place F W.FunctionField) :
    P = infinity W ∨ ∃! 𝔭 : HeightOneSpectrum W.CoordinateRing,
      ofPrime F W.FunctionField 𝔭 = P := by
  rcases lt_or_ge 1 (P.valuation (algebraMap F[X] W.FunctionField Polynomial.X)) with hx | hx
  · left
    exact P.eq_of_isEquiv (W.isEquiv_infinityPlace_of_one_lt (v := P.valuation) hx)
  · right
    obtain ⟨𝔭, h𝔭⟩ := (exists_eq_ofPrime_iff_valuation_X_le_one P).mpr hx
    refine ⟨𝔭, h𝔭, fun 𝔮 h𝔮 ↦ ?_⟩
    exact ofPrime_injective F W.FunctionField (h𝔮.trans h𝔭.symm)

/-- **A function of the coordinate ring is regular at every place other than the place at
infinity**: `x` has a pole only at infinity, and the coordinate ring is integral over the
polynomials in `x`. No hypothesis on `W` is needed. -/
theorem valuation_algebraMap_le_one_of_ne_infinity {Q : Place F W.FunctionField}
    (hQ : Q ≠ infinity W) (r : W.CoordinateRing) :
    Q.valuation (algebraMap W.CoordinateRing W.FunctionField r) ≤ 1 :=
  Q.valuation.algebraMap_coordinateRing_le_one (le_of_not_gt fun hx ↦
    hQ (Q.eq_of_isEquiv (W.isEquiv_infinityPlace_of_one_lt (v := Q.valuation) hx))) r

/-- **A place is infinite on the coordinate ring exactly when it is the place at infinity.** -/
-- Forwards, a place that is not the place at infinity is regular on the whole coordinate ring
-- (`valuation_algebraMap_le_one_of_ne_infinity`); backwards, `x` has a pole at infinity.
-- Stated as `1 < Q.valuation …` rather than `… ∉ Q.integers`: `Place.mem_integers_iff` and
-- `not_le` are both `@[simp]` and already carry the latter phrasing to this one, so only this one
-- is in simp normal form. A `@[simp]` rule stated with `∉ Q.integers` never fires.
@[simp]
theorem exists_one_lt_valuation_algebraMap_iff_eq_infinity
    (Q : Place F W.FunctionField) :
    (∃ r : W.CoordinateRing, 1 < Q.valuation (algebraMap W.CoordinateRing W.FunctionField r)) ↔
      Q = infinity W := by
  constructor
  · rintro ⟨r, hr⟩
    by_contra hQ
    exact absurd (valuation_algebraMap_le_one_of_ne_infinity hQ r) (not_le.mpr hr)
  · rintro rfl
    refine ⟨algebraMap F[X] W.CoordinateRing X, ?_⟩
    rw [valuation_infinity,
      ← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField]
    exact W.one_lt_infinityPlace_X

/-- The place at infinity is rational: its residue field has degree one over the base field. -/
@[simp]
theorem degree_infinity : (infinity W).degree = 1 := by
  classical
  rw [(infinity W).degree_eq_one_iff_forall_exists_valuation_sub_lt_one]
  intro f hf
  rw [(infinity W).mem_integers_iff, valuation_infinity] at hf
  -- Write an integral function as `A + B y`, with rational functions `A`, `B`.
  obtain ⟨A, B, hAB⟩ := WeierstrassCurve.Affine.exists_ratFunc_add_mul_mk_Y W f
  have hdegrees := (WeierstrassCurve.Affine.val_add_mul_mk_Y_le_one_iff W.infinityPlace
    (WeierstrassCurve.Affine.one_lt_infinityPlace_X W) A B).mp (hAB.symm ▸ hf)
  have hAdegree : A.intDegree ≤ 0 := hdegrees.1.elim (fun h ↦ h ▸ by simp) id
  -- The residue is the leading-coefficient ratio of `A`; after subtracting it, both summands
  -- `A - c` and `B y` lie in the maximal ideal at infinity.
  obtain ⟨c, hAc⟩ := exists_sub_C_eq_zero_or_intDegree_neg A hAdegree
  refine ⟨c, ?_⟩
  have hAval : W.infinityPlace
      (algebraMap (RatFunc F) W.FunctionField (A - RatFunc.C c)) < 1 := by
    rcases hAc with hAc | hAc
    · simp [hAc]
    · have hAc0 : A - RatFunc.C c ≠ 0 := by
        intro h
        simp [h] at hAc
      rw [WeierstrassCurve.Affine.infinityPlace_algebraMap_ratFunc W hAc0,
        ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
  have hBval : W.infinityPlace
      (algebraMap (RatFunc F) W.FunctionField B *
        algebraMap W.CoordinateRing W.FunctionField
          (WeierstrassCurve.Affine.CoordinateRing.mk W Y)) < 1 := by
    rcases hdegrees.2 with hB | hBdegree
    · simp [hB]
    · by_cases hB0 : B = 0
      · simp [hB0]
      · rw [map_mul, WeierstrassCurve.Affine.infinityPlace_algebraMap_ratFunc W hB0,
          WeierstrassCurve.Affine.infinityPlace.mk_Y, ← WithZero.exp_add,
          ← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
  calc
    W.infinityPlace (f - algebraMap F W.FunctionField c) =
        W.infinityPlace
          (algebraMap (RatFunc F) W.FunctionField (A - RatFunc.C c) +
            algebraMap (RatFunc F) W.FunctionField B *
              algebraMap W.CoordinateRing W.FunctionField
                (WeierstrassCurve.Affine.CoordinateRing.mk W Y)) := by
      congr 1
      rw [← hAB, map_sub, IsScalarTower.algebraMap_apply F (RatFunc F) W.FunctionField,
        RatFunc.algebraMap_eq_C]
      ring
    _ < 1 := W.infinityPlace.map_add_lt hAval hBval

/-- The place at infinity is different from the place of every prime on the affine chart. -/
@[simp]
theorem infinity_ne_ofPrime [IsDedekindDomain W.CoordinateRing]
    (𝔭 : HeightOneSpectrum W.CoordinateRing) :
    infinity W ≠ ofPrime F W.FunctionField 𝔭 := by
  intro h
  have hvaluation := congrArg Place.valuation h
  rw [valuation_infinity, valuation_ofPrime] at hvaluation
  exact WeierstrassCurve.Affine.infinityPlace_ne_heightOneSpectrum_valuation W 𝔭 hvaluation

/-- **The place at infinity is not equivalent to the place of any prime of the affine chart**: the
valuation form of `infinity_ne_ofPrime`, a place being determined by the class of its valuation. -/
theorem not_isEquiv_infinityPlace_valuation [IsDedekindDomain W.CoordinateRing]
    (𝔭 : HeightOneSpectrum W.CoordinateRing) :
    ¬ W.infinityPlace.IsEquiv (𝔭.valuation W.FunctionField) := fun hE ↦
  infinity_ne_ofPrime 𝔭 (Place.eq_of_isEquiv (by rwa [valuation_infinity, valuation_ofPrime]))

variable (W) [IsDedekindDomain W.CoordinateRing]

/-- Send the point at infinity and the degree-one affine primes to normalized degree-one places.
-/
private noncomputable def affineOrInfinityToDegreeOnePlace :
    WithZero { 𝔭 : HeightOneSpectrum W.CoordinateRing //
      Module.finrank F (W.CoordinateRing ⧸ 𝔭.asIdeal) = 1 } →
      { P : Place F W.FunctionField // P.degree = 1 }
  | none => ⟨infinity W, degree_infinity (W := W)⟩
  | some 𝔭 => ⟨ofPrime F W.FunctionField 𝔭.val, by
      rw [degree_ofPrime]
      exact 𝔭.property⟩

private theorem affineOrInfinityToDegreeOnePlace_bijective :
    Function.Bijective (affineOrInfinityToDegreeOnePlace W) := by
  constructor
  · rintro (_ | 𝔭) (_ | 𝔮) h
    · rfl
    · exact (infinity_ne_ofPrime (W := W) 𝔮.val (congrArg Subtype.val h)).elim
    · exact (infinity_ne_ofPrime (W := W) 𝔭.val (congrArg Subtype.val h).symm).elim
    · congr 1
      apply Subtype.ext
      exact ofPrime_injective F W.FunctionField (congrArg Subtype.val h)
  · intro P
    rcases eq_infinity_or_existsUnique_eq_ofPrime P.val with hP | ⟨𝔭, h𝔭, -⟩
    · refine ⟨none, Subtype.ext hP.symm⟩
    · have hdegree : Module.finrank F (W.CoordinateRing ⧸ 𝔭.asIdeal) = 1 := by
        rw [← degree_ofPrime F W.FunctionField 𝔭, h𝔭]
        exact P.property
      exact ⟨some ⟨𝔭, hdegree⟩, Subtype.ext h𝔭⟩

/-- The degree-one normalized places are exactly the place at infinity together with the
degree-one height-one primes of the affine coordinate ring. -/
noncomputable def degreeOneAffineOrInfinityEquiv :
    WithZero { 𝔭 : HeightOneSpectrum W.CoordinateRing //
      Module.finrank F (W.CoordinateRing ⧸ 𝔭.asIdeal) = 1 } ≃
      { P : Place F W.FunctionField // P.degree = 1 } :=
  Equiv.ofBijective (affineOrInfinityToDegreeOnePlace W)
    (affineOrInfinityToDegreeOnePlace_bijective W)

@[simp]
theorem coe_degreeOneAffineOrInfinityEquiv_none :
    (degreeOneAffineOrInfinityEquiv W (0 : WithZero
      { 𝔭 : HeightOneSpectrum W.CoordinateRing //
        Module.finrank F (W.CoordinateRing ⧸ 𝔭.asIdeal) = 1 })).val = infinity W := by
  rfl

@[simp]
theorem coe_degreeOneAffineOrInfinityEquiv_some
    (𝔭 : { 𝔭 : HeightOneSpectrum W.CoordinateRing //
      Module.finrank F (W.CoordinateRing ⧸ 𝔭.asIdeal) = 1 }) :
    (degreeOneAffineOrInfinityEquiv W (𝔭 : WithZero _)).val =
      ofPrime F W.FunctionField 𝔭.val := by
  rfl

end Place

end TauCeti

namespace WeierstrassCurve.Affine

/-- **`F` is the exact field of constants of the function field of a Weierstrass curve**, since the
place at infinity is rational. The curve can be singular. -/
theorem isIntegrallyClosedIn_functionField {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) :
    IsIntegrallyClosedIn F W.FunctionField :=
  (TauCeti.Place.infinity W).isIntegrallyClosedIn_of_degree_eq_one TauCeti.Place.degree_infinity

open TauCeti WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : _root_.WeierstrassCurve.Affine F) [W.IsElliptic]

/-- **The point--place dictionary for an elliptic curve**: rational points correspond to the
degree-one normalized places of the function field.  The point at infinity goes to
`Place.infinity W`, while `(x, y)` goes to the adic place of `(X - x, Y - y)`. -/
noncomputable def pointEquivDegreeOnePlace :
    W.Point ≃ { P : Place F W.FunctionField // P.degree = 1 } :=
  W.pointEquiv.trans <|
    (CoordinateRing.equationEquivDegreeOnePlace W).optionCongr.trans
      (Place.degreeOneAffineOrInfinityEquiv W)

/-- The point--place dictionary sends the point at infinity to the place at infinity. -/
@[simp]
theorem coe_pointEquivDegreeOnePlace_zero :
    (pointEquivDegreeOnePlace W .zero).val = Place.infinity W := by
  exact Place.coe_degreeOneAffineOrInfinityEquiv_none W

/-- The point--place dictionary sends `(x, y)` to the normalized place of its maximal ideal. -/
@[simp]
theorem coe_pointEquivDegreeOnePlace_mk {x y : F} (h : W.Equation x y) :
    (pointEquivDegreeOnePlace W (.mk h)).val =
      Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h) := by
  rw [← CoordinateRing.equationEquivDegreeOnePlace_apply_coe ⟨(x, y), h⟩]
  exact Place.coe_degreeOneAffineOrInfinityEquiv_some W
    (CoordinateRing.equationEquivDegreeOnePlace W ⟨(x, y), h⟩)

/-- The point--place dictionary sends a nonsingular point `(x, y)` to the normalized place of its
maximal ideal. -/
@[simp]
theorem coe_pointEquivDegreeOnePlace_some {x y : F} (h : W.Nonsingular x y) :
    (pointEquivDegreeOnePlace W (.some x y h)).val =
      Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h.left) :=
  coe_pointEquivDegreeOnePlace_mk W h.left

/-- **The value of a function at a rational point.** If `z = p(x, y) / q(x, y)` and `q` does not
vanish at the point `(a, b)`, then `z` takes there the value `c` with `p(a, b) = c q(a, b)`:
`z - c` vanishes at the place of `(a, b)`. -/
theorem valuation_pointEquivDegreeOnePlace_some_sub_lt_one {a b : F} (h : W.Nonsingular a b)
    {z : W.FunctionField} (p q : F[X][Y])
    (hz : z = algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W p) /
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W q))
    (hq : q.evalEval a b ≠ 0) {c : F} (hc : p.evalEval a b = c * q.evalEval a b) :
    (pointEquivDegreeOnePlace W (.some a b h)).val.valuation
      (z - algebraMap F W.FunctionField c) < 1 := by
  rw [coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime, hz, ← (div_eq_iff hq).2 hc]
  exact CoordinateRing.valuation_pointPlace_div_sub_lt_one _ h.left hq

/-- The coefficient of the divisor `(P)` at the place of a point `R` is `1` if `R = P` and `0`
otherwise. -/
theorem coeff_ofPoint_pointEquivDegreeOnePlace [DecidableEq W.Point] (P R : W.Point) :
    (AlgebraicGeometry.WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace P).val).coeff
      (W.pointEquivDegreeOnePlace R).val = if R = P then 1 else 0 := by
  split_ifs with h
  · rw [h, AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self]
  · exact AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne fun h' ↦
      h (W.pointEquivDegreeOnePlace.injective (Subtype.ext h'))

/-- Reading the place at infinity backwards through the dictionary recovers the point at
infinity. -/
@[simp]
theorem pointEquivDegreeOnePlace_symm_infinity :
    (pointEquivDegreeOnePlace W).symm
      ⟨Place.infinity W, Place.degree_infinity (W := W)⟩ = .zero := by
  apply (pointEquivDegreeOnePlace W).injective
  apply Subtype.ext
  simp

/-- Reading the place of an affine point backwards through the dictionary recovers that point. -/
@[simp]
theorem pointEquivDegreeOnePlace_symm_ofPrime {x y : F} (h : W.Equation x y) :
    (pointEquivDegreeOnePlace W).symm
      ⟨Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h), by
        rw [Place.degree_ofPrime]
        exact CoordinateRing.pointPlace.finrank_residueField_eq_one h⟩ = .mk h := by
  apply (pointEquivDegreeOnePlace W).injective
  apply Subtype.ext
  simp

end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine

open TauCeti

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

/-- **The place at infinity is the only place infinite on the coordinate ring**, as an equality of
sets, the shape `Divisor.degreeZeroClassGroupEquiv`
consumes. -/
theorem setOf_exists_notMem_integers_eq_singleton_infinity :
    {Q : Place F W.FunctionField | ∃ r : W.CoordinateRing,
        algebraMap W.CoordinateRing W.FunctionField r ∉ Q.integers} = {Place.infinity W} :=
  Set.ext fun _ ↦ by simp

end WeierstrassCurve.Affine

end
