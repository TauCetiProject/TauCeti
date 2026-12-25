/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CyclicCover.FunctionField
public import TauCeti.FieldTheory.FunctionField.AffineModel.IntegrallyClosed
-- Proof-only: the finite chart of a model integral over `K[x]`.
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc

/-!
# The affine ring of a cyclic cover is the coordinate ring of the curve minus `∞`

Let `R = K[x][y] ⧸ (y ^ n - f(x))` be the affine ring of the cyclic cover `y ^ n = f(x)`, with
`n ≠ 0`, suppose `R` is a domain, and let `F` be its fraction field, the function field of the
curve. The places of `F` are the closed points of the regular projective model `C` of the curve.
When `R` is integrally closed, this file identifies `R` with the ring of functions on `C` that are
regular away from the places above the place at infinity of `K(x)`.

A place of `F` is finite on `R`, that is its valuation ring contains `R`, exactly when it does not
lie above `x = ∞` (`TauCeti.CyclicCover.forall_algebraMap_mem_integers_iff`): `R` is integral over
`K[x]`, and the only place of `K(x)` at which some polynomial has a pole is the place at infinity.
The same holds for the single function `x`
(`TauCeti.CyclicCover.algebraMap_X_mem_integers_iff`), so the finite chart of the projective model
built from `x` is the complement of the places above infinity. These specialize
`TauCeti.Place.forall_algebraMap_mem_integers_iff_restrict_ne_infty` and
`TauCeti.Place.algebraMap_X_mem_integers_iff`. When `R` is integrally closed, it is
the integral closure of `K[x]` in `F` and so its image in `F` is the holomorphy ring of these
places (`TauCeti.CyclicCover.range_toAlgHom_eq_holomorphyRing`). When `R` is a Dedekind domain, its
height one primes correspond to these places
(`TauCeti.CyclicCover.heightOneSpectrumEquiv`).

If `n` is coprime to `deg f`, then `C` has a single point `∞` above infinity, and it is
`K`-rational (`TauCeti.CyclicCover.existsUnique_restrict_eq_infty`). Then, when `R` is integrally
closed, the image of `R` is the ring of functions regular on `C ∖ {∞}`
(`TauCeti.CyclicCover.range_toAlgHom_eq_holomorphyRing_compl`): `R` is the coordinate ring of the
affine curve `C ∖ {∞}`. When `R` is a Dedekind domain, its ideal class group `Cl(R)` therefore
computes the divisor classes on `C ∖ {∞}`, equivalently `Pic⁰(C)`, because `∞` has degree one.
Since `R` is integral over `K[x]`, the instance
`TauCeti.isIntegral_adjoin_algebraMap_X` also makes
`TauCeti.AlgebraicGeometry.twoChartModel.ιSpec` apply to `R` and `x` when `R` is integrally
closed, embedding `Spec R` as the finite chart of the projective model of `F` built from `x`.

## Main results

* `TauCeti.CyclicCover.algebraMap_X_mem_integers_iff` and
  `TauCeti.CyclicCover.forall_algebraMap_mem_integers_iff`: `x`, and every element of `R`, is
  regular at a place exactly when the place does not lie above infinity.
* `TauCeti.CyclicCover.range_toAlgHom_eq_holomorphyRing`: for `R` integrally closed, the image of
  `R` in `F` is the holomorphy ring of the places not above infinity.
* `TauCeti.CyclicCover.range_toAlgHom_eq_holomorphyRing_compl`: if moreover `n` is coprime to
  `deg f`, the image of `R` is the holomorphy ring of the complement of the point at infinity.
* `TauCeti.CyclicCover.heightOneSpectrumEquiv`: for `R` Dedekind, the places not above infinity
  are in bijection with the height one primes of `R`.

## References

* E. F. Schaefer, *Computing a Selmer group of a Jacobian using functions on the curve*,
  Math. Ann. 310 (1998), 447–471, Section 3.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.2.
-/

public section

open Polynomial IsDedekindDomain

open scoped RatFunc

namespace TauCeti

namespace CyclicCover

variable {K : Type*} [Field K] {n : ℕ} {f : K[X]} [NeZero n]

section Domain

variable [IsDomain (CoordinateRing K n f)]

/-- **`x` is regular exactly at the places not above infinity**: the function `x` on
`y ^ n = f(x)` lies in the valuation ring of a place exactly when the place does not lie above the
place at infinity of `K(x)`. -/
theorem algebraMap_X_mem_integers_iff (P : Place K (FractionRing (CoordinateRing K n f))) :
    algebraMap K[X] (FractionRing (CoordinateRing K n f)) X ∈ P.integers ↔
      P.restrict K (RatFunc K) ≠ Place.infty K := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K), RatFunc.algebraMap_X]
  exact P.algebraMap_X_mem_integers_iff

/-- **The finite chart of the affine ring of `y ^ n = f(x)`**: every element of the affine ring is
regular at a place of the function field exactly when the place does not lie above the place at
infinity of `K(x)`. -/
theorem forall_algebraMap_mem_integers_iff (P : Place K (FractionRing (CoordinateRing K n f))) :
    (∀ r : CoordinateRing K n f,
      algebraMap (CoordinateRing K n f) (FractionRing (CoordinateRing K n f)) r ∈ P.integers) ↔
      P.restrict K (RatFunc K) ≠ Place.infty K :=
  P.forall_algebraMap_mem_integers_iff_restrict_ne_infty

/-- **The affine ring of `y ^ n = f(x)` is the ring of functions regular away from infinity.** If
the affine ring is an integrally closed domain, its image in the function field is the holomorphy
ring of the places that do not lie above the place at infinity of `K(x)`. -/
theorem range_toAlgHom_eq_holomorphyRing [IsIntegrallyClosed (CoordinateRing K n f)] :
    (IsScalarTower.toAlgHom K (CoordinateRing K n f) (FractionRing (CoordinateRing K n f))).range =
      holomorphyRing {P : Place K (FractionRing (CoordinateRing K n f)) |
        P.restrict K (RatFunc K) ≠ Place.infty K} := by
  rw [TauCeti.range_toAlgHom_eq_holomorphyRing isFunctionField_fractionRing
    (algebraMap K[X] (CoordinateRing K n f) X), ← IsScalarTower.algebraMap_apply]
  simp only [algebraMap_X_mem_integers_iff]

/-- **The curve `y ^ n = f(x)` minus its point at infinity**: when `n` is coprime to `deg f` and
`P` is a place above the place at infinity of `K(x)`, the places not above infinity are exactly
the places other than `P`. -/
theorem setOf_restrict_ne_infty_eq_compl (hc : n.Coprime f.natDegree)
    {P : Place K (FractionRing (CoordinateRing K n f))}
    (hP : P.restrict K (RatFunc K) = Place.infty K) :
    {Q : Place K (FractionRing (CoordinateRing K n f)) |
      Q.restrict K (RatFunc K) ≠ Place.infty K} = {P}ᶜ := by
  rw [← hP, ← Place.setOf_restrict_eq_eq_singleton_of_isTotallyRamified K (RatFunc K)
    (isTotallyRamified_of_restrict_eq_infty hc hP), Set.compl_ofPred]

/-- **The affine ring of `y ^ n = f(x)` is the coordinate ring of the curve minus `∞`.** If `n` is
coprime to `deg f`, the affine ring is integrally closed and `P` is the point at infinity, that is
the place above the place at infinity of `K(x)`, then the image of the affine ring in the function
field is the holomorphy ring of all places other than `P`. -/
theorem range_toAlgHom_eq_holomorphyRing_compl [IsIntegrallyClosed (CoordinateRing K n f)]
    (hc : n.Coprime f.natDegree) {P : Place K (FractionRing (CoordinateRing K n f))}
    (hP : P.restrict K (RatFunc K) = Place.infty K) :
    (IsScalarTower.toAlgHom K (CoordinateRing K n f) (FractionRing (CoordinateRing K n f))).range =
      holomorphyRing {P}ᶜ := by
  rw [range_toAlgHom_eq_holomorphyRing, setOf_restrict_ne_infty_eq_compl hc hP]

/-- For coprime degrees the only place where an affine function can have a pole
is the place above infinity. -/
theorem setOf_exists_notMem_integers_eq_singleton (hc : n.Coprime f.natDegree)
    {P : Place K (FractionRing (CoordinateRing K n f))}
    (hP : P.restrict K (RatFunc K) = Place.infty K) :
    {Q : Place K (FractionRing (CoordinateRing K n f)) |
      ∃ r : CoordinateRing K n f,
        algebraMap (CoordinateRing K n f) (FractionRing (CoordinateRing K n f)) r ∉ Q.integers} =
      {P} := by
  rw [← compl_compl ({P} : Set (Place K (FractionRing (CoordinateRing K n f)))),
    ← setOf_restrict_ne_infty_eq_compl hc hP]
  ext Q
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, ← forall_algebraMap_mem_integers_iff,
    not_forall]

end Domain

section Dedekind

variable [IsDedekindDomain (CoordinateRing K n f)]

/-- **The closed points of `y ^ n = f(x)` away from infinity are the height one primes of its
affine ring**, when that ring is a Dedekind domain: a place of the function field, that is a closed
point of the regular projective model, not above the place at infinity of `K(x)` corresponds to its
centre on the affine ring, and a height one prime to its adic place. -/
noncomputable def heightOneSpectrumEquiv :
    {P : Place K (FractionRing (CoordinateRing K n f)) //
      P.restrict K (RatFunc K) ≠ Place.infty K} ≃ HeightOneSpectrum (CoordinateRing K n f) :=
  (Equiv.subtypeEquivRight fun P ↦ (forall_algebraMap_mem_integers_iff P).symm).trans
    (Place.heightOneSpectrumEquiv K _ _)

/-- `TauCeti.CyclicCover.heightOneSpectrumEquiv` sends a place to its centre on the affine ring. -/
@[simp]
theorem heightOneSpectrumEquiv_apply
    (P : {P : Place K (FractionRing (CoordinateRing K n f)) //
      P.restrict K (RatFunc K) ≠ Place.infty K}) :
    heightOneSpectrumEquiv P =
      P.val.center ((forall_algebraMap_mem_integers_iff P.val).mpr P.property) :=
  Place.heightOneSpectrumEquiv_apply K _ _

/-- The inverse of `TauCeti.CyclicCover.heightOneSpectrumEquiv` sends a height one prime to its
adic place. -/
@[simp]
theorem coe_heightOneSpectrumEquiv_symm_apply (𝔭 : HeightOneSpectrum (CoordinateRing K n f)) :
    (heightOneSpectrumEquiv.symm 𝔭).val =
      Place.ofPrime K (FractionRing (CoordinateRing K n f)) 𝔭 :=
  Place.coe_heightOneSpectrumEquiv_symm_apply K _ 𝔭

end Dedekind

end CyclicCover

end TauCeti
