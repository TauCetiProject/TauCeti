/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.Algebra.Polynomial.Map.Basic
import TauCeti.Algebra.Polynomial.Map.Multiplicity
import TauCeti.FieldTheory.RatFunc.Map
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Orders under coefficient maps

A field embedding `f : K →+* L` induces the coefficient map `K(X) → L(X)`, Mathlib's
`RatFunc.mapRingHom` of `Polynomial.mapRingHom f`. This file compares the order of a rational
function at a place of `K(X)` with the order of its image at a place of `L(X)`. No finiteness or
algebraicity of `L / K` is assumed: for transcendental `L / K`, the field `L(X)` is not algebraic
over the image of `K(X)`.

The coefficient map does not change the order at the place `X = 0`: a polynomial has the same
multiplicity of the root `0` before and after applying `f` to its coefficients. Together with
`RatFunc.leadingCoeffAtZero_mapRingHom`, this says that the order and the leading coefficient of
the expansion at `X = 0` are natural in the field of constants, which is what makes constructions
that read only these two invariants, such as specialization at `X = 0`, commute with field
embeddings.

The orders at the other places of `L(X)` are given by a dictionary. The order at infinity does not
change, since `f` preserves the degrees of the normalized numerator and denominator. For an
irreducible polynomial `q` over `L` there are two cases.

* If `q` divides the image of an irreducible `p` over `K`, with multiplicity `e`, then the order
  at `q` of the image of a rational function is `e` times its order at `p`: the place of `q` lies
  over the place of `p` with ramification index `e`.
* If `q` divides the image of no irreducible polynomial over `K`, then the images of all rational
  functions have order zero at `q`: the place of `q` is trivial on the image of `K(X)`. For
  instance, for `L = K(u)` with `u` transcendental, `q = X - u` divides the image of no nonzero
  polynomial over `K`.

## Main results

* `TauCeti.Place.ord_adicOfIrreducible_X_mapRingHom`: the order at `X = 0` of the image of a
  rational function under a coefficient map is its order at `X = 0`.
* `TauCeti.Place.ord_infty_mapRingHom`: the order at infinity of the image is the order at
  infinity.
* `TauCeti.Place.ord_adicOfIrreducible_mapRingHom_of_dvd_map`: the order at `q` of the image is
  `e` times the order at `p`, when `q` divides the image of `p` with multiplicity `e`.
* `TauCeti.Place.ord_adicOfIrreducible_mapRingHom_eq_zero`: the order at `q` of the image is zero
  when `q` divides the image of no irreducible polynomial.
-/

public section

open Polynomial
open scoped nonZeroDivisors

namespace TauCeti.Place

variable {K L : Type*} [Field K] [Field L]

/-- A field embedding `f : K →+* L` applied to the coefficients does not change the order of a
rational function at the place `X = 0`. -/
@[simp]
theorem ord_adicOfIrreducible_X_mapRingHom (f : K →+* L)
    (hf : K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f)) (x : RatFunc K) :
    (adicOfIrreducible (irreducible_X (R := L))).ord
        (RatFunc.mapRingHom (Polynomial.mapRingHom f) hf x) =
      (adicOfIrreducible (irreducible_X (R := K))).ord x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  -- both sides are the multiplicity of `X` in the numerator of `x` minus that in its denominator,
  -- and the coefficient map preserves both multiplicities
  have hnum : x.num.map f ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr (x.num_ne_zero hx)
  have hden : x.denom.map f ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr x.denom_ne_zero
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [ord_adicOfIrreducible (f := x), map_div₀, TauCeti.RatFunc.mapRingHom_algebraMap,
    TauCeti.RatFunc.mapRingHom_algebraMap, coe_mapRingHom,
    ord_div _ (RatFunc.algebraMap_ne_zero hnum) (RatFunc.algebraMap_ne_zero hden)]
  simp [ord_adicOfIrreducible_algebraMap, multiplicity_X_map f.injective]

/-- A field embedding `f : K →+* L` applied to the coefficients does not change the order of a
rational function at infinity: it preserves the degrees of the normalized numerator and
denominator. -/
theorem ord_infty_mapRingHom (f : K →+* L)
    (hf : K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f)) (x : RatFunc K) :
    (infty L).ord (RatFunc.mapRingHom (Polynomial.mapRingHom f) hf x) = (infty K).ord x := by
  simp only [ord_infty, RatFunc.intDegree, RatFunc.num_mapRingHom, RatFunc.denom_mapRingHom,
    natDegree_map, neg_sub]

/-- **Orders at a place lying over a finite place.** Let `f : K →+* L` be a field embedding, `p` an
irreducible polynomial over `K` and `q` an irreducible polynomial over `L` dividing the image of `p`
with multiplicity `e`. Then the order at `q` of the image of a rational function under the
coefficient map is `e` times its order at `p`. -/
theorem ord_adicOfIrreducible_mapRingHom_of_dvd_map (f : K →+* L)
    (hf : K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f)) {p : K[X]} {q : L[X]}
    (hp : Irreducible p) (hq : Irreducible q) (hqp : q ∣ p.map f) (x : RatFunc K) :
    (adicOfIrreducible hq).ord (RatFunc.mapRingHom (Polynomial.mapRingHom f) hf x) =
      multiplicity q (p.map f) * (adicOfIrreducible hp).ord x := by
  -- Both orders are differences of multiplicities in the normalized numerator and denominator,
  -- which the coefficient map carries to the normalized numerator and denominator of the image.
  rw [ord_adicOfIrreducible hq, ord_adicOfIrreducible hp, RatFunc.num_mapRingHom,
    RatFunc.denom_mapRingHom, multiplicity_map_of_dvd_map f hp hq.prime hqp x.num,
    multiplicity_map_of_dvd_map f hp hq.prime hqp x.denom]
  push_cast
  ring

/-- **Orders at a place trivial on the constant extension.** Let `f : K →+* L` be a field embedding
and `q` an irreducible polynomial over `L` dividing the image of no irreducible polynomial over
`K`. Then the image of every rational function under the coefficient map has order zero at `q`. -/
theorem ord_adicOfIrreducible_mapRingHom_eq_zero (f : K →+* L)
    (hf : K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f)) {q : L[X]} (hq : Irreducible q)
    (h : ∀ p : K[X], Irreducible p → ¬q ∣ p.map f) (x : RatFunc K) :
    (adicOfIrreducible hq).ord (RatFunc.mapRingHom (Polynomial.mapRingHom f) hf x) = 0 := by
  -- `q` divides the image of no nonzero polynomial: it would divide the image of one of its
  -- irreducible factors.
  have hg (g : K[X]) : multiplicity q (g.map f) = 0 := by
    rcases eq_or_ne g 0 with rfl | hg
    · simp only [Polynomial.map_zero, multiplicity_zero_right]
    refine multiplicity_eq_zero_of_not_dvd fun hdvd ↦ ?_
    obtain ⟨p, hp⟩ := Factors.exists_dvd_map f hg hq.prime hdvd
    exact h p p.irreducible hp
  rw [ord_adicOfIrreducible hq, RatFunc.num_mapRingHom, RatFunc.denom_mapRingHom, hg, hg,
    Nat.cast_zero, sub_zero]

end TauCeti.Place
