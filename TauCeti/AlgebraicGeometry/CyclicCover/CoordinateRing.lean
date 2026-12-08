/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.DedekindDomain.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.RingTheory.DedekindDomain.Basic
import TauCeti.RingTheory.RegularLocalRing.Hypersurface

/-!
# The affine ring of the cyclic cover `y ^ n = f(x)` of the line

For a field `K`, a natural number `n` and `f ∈ K[x]`, the ring
`TauCeti.CyclicCover.CoordinateRing K n f = K[x][y] ⧸ (y ^ n - f(x))` is the coordinate ring of
the affine curve `y ^ n = f(x)`, a cyclic cover of the affine line. When `n = p` is an odd prime
not dividing `deg f`, `f` is separable and `K` has characteristic zero, it is the coordinate ring
of the complement of the unique point at infinity on the smooth projective curve
`y ^ p = f(x)`. The rational points of the Jacobian of that curve are then the ideal classes of
this ring, which is the setting of descent by `1 - ζ` for Jacobians of such curves (Schaefer).

The equation `y ^ n - f` is monic in `y`, so for `n ≠ 0` the ring is free of rank `n` over `K[x]`,
with basis `1, y, …, y ^ (n - 1)`.

If `n ≠ 0` is coprime to `deg f`, then `y ^ n - f` is irreducible over `K[x]`: at the place at
infinity of `K(x)` the order of `f` is `-deg f`, so the valuative irreducibility criterion for
`X ^ n - C a` (`Valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one`) applies over `K(x)`, and
Gauss's lemma descends irreducibility to `K[x]`.

If `n` is invertible in `K` and `f` is separable, the curve `y ^ n = f(x)` is smooth: the equation
and its partial derivatives `-f'(x)` and `n y ^ (n - 1)` generate the unit ideal, because
`y ^ (n - 1)`, hence `y ^ n` and `f`, lie in the ideal they generate, and `f` and `f'` are
coprime. The Jacobian criterion for plane curves
(`MvPolynomial.isDedekindDomain_quotient_span_singleton`) then makes the ring a Dedekind domain
once the equation is irreducible.

## Main definitions

* `TauCeti.CyclicCover.CoordinateRing K n f`: the ring `K[x][y] ⧸ (y ^ n - f(x))`.

## Main results

* `TauCeti.CyclicCover.finrank_coordinateRing`: for `n ≠ 0`, the ring is free of rank `n` over
  `K[x]`.
* `TauCeti.CyclicCover.irreducible_X_pow_sub_C`: if `n ≠ 0` is coprime to `deg f`, then
  `y ^ n - f(x)` is irreducible over `K[x]`.
* `TauCeti.CyclicCover.isDedekindDomain_coordinateRing`: if `n` is invertible in `K`, `f` is
  separable and `y ^ n - f(x)` is irreducible, then the ring is a Dedekind domain.
* `TauCeti.CyclicCover.isDedekindDomain_coordinateRing_of_coprime`: in particular it is a Dedekind
  domain when `n` is invertible in `K`, `f` is separable and `n` is coprime to `deg f`.

## References

* E. F. Schaefer, *Computing a Selmer group of a Jacobian using functions on the curve*,
  Math. Ann. 310 (1998), 447–471, Section 3.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.7.3.
-/

public section

open Polynomial

namespace TauCeti

namespace CyclicCover

variable (K : Type*) [Field K] (n : ℕ) (f : K[X])

/-- **The affine ring of the cyclic cover `y ^ n = f(x)`**: the ring `K[x][y] ⧸ (y ^ n - f(x))`,
with `x` the variable of `K[x]` and `y` the adjoined root. -/
abbrev CoordinateRing : Type _ :=
  AdjoinRoot (X ^ n - C f : K[X][X])

instance [NeZero n] : Module.Finite K[X] (CoordinateRing K n f) :=
  (monic_X_pow_sub_C f (NeZero.ne n)).finite_adjoinRoot

instance [NeZero n] : Module.Free K[X] (CoordinateRing K n f) :=
  (monic_X_pow_sub_C f (NeZero.ne n)).free_adjoinRoot

/-- **The affine ring of `y ^ n = f(x)` has rank `n` over `K[x]`**, with basis
`1, y, …, y ^ (n - 1)`. -/
theorem finrank_coordinateRing [NeZero n] :
    Module.finrank K[X] (CoordinateRing K n f) = n := by
  rw [(AdjoinRoot.powerBasis' (monic_X_pow_sub_C f (NeZero.ne n))).finrank,
    AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]

variable {K n f}

/-- **The equation of a cyclic cover is irreducible**: if `n ≠ 0` is coprime to `deg f`, then
`y ^ n - f(x)` is irreducible over `K[x]`. -/
theorem irreducible_X_pow_sub_C (hn : n ≠ 0) (hcop : n.Coprime f.natDegree) :
    Irreducible (X ^ n - C f : K[X][X]) := by
  -- by Gauss's lemma it suffices to work over `K(x)`, where `f` has order `-deg f` at infinity
  rw [(monic_X_pow_sub_C f hn).irreducible_iff_irreducible_map_fraction_map (K := RatFunc K),
    Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  refine (Place.infty K).valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one hn ?_
  rw [Place.ord_valuation, Place.ord_infty, RatFunc.intDegree_polynomial, Int.gcd_neg]
  exact hcop

/-- **The cyclic cover `y ^ n = f(x)` is smooth** when `n` is invertible in `K` and `f` is
separable: the equation and its two partial derivatives generate the unit ideal of `K[x, y]`. -/
private theorem span_equivMvPolynomial_pderiv_eq_top (hn : (n : K) ≠ 0) (hf : f.Separable) :
    Ideal.span {Bivariate.equivMvPolynomial K (X ^ n - C f),
      MvPolynomial.pderiv 0 (Bivariate.equivMvPolynomial K (X ^ n - C f)),
      MvPolynomial.pderiv 1 (Bivariate.equivMvPolynomial K (X ^ n - C f))} = ⊤ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact hn Nat.cast_zero)
  obtain ⟨a, b, hab⟩ := hf
  -- the partial derivatives are the images of `-f'(x)` and `(m + 1) y ^ m`
  have h0 : MvPolynomial.pderiv 0 (Bivariate.equivMvPolynomial K (X ^ (m + 1) - C f)) =
      Bivariate.equivMvPolynomial K (-C (derivative f)) := by
    rw [Bivariate.pderiv_zero_equivMvPolynomial]
    simp
  have h1 : derivative (X ^ (m + 1) - C f : K[X][X]) = C ((m + 1 : ℕ) : K[X]) * X ^ m := by
    simp
  -- `1 = -a (y ^ (m + 1) - f) - b (-f') + (m + 1)⁻¹ a y ((m + 1) y ^ m)`, as `a f + b f' = 1`
  have hJ : Ideal.span {X ^ (m + 1) - C f, -C (derivative f),
      derivative (X ^ (m + 1) - C f : K[X][X])} = ⊤ := by
    have hab' : C a * C f + C b * C (derivative f) = (1 : K[X][X]) := by
      rw [← map_mul, ← map_mul, ← map_add, hab, map_one]
    have hu : C ((m + 1 : ℕ) : K[X]) * C (C ((m + 1 : ℕ) : K)⁻¹) = (1 : K[X][X]) := by
      rw [← map_natCast C, ← map_mul, ← map_mul, mul_inv_cancel₀ hn, map_one, map_one]
    rw [h1, Ideal.eq_top_iff_one]
    have key : (1 : K[X][X]) = -C a * (X ^ (m + 1) - C f) - C b * (-C (derivative f)) +
        C a * X * C (C ((m + 1 : ℕ) : K)⁻¹) * (C ((m + 1 : ℕ) : K[X]) * X ^ m) := by
      linear_combination (-1 : K[X][X]) * hab' - (C a * X ^ (m + 1)) * hu
    rw [key]
    exact Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  rw [h0, Bivariate.pderiv_one_equivMvPolynomial, ← Ideal.map_top
    (Bivariate.equivMvPolynomial K), ← hJ, Ideal.map_span]
  simp [Set.image_insert_eq]

/-- **The affine ring of a smooth cyclic cover is a Dedekind domain.** If `n` is invertible in
`K`, `f` is separable and `y ^ n - f(x)` is irreducible over `K[x]`, then
`K[x][y] ⧸ (y ^ n - f(x))` is a Dedekind domain. -/
theorem isDedekindDomain_coordinateRing (hn : (n : K) ≠ 0) (hf : f.Separable)
    (hirr : Irreducible (X ^ n - C f : K[X][X])) :
    IsDedekindDomain (CoordinateRing K n f) := by
  have := MvPolynomial.isDedekindDomain_quotient_span_singleton
    ((MulEquiv.irreducible_iff (Bivariate.equivMvPolynomial K)).mpr hirr)
    (span_equivMvPolynomial_pderiv_eq_top hn hf)
  exact .of_ringEquiv (Ideal.quotientEquiv _ (Ideal.span {Bivariate.equivMvPolynomial K _})
    (Bivariate.equivMvPolynomial K).toRingEquiv
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)).symm

/-- **The affine ring of `y ^ n = f(x)` is a Dedekind domain** when `n` is invertible in `K`, `f`
is separable and `n` is coprime to `deg f`. For a prime `n = p`, coprimality says `p ∤ deg f`. -/
theorem isDedekindDomain_coordinateRing_of_coprime (hn : (n : K) ≠ 0) (hf : f.Separable)
    (hcop : n.Coprime f.natDegree) :
    IsDedekindDomain (CoordinateRing K n f) :=
  isDedekindDomain_coordinateRing hn hf
    (irreducible_X_pow_sub_C (fun h ↦ hn (by rw [h, Nat.cast_zero])) hcop)

end CyclicCover

end TauCeti
