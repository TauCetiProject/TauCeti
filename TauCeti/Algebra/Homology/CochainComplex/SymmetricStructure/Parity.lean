/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.CochainComplex.SymmetricStructure
public import TauCeti.Algebra.Homology.EulerCharacteristic.Cancellation
import TauCeti.Algebra.Regular.SMul
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Parity of the semicharacteristic of a strict symmetric complex

Let `S` be an `ε`-symmetric structure of dimension `n = 2m + 1` on a cochain complex `C`, with
`ε = (-1)^m`: a symmetric structure of dimension `1`, a skew-symmetric one of dimension `3`, and
so on. Closedness and `ε`-symmetry combine to make the form `(x, y) ↦ T(d x, y)` on `C^m`, where
`d : C^m ⟶ C^(m+1)` is the middle differential, skew-symmetric, hence alternating when `2` is
a non-zero-divisor. If `S` is strict, this form has radical `ker d` over a field, so the middle
differential has even rank. By Euler cancellation
(`CochainComplex.homologyEulerCharLE_modEq_sum_finrank_of_skew`), the semicharacteristic
`χ≤m(C) = ∑_{q ≤ m} (-1)^q dim H^q(C)` then has the parity of the unsigned sum
`∑_{q ≤ m} dim C^q` of the term dimensions.

All three hypotheses matter. Over `𝔽₂`, the complex `𝔽₂ ⟶ 𝔽₂` in degrees `0, 1` with
differential `1` and cross pairing `1` is strict and symmetric of dimension `1`, with `χ≤0 = 0`
and lower term sum `1`. Over any field, the same complex with the cross pairing `1` in one order
and `-1` in the other is strict and skew-symmetric of dimension `1`, with the same values. A
structure that is only Poincaré does not suffice either: the complex `K ⟶ K` with differential
`1` and zero pairing is Poincaré, since it is contractible.

In a family of strict complexes the cohomology dimensions, and with them the semicharacteristic,
can jump, while the term dimensions cannot; this is why the parity is expressed through the terms.

## Main results

* `CochainComplex.SymmetricStructure.pairing_d_eq_neg_pairing_d_swap`: in dimension `2m + 1` with
  symmetry sign `(-1)^m`, `T(d x, y) = -T(d y, x)` for `x, y` of degree `m`.
* `CochainComplex.SymmetricStructure.isAlt_pairing_comp_d`: hence `(x, y) ↦ T(d x, y)` is an
  alternating form on `C^m` when `2` is a non-zero-divisor.
* `CochainComplex.SymmetricStructure.IsStrict.even_finrank_range_d`: for a strict such structure
  over a field of characteristic different from two, the middle differential has even rank.
* `CochainComplex.SymmetricStructure.IsStrict.homologyEulerCharLE_modEq_sum_finrank`: **parity of
  the semicharacteristic**, `χ≤m(C) ≡ ∑_{q ≤ m} dim C^q (mod 2)` for a strict such structure on a
  complex bounded below, over a field of characteristic different from two.

## References

* A. Abdurrahman, A. Venkatesh, *Symplectic L-functions and symplectic Reidemeister torsion
  (mod squares)*, arXiv:2303.13436v1, Appendix A.6, (A.11)–(A.12).
-/

public section

open CategoryTheory Module

universe u

namespace CochainComplex.SymmetricStructure

section CommRing

variable {R : Type u} [CommRing R] {C : CochainComplex (ModuleCat.{u} R) ℤ} {n : ℤ} {ε : ℤˣ}
  (S : SymmetricStructure C n ε) (m : ℤ) (hn : 2 * m + 1 = n) (hε : ε = m.negOnePow)

include hn hε

/-- In dimension `2m + 1` with symmetry sign `(-1)^m`, the form `(x, y) ↦ T(d x, y)` on `C^m` is
skew-symmetric: `T(d x, y) = -T(d y, x)`. -/
theorem pairing_d_eq_neg_pairing_d_swap (x y : C.X m) :
    S.pairing (m + 1) m (by omega) ((C.d m (m + 1)).hom x) y =
      -S.pairing (m + 1) m (by omega) ((C.d m (m + 1)).hom y) x := by
  -- Closedness moves `d` to the second argument with the sign `-(-1)^m`, and `(-1)^m`-symmetry
  -- swaps the arguments back with the sign `(-1)^m (-1)^(m (m + 1)) = (-1)^m`.
  subst hε
  rw [S.pairing_d_eq_neg_pairing_d m (m + 1) m (m + 1) rfl rfl (by omega),
    S.pairing_symm m (m + 1) (by omega), smul_smul, Int.negOnePow_even _ (Int.even_mul_succ_self m),
    mul_one, Int.units_mul_self, one_smul]

/-- In dimension `2m + 1` with symmetry sign `(-1)^m`, the form `(x, y) ↦ T(d x, y)` on `C^m` is
alternating when `2` is a non-zero-divisor of `R`. -/
theorem isAlt_pairing_comp_d (h2 : IsSMulRegular R (2 : R)) :
    LinearMap.BilinForm.IsAlt
      ((S.pairing (m + 1) m (by omega)).comp (C.d m (m + 1)).hom :
        LinearMap.BilinForm R (C.X m)) :=
  fun x ↦ h2.eq_zero_of_eq_neg (S.pairing_d_eq_neg_pairing_d_swap m hn hε x x)

end CommRing

section Field

variable {K : Type u} [Field K] [NeZero (2 : K)] {C : CochainComplex (ModuleCat.{u} K) ℤ} {n : ℤ}
  {ε : ℤˣ} {S : SymmetricStructure C n ε}

/-- For a strict `(-1)^m`-symmetric structure of dimension `2m + 1` over a field of characteristic
different from two, the middle differential `d : C^m ⟶ C^(m+1)` has even rank. -/
theorem IsStrict.even_finrank_range_d (hS : S.IsStrict) (m : ℤ) (hn : 2 * m + 1 = n)
    (hε : ε = m.negOnePow) : Even (finrank K (LinearMap.range (C.d m (m + 1)).hom)) := by
  refine LinearMap.BilinForm.IsAlt.even_finrank_range_of_ker_eq (S.isAlt_pairing_comp_d m hn hε
    ((isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K))).isSMulRegular K)) ?_
  -- The form `(x, y) ↦ T(d x, y)` has radical `ker d`, because strictness makes `T` injective.
  exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot_of_injective
    (S.isStrict_iff_bijective_pairing.1 hS (m + 1) m (by omega)).injective)

/-- **Parity of the semicharacteristic.** For a strict `(-1)^m`-symmetric structure of dimension
`2m + 1` on a complex concentrated in degrees at least `a`, over a field of characteristic
different from two, the semicharacteristic `χ≤m(C) = ∑_{q ≤ m} (-1)^q dim H^q(C)` has the parity
of the sum `∑_{q ≤ m} dim C^q` of the term dimensions. -/
theorem IsStrict.homologyEulerCharLE_modEq_sum_finrank (hS : S.IsStrict) (a m : ℤ)
    [C.IsStrictlyGE a] (hn : 2 * m + 1 = n) (hε : ε = m.negOnePow) :
    C.homologyEulerCharLE m ≡ ∑ q ∈ Finset.Icc a m, (finrank K (C.X q) : ℤ) [ZMOD 2] :=
  C.homologyEulerCharLE_modEq_sum_finrank_of_skew a m
    (fun q _ ↦ have := hS.isReflexive q; inferInstance) (S.pairing (m + 1) m (by omega))
    (S.isStrict_iff_bijective_pairing.1 hS (m + 1) m (by omega)).injective.injOn
    (S.pairing_d_eq_neg_pairing_d_swap m hn hε)

end Field

end CochainComplex.SymmetricStructure
