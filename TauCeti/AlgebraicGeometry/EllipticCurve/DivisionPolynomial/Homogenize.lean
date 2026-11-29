/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.RingTheory.Polynomial.Resultant.BinaryForm
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Resultant
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Homogeneous division polynomials

The `x`-coordinate of multiplication on a nonsingular Weierstrass curve gives the Lattès
map on the projective line. See [J. Milnor, *On Lattès maps*](https://arxiv.org/abs/math/0402147v2),
§2.

* `WeierstrassCurve.aeval_homogenize_Φ_one_zero` and
  `WeierstrassCurve.aeval_homogenize_ΨSq_one_zero` give the values `1` and `0` of the
  degree-`n.natAbs ^ 2` homogenizations at `![1, 0]` (ArithmeticDynamics/README.md, §6.3).
* `WeierstrassCurve.isUnit_binaryResultant_Φ_ΨSq` shows that the degree-`n.natAbs ^ 2`
  homogenizations have unit resultant if the discriminant is a unit. For `n ≠ 0`, this rules
  out common projective zeros after any field base change.
* `WeierstrassCurve.binaryResultant_Φ_two_ΨSq_two` gives the binary resultant `Δ ^ 2` of the
  doubling lift over any commutative ring. Thus this resultant is a unit exactly when `Δ` is a unit.

The evaluations use `Polynomial.aeval_homogenize_of_eq_zero`, `WeierstrassCurve.coeff_Φ`, and
`WeierstrassCurve.natDegree_ΨSq_le`. The resultant proofs use
`WeierstrassCurve.isCoprime_Φ_ΨSq`, `Polynomial.Monic.resultant_of_le`,
`WeierstrassCurve.resultant_Φ_two_ΨSq_two`, and `Polynomial.binaryResultant_homogenize`.
-/

public section

namespace WeierstrassCurve

open Polynomial

/-- The degree-`n.natAbs ^ 2` homogenization of `Φ n`, the numerator of the
multiplication Lattès lift, evaluates to `1` at the representative `![1, 0]` of infinity. -/
@[simp↓]
theorem aeval_homogenize_Φ_one_zero {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (n : ℤ) :
    MvPolynomial.aeval (![1, 0] : Fin 2 → R) ((W.Φ n).homogenize (n.natAbs ^ 2)) = 1 := by
  rw [aeval_homogenize_of_eq_zero _ _ _ (by simp)]
  simp only [Matrix.cons_val_zero, one_pow, mul_one, Algebra.algebraMap_self_apply, W.coeff_Φ]

/-- The degree-`n.natAbs ^ 2` homogenization of `ΨSq n`, the denominator of the
multiplication Lattès lift, evaluates to `0` at the representative `![1, 0]` of infinity. -/
@[simp↓]
theorem aeval_homogenize_ΨSq_one_zero {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (n : ℤ) :
    MvPolynomial.aeval (![1, 0] : Fin 2 → R) ((W.ΨSq n).homogenize (n.natAbs ^ 2)) = 0 := by
  rw [aeval_homogenize_of_eq_zero _ _ _ (by simp)]
  simp only [Matrix.cons_val_zero, one_pow, mul_one, Algebra.algebraMap_self_apply]
  by_cases hn : n = 0
  · subst n
    rw [W.ΨSq_zero, coeff_zero]
  have hpos : 0 < n.natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr hn) _
  have hdeg : (W.ΨSq n).natDegree < n.natAbs ^ 2 :=
    (W.natDegree_ΨSq_le n).trans_lt (Nat.sub_lt hpos Nat.zero_lt_one)
  exact coeff_eq_zero_of_natDegree_lt hdeg

/-- If the discriminant is a unit, the degree-`n.natAbs ^ 2` homogenizations of `Φ n` and
`ΨSq n` have unit binary resultant. This certifies that the multiplication Lattès lift for
`n ≠ 0` has no common projective zero after base change to any field. -/
theorem isUnit_binaryResultant_Φ_ΨSq {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (n : ℤ) (hΔ : IsUnit W.Δ) :
    IsUnit (MvPolynomial.binaryResultant ((W.Φ n).homogenize (n.natAbs ^ 2))
      ((W.ΨSq n).homogenize (n.natAbs ^ 2)) (n.natAbs ^ 2) (n.natAbs ^ 2)) := by
  rw [binaryResultant_homogenize]
  -- A nonunit resultant would vanish over some residue field.
  by_contra hres
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hres
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let φ := Ideal.Quotient.mk m
  have hzero : φ ((W.Φ n).resultant (W.ΨSq n) (n.natAbs ^ 2) (n.natAbs ^ 2)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hΔm : (W.map φ).Δ ≠ 0 := by
    rw [map_Δ]
    exact (hΔ.map φ).ne_zero
  have hcop := (W.map φ).isCoprime_Φ_ΨSq n hΔm
  have hmonic : ((W.map φ).Φ n).Monic := Monic.def.mpr ((W.map φ).leadingCoeff_Φ n)
  have hdeg : ((W.map φ).ΨSq n).natDegree ≤ n.natAbs ^ 2 :=
    ((W.map φ).natDegree_ΨSq_le n).trans (Nat.sub_le _ _)
  have hzero' : ((W.map φ).Φ n).resultant ((W.map φ).ΨSq n) = 0 := by
    rw [← hmonic.resultant_of_le hdeg, natDegree_Φ]
    rw [map_Φ, map_ΨSq]
    simpa only [resultant_map_map] using hzero
  exact (resultant_ne_zero _ _ hcop) hzero'

/-- The binary resultant of the degree-four homogenizations for Weierstrass doubling is
`Δ ^ 2` over any commutative ring, including in characteristic two. -/
@[simp↓]
theorem binaryResultant_Φ_two_ΨSq_two {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    MvPolynomial.binaryResultant ((W.Φ 2).homogenize 4) ((W.ΨSq 2).homogenize 4) 4 4 =
      W.Δ ^ 2 := by
  rw [binaryResultant_homogenize, W.resultant_Φ_two_ΨSq_two]

end WeierstrassCurve
