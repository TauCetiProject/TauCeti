/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.SingularPointCount
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.Finite.Galois.Group

/-!
# Point counts of a nonsplit node over the finite extensions

Let `W` be a Weierstrass model over a finite field `F` with `q` elements which has a nonsplit
node: `Δ = 0` and the node polynomial, whose roots are the slopes of the two tangent lines at the
node, has no root in `F`. Over `F` its Frobenius trace is `-1`
(`WeierstrassCurve.frobeniusTrace_eq_neg_one_of_not_splits`), so it has `q + 2` points, the node
and the point at infinity included.

This file follows the count up every finite extension `L` of `F`, of degree `n`. The node
polynomial is an irreducible quadratic over `F`, so it acquires a root in `L`, and with it splits,
exactly when `n` is even. Hence the node of `W` stays nonsplit over the odd-degree extensions and
becomes split over the even-degree ones, and the trace of `W` over `L` is `(-1) ^ n`. With
`Q = q ^ n` elements in `L`, the model has `Q + 1 - (-1) ^ n` points over `L`: `Q + 2` for odd
`n` and `Q` for even `n`. A split node, by contrast, has `Q` points over every extension.

The statements are about the singular Weierstrass equation only: every solution of its affine
equation is counted, the node included, as `WeierstrassCurve.pointCount` does.

## Main results

* `WeierstrassCurve.splits_nodePolynomial_map_iff_even_finrank`: a node polynomial that does not
  split over `F` splits over a finite extension `L` exactly when `[L : F]` is even.
* `WeierstrassCurve.frobeniusTrace_baseChange_of_not_splits`: the Frobenius trace of a model with
  a nonsplit node over a finite extension `L` is `(-1) ^ [L : F]`.
* `WeierstrassCurve.pointCount_baseChange_of_not_splits`: such a model has
  `q ^ n + 1 - (-1) ^ n` points over an extension of degree `n`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.2.5 and VII.5.
* S. Schröer, *There is no Enriques surface over the integers*, arXiv:2004.07025v3, §3,
  Proposition 3.2 (the count `q + 2` of a nonsplit node of type `I₁`).
-/

public section

open Module Polynomial

namespace WeierstrassCurve

section NonsplitNode

variable {F : Type*} [Field F] (W : WeierstrassCurve F) {L : Type*} [Field L] [Algebra F L]
  [Finite L]

/-- **A nonsplit node splits exactly over the even-degree extensions.** If the node polynomial of
`W` does not split over `F`, it is an irreducible quadratic, so over a finite field extension `L`
of `F` it splits exactly when `[L : F]` is even. -/
theorem splits_nodePolynomial_map_iff_even_finrank (hs : ¬ W.nodePolynomial.Splits) :
    (W.nodePolynomial.map (algebraMap F L)).Splits ↔ Even (finrank F L) := by
  have : Finite F := Finite.of_injective _ (algebraMap F L).injective
  have : FiniteDimensional F L := .of_finite
  have hc₄ : W.c₄ ≠ 0 :=
    W.map_c₄_ne_zero_of_not_splits (RingHom.id F) (by rwa [Polynomial.map_id])
  have hdeg : W.nodePolynomial.natDegree = 2 := by
    rw [← Polynomial.map_id (p := W.nodePolynomial), W.nodePolynomial_map_eq_quadratic]
    exact natDegree_quadratic hc₄
  -- a quadratic without a root is irreducible
  have hirr : Irreducible W.nodePolynomial :=
    (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 <|
      (roots_eq_zero_iff_not_isRoot (ne_zero_of_natDegree_gt (n := 0) (by omega))).2
        fun x hx ↦ hs (Splits.of_natDegree_eq_two hdeg hx)
  rw [hirr.splits_map_iff_natDegree_dvd_finrank L, hdeg, even_iff_two_dvd]

/-- **The Frobenius trace of a nonsplit node over a finite extension.** If `W` has a nonsplit node
over `F`, then over a finite field extension `L` of `F` its Frobenius trace is `(-1) ^ [L : F]`:
the node stays nonsplit, with trace `-1`, over an extension of odd degree, and becomes split, with
trace `1`, over one of even degree. -/
theorem frobeniusTrace_baseChange_of_not_splits (hΔ : W.Δ = 0)
    (hs : ¬ W.nodePolynomial.Splits) :
    (W.baseChange L).frobeniusTrace = (-1) ^ finrank F L := by
  have hΔL : (W.baseChange L).Δ = 0 := by rw [baseChange, map_Δ, hΔ, map_zero]
  have hsL := W.splits_nodePolynomial_map_iff_even_finrank (L := L) hs
  rw [← map_nodePolynomial] at hsL
  rcases Nat.even_or_odd (finrank F L) with he | ho
  · have hc₄ : W.c₄ ≠ 0 :=
      W.map_c₄_ne_zero_of_not_splits (RingHom.id F) (by rwa [Polynomial.map_id])
    rw [he.neg_one_pow]
    refine (W.baseChange L).frobeniusTrace_eq_one_of_splits hΔL ?_ (hsL.2 he)
    rw [baseChange, map_c₄]
    exact (_root_.map_ne_zero _).2 hc₄
  · rw [ho.neg_one_pow]
    exact (W.baseChange L).frobeniusTrace_eq_neg_one_of_not_splits hΔL
      fun h ↦ Nat.not_even_iff_odd.2 ho (hsL.1 h)

/-- **The point count of a nonsplit node over a finite extension.** If `W` has a nonsplit node
over a finite field `F` with `q` elements, then over a field extension `L` of `F` of degree `n` it
has `q ^ n + 1 - (-1) ^ n` points, the node and the point at infinity included: `q ^ n + 2` for
odd `n` and `q ^ n` for even `n`. -/
theorem pointCount_baseChange_of_not_splits (hΔ : W.Δ = 0) (hs : ¬ W.nodePolynomial.Splits) :
    ((W.baseChange L).pointCount : ℤ) =
      Nat.card F ^ finrank F L + 1 - (-1) ^ finrank F L := by
  have : Finite F := Finite.of_injective _ (algebraMap F L).injective
  have : FiniteDimensional F L := .of_finite
  have h := W.frobeniusTrace_baseChange_of_not_splits (L := L) hΔ hs
  rw [frobeniusTrace_def, Module.natCard_eq_pow_finrank (K := F)] at h
  push_cast at h
  linarith

end NonsplitNode

/-- The nodal cubic `y² + x y = x³ + x²` over `𝔽₂` has a nonsplit node, since `T² + T + 1` has
no root in `𝔽₂`; over `𝔽₈`, of odd degree `3`, it has `8 + 2 = 10` points. -/
example : ((⟨1, 1, 0, 0, 0⟩ : WeierstrassCurve (ZMod 2)).baseChange (GaloisField 2 3)).pointCount
    = 10 := by
  set W : WeierstrassCurve (ZMod 2) := ⟨1, 1, 0, 0, 0⟩
  have hΔ : W.Δ = 0 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    decide
  have hs : ¬ W.nodePolynomial.Splits := by
    rw [← Polynomial.map_id (p := W.nodePolynomial), W.nodePolynomial_map_eq_quadratic,
      splits_quadratic_iff_exists_root (by decide)]
    rintro ⟨x, hx⟩
    revert hx
    simp only [W, c₄, b₂, b₄, b₆, RingHom.id_apply]
    revert x
    decide
  have h := W.pointCount_baseChange_of_not_splits (L := GaloisField 2 3) hΔ hs
  rw [GaloisField.finrank 2 (by norm_num), Nat.card_zmod] at h
  have h10 : ((W.baseChange (GaloisField 2 3)).pointCount : ℤ) = 10 := by
    rw [h]
    norm_num
  exact_mod_cast h10

end WeierstrassCurve
