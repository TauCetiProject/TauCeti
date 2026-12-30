/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Companion matrices in the general linear group

The companion matrix of a monic polynomial `p` of degree `d` has determinant `(-1) ^ d * p(0)`, so
it is invertible exactly when the constant coefficient of `p` is a unit. Then it is an element
`Polynomial.Monic.companionGL` of `GL (Fin d) R`, for any `d` equal to the degree of `p`: this puts
the companion matrices of several polynomials of the same degree in one group, where they can be
multiplied and generate subgroups.

The inverse of the companion matrix of `p` has the monic reversal `p(0)⁻¹ X ^ d p(1 / X)` as its
characteristic polynomial. If `p` and `q` have the same degree, their companion matrices differ only
in the last column, so `C(p)⁻¹ C(q)` differs from the identity by a matrix of rank at most one, and
of rank exactly one when `p ≠ q` and the coefficients form a domain. This is how pseudoreflections
arise from pairs of companion matrices in Levelt's description of hypergeometric monodromy.

## Main declarations

* `Polynomial.Monic.companionGL`: the companion matrix as an element of `GL (Fin d) R`.
* `Polynomial.Monic.det_companionGL`, `Polynomial.Monic.charpoly_companionGL` and
  `Polynomial.Monic.charpoly_inv_companionGL`: its determinant, its characteristic polynomial and
  that of its inverse.
* `Polynomial.Monic.map_companionGL`: compatibility with ring homomorphisms.
* `Polynomial.Monic.rank_inv_companionGL_mul_companionGL_sub_one_eq_one`: `C(p)⁻¹ C(q) - 1` has
  rank one if `p ≠ q`.

## References

* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function `ₙFₙ₋₁`*, Invent. Math.
  95 (1989), 325–354, §3.
-/

public section

open Matrix

namespace Polynomial.Monic

variable {R : Type*} [CommRing R] {p q : R[X]} {d : ℕ}

/-- The companion matrix of a monic polynomial `p` of degree `d` with unit constant coefficient, as
an element of `GL (Fin d) R`. -/
noncomputable def companionGL (hp : p.Monic) (hd : p.natDegree = d) (h0 : IsUnit (p.coeff 0)) :
    GL (Fin d) R :=
  GeneralLinearGroup.mk'' (Matrix.reindex (finCongr hd) (finCongr hd) p.companion) <| by
    rw [det_reindex_self, det_companion hp]
    exact (isUnit_one.neg.pow _).mul h0

variable (hp : p.Monic) (hd : p.natDegree = d) (h0 : IsUnit (p.coeff 0))

theorem coe_companionGL : (hp.companionGL hd h0 : Matrix (Fin d) (Fin d) R) =
    Matrix.reindex (finCongr hd) (finCongr hd) p.companion :=
  (rfl)

/-- Equal polynomials have equal companion matrices, whatever the proofs. -/
theorem companionGL_congr (hq : q.Monic) (hqd : q.natDegree = d) (hq0 : IsUnit (q.coeff 0))
    (h : p = q) : hp.companionGL hd h0 = hq.companionGL hqd hq0 := by
  subst h
  rfl

/-- Relabelling the companion matrix along an equality of sizes. -/
theorem reindex_companionGL {e : ℕ} (h : d = e) :
    GeneralLinearGroup.reindex R (finCongr h) (hp.companionGL hd h0) =
      hp.companionGL (hd.trans h) h0 := by
  subst h
  rw [finCongr_refl, GeneralLinearGroup.reindex_refl, MulEquiv.refl_apply]

/-- The companion matrix is compatible with ring homomorphisms. -/
@[simp]
theorem map_companionGL {S : Type*} [CommRing S] [Nontrivial S] (φ : R →+* S) :
    GeneralLinearGroup.map φ (hp.companionGL hd h0) =
      (hp.map φ).companionGL ((hp.natDegree_map φ).trans hd)
        (by rw [coeff_map]; exact h0.map φ) := by
  subst hd
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_map_apply, coe_companionGL, coe_companionGL, finCongr_refl,
    reindex_refl_refl, map_companion hp]

/-- The determinant of the companion matrix of `p` is `(-1) ^ d * p(0)`. -/
@[simp]
theorem det_companionGL :
    (hp.companionGL hd h0 : Matrix (Fin d) (Fin d) R).det = (-1) ^ d * p.coeff 0 := by
  rw [coe_companionGL, det_reindex_self, det_companion hp, hd]

/-- The characteristic polynomial of the companion matrix of `p` is `p`. -/
@[simp]
theorem charpoly_companionGL : (hp.companionGL hd h0 : Matrix (Fin d) (Fin d) R).charpoly = p := by
  rw [coe_companionGL, charpoly_reindex, charpoly_companion hp]

/-- The characteristic polynomial of the inverse of the companion matrix of `p` is the reversal of
`p`, normalised to be monic. -/
theorem charpoly_inv_companionGL :
    (hp.companionGL hd h0 : Matrix (Fin d) (Fin d) R)⁻¹.charpoly =
      C (Ring.inverse (p.coeff 0)) * p.reverse := by
  -- The determinant is `(-1) ^ d * p(0)`, and its sign cancels that of `charpoly_inv`.
  have hinv : Ring.inverse ((-1 : R) ^ d) = (-1) ^ d := by
    simpa using Ring.inverse_unit ((-1 : Rˣ) ^ d)
  have hcoeff : (-1) ^ d * Ring.inverse ((-1) ^ d * p.coeff 0) = Ring.inverse (p.coeff 0) := by
    rw [Ring.mul_inverse_rev, hinv, mul_left_comm, ← mul_pow]
    simp
  rw [charpoly_inv _ (Units.isUnit _), ← reverse_charpoly, charpoly_companionGL, det_companionGL,
    Fintype.card_fin, ← hcoeff]
  simp

/-- For two monic polynomials of the same degree, `C(p)⁻¹ C(q)` differs from the identity by a
matrix of rank at most one. -/
theorem rank_inv_companionGL_mul_companionGL_sub_one_le_one (hq : q.Monic) (hqd : q.natDegree = d)
    (hq0 : IsUnit (q.coeff 0)) :
    (((hp.companionGL hd h0)⁻¹ * hq.companionGL hqd hq0 : GL (Fin d) R) - 1 :
      Matrix (Fin d) (Fin d) R).rank ≤ 1 := by
  rw [Units.val_mul, rank_mul_sub_one_comm, rank_mul_inv_sub_one]
  subst hd
  rw [coe_companionGL, coe_companionGL, finCongr_refl, reindex_refl_refl]
  exact rank_reindex_companion_sub_companion_le_one hqd

/-- For distinct monic polynomials of the same degree over a domain, `C(p)⁻¹ C(q)` differs from the
identity by a matrix of rank one. -/
theorem rank_inv_companionGL_mul_companionGL_sub_one_eq_one [IsDomain R] (hq : q.Monic)
    (hqd : q.natDegree = d) (hq0 : IsUnit (q.coeff 0)) (hne : p ≠ q) :
    (((hp.companionGL hd h0)⁻¹ * hq.companionGL hqd hq0 : GL (Fin d) R) - 1 :
      Matrix (Fin d) (Fin d) R).rank = 1 := by
  rw [Units.val_mul, rank_mul_sub_one_comm, rank_mul_inv_sub_one]
  subst hd
  rw [coe_companionGL, coe_companionGL, finCongr_refl, reindex_refl_refl]
  exact rank_reindex_companion_sub_companion_eq_one hp hq hqd hne

end Polynomial.Monic
