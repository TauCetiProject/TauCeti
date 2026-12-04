/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The characteristic polynomial of a `p ^ k`-th power in characteristic `p`

Over a commutative ring `K` of exponential characteristic `p`, the characteristic polynomial of
`M ^ (p ^ k)` is that of `M` with its coefficients raised to the power `p ^ k`, in the form
`expand K (p ^ k) (M ^ p ^ k).charpoly = M.charpoly ^ p ^ k`
(`Matrix.expand_charpoly_pow_char_pow`, `LinearMap.expand_charpoly_pow_char_pow`): the
characteristic matrices satisfy `(X - M) ^ (p ^ k) = X ^ (p ^ k) - M ^ (p ^ k)`, since `X` commutes
with `M`. This generalizes Mathlib's `FiniteField.Matrix.charpoly_pow_card` from finite fields, and
the proof of `Matrix.expand_charpoly_pow_char_pow` is adapted from the proof of that lemma.

Over a field, `p ^ k`-th powers are injective on `K[X]`, so the characteristic polynomial of
`M ^ (p ^ k)` determines that of `M` (`LinearMap.charpoly_eq_of_charpoly_pow_char_pow_eq`). For a
representation of a finite group in characteristic `p` this reduces the characteristic polynomial
at an element `g` to the one at the `p`-regular element `g ^ (p ^ k)`, for `p ^ k` the `p`-part of
the order of `g`.

## Main results

* `Matrix.expand_charpoly_pow_char_pow`, `LinearMap.expand_charpoly_pow_char_pow`:
  `expand K (p ^ k) (M ^ p ^ k).charpoly = M.charpoly ^ p ^ k`.
* `LinearMap.charpoly_eq_of_charpoly_pow_char_pow_eq`: endomorphisms whose `p ^ k`-th powers have
  the same characteristic polynomial have the same characteristic polynomial.
-/

public section

open Polynomial

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K] (p : ℕ) [ExpChar K p]

/-- In exponential characteristic `p`, the characteristic polynomial of `M ^ (p ^ k)`, evaluated
at `X ^ (p ^ k)`, is the `p ^ k`-th power of that of `M`. The proof is adapted from Mathlib's
`FiniteField.Matrix.charpoly_pow_card`. -/
theorem expand_charpoly_pow_char_pow (k : ℕ) (M : Matrix n n K) :
    expand K (p ^ k) (M ^ p ^ k).charpoly = M.charpoly ^ p ^ k := by
  obtain hn | hn := isEmpty_or_nonempty n
  · simp [charpoly, det_isEmpty]
  unfold charpoly
  rw [AlgHom.map_det, ← coe_detMonoidHom, ← (detMonoidHom : Matrix n n K[X] →* K[X]).map_pow]
  apply congr_arg det
  refine matPolyEquiv.injective ?_
  rw [map_pow, matPolyEquiv_charmatrix, sub_pow_expChar_pow_of_commute _ _ (C M).commute_X,
    ← C_pow]
  -- `AlgHom.mapMatrix` and `RingHom.mapMatrix` both apply `expand` entrywise.
  have h := matPolyEquiv_eq_X_pow_sub_C (p ^ k) M
  rwa [RingHom.mapMatrix_apply, AlgHom.coe_toRingHom, ← AlgHom.mapMatrix_apply] at h

end Matrix

namespace LinearMap

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] (p : ℕ) [ExpChar R p]

/-- In exponential characteristic `p`, the characteristic polynomial of `f ^ (p ^ k)`, evaluated
at `X ^ (p ^ k)`, is the `p ^ k`-th power of that of `f`. -/
theorem expand_charpoly_pow_char_pow (k : ℕ) (f : Module.End R M) :
    expand R (p ^ k) (f ^ p ^ k).charpoly = f.charpoly ^ p ^ k := by
  classical
  let b := Module.Free.chooseBasis R M
  have hpow : toMatrix b b (f ^ p ^ k) = toMatrix b b f ^ p ^ k := map_pow (toMatrixAlgEquiv b) f _
  rw [← charpoly_toMatrix f b, ← charpoly_toMatrix (f ^ p ^ k) b, hpow,
    Matrix.expand_charpoly_pow_char_pow]

end CommRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (p : ℕ) [ExpChar K p]

/-- In exponential characteristic `p`, endomorphisms whose `p ^ k`-th powers have the same
characteristic polynomial have the same characteristic polynomial. -/
theorem charpoly_eq_of_charpoly_pow_char_pow_eq {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {k : ℕ} {f : Module.End K V} {g : Module.End K W}
    (h : (f ^ p ^ k).charpoly = (g ^ p ^ k).charpoly) : f.charpoly = g.charpoly := by
  refine iterateFrobenius_inj K[X] p k ?_
  rw [_root_.iterateFrobenius_def, _root_.iterateFrobenius_def, ← expand_charpoly_pow_char_pow,
    ← expand_charpoly_pow_char_pow, h]

end LinearMap
