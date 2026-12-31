/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic

import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Determinant non-divisibility under adically reflecting endomorphisms

Over a `(p)`-adically Hausdorff commutative ring `A` (`[IsHausdorff (Ideal.span {p}) A]`) equipped
with a ring endomorphism `φ : A →+* A` reflecting divisibility by powers of `p`, any matrix
equation `Q.map φ = C * (Q * B)` with `Q.det ≠ 0` forces `¬ p ∣ B.det`
(`Matrix.not_dvd_det_of_map_eq_mul`).

In the typical setting of a Frobenius lift `φ` reflecting `p`-power divisibility on a `p`-adically
separated ring (such as a discrete valuation ring with uniformizer `p`), this shows that the
Frobenius matrix `B` of a frame with `Q.det ≠ 0` has determinant not divisible by `p` (and hence
invertible modulo `p` when `(p)` is maximal, e.g. in the discrete valuation ring case).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean` (`constantCoeff_det_ne_zero`).
-/

public section

namespace Matrix

/-- If `A` is `(p)`-adically Hausdorff and `φ : A →+* A` reflects divisibility by powers of `p`,
then any semilinear matrix relation `Q.map φ = C * (Q * B)` with `Q.det ≠ 0` forces `¬ p ∣ B.det`.
In particular, for a Frobenius lift reflecting divisibility by powers of `p` on a `p`-adically
separated ring, the Frobenius matrix `B` of a frame with `Q.det ≠ 0` has determinant not divisible
by `p`. -/
theorem not_dvd_det_of_map_eq_mul {d A : Type*} [Fintype d] [DecidableEq d] [CommRing A]
    {φ : A →+* A} {p : A} [IsHausdorff (Ideal.span {p}) A] {Q B C : Matrix d d A}
    (hφ : ∀ (n : ℕ) (x : A), p ^ n ∣ φ x → p ^ n ∣ x)
    (hQ : Q.det ≠ 0) (hB : Q.map φ = C * (Q * B)) :
    ¬ p ∣ B.det := by
  intro hp
  refine hQ (IsHausdorff.eq_zero_of_forall_pow_dvd p fun n ↦ ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    refine hφ (n + 1) Q.det ?_
    have hdet : φ Q.det = (Q.map φ).det := φ.map_det Q
    rw [hdet, hB, det_mul, det_mul, pow_succ]
    exact (mul_dvd_mul ih hp).mul_left C.det

end Matrix
