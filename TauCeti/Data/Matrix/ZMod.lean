/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Cancelling an integer matrix in `ZMod N`

Let `A` be a square integer matrix and let `p` be odd and prime to `det A`. If `N` divides `c * p`,
then in `ZMod N` a vector `x` killed by `2 * c` after applying `A` is already killed by `c`. This is
the cancellation `Matrix.eq_zero_of_mulVec_eq_zero_of_smul_eq_zero` of a matrix with determinant
prime to a scalar, for the matrix `2 A`, the scalar `p` and the vector `c • x`.

## Main results

* `Matrix.natCast_smul_eq_zero_of_two_smul_mulVec_eq_zero`: the cancellation of `2 A` in `ZMod N`.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Killing the `2 A`-image.** If `p` is odd and prime to `det A`, and `N` divides `c * p`, then
in `ZMod N` the vanishing of `(2 * c) • (A x)` forces `c • x = 0`: the determinant of `2 A` is prime
to `p`, and `c * p` vanishes in `ZMod N`. -/
theorem natCast_smul_eq_zero_of_two_smul_mulVec_eq_zero {A : Matrix ι ι ℤ} {N c p : ℕ}
    (hc : N ∣ c * p) (hodd : Odd p) (hdet : IsCoprime A.det p) (x : ι → ZMod N)
    (h : (2 * (c : ZMod N)) • (A.map (Int.cast : ℤ → ZMod N) *ᵥ x) = 0) :
    (c : ZMod N) • x = 0 := by
  have hpc : ((p : ℤ) : ZMod N) * (c : ZMod N) = 0 := by
    rw [Int.cast_natCast, mul_comm, ← Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).2 hc]
  have h2 : IsCoprime (2 : ℤ) p := by
    simpa using Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 hodd)
  have hd : IsCoprime ((2 : ZMod N) • A.map (Int.cast : ℤ → ZMod N)).det ((p : ℤ) : ZMod N) := by
    simpa [det_smul, Int.cast_det] using
      ((h2.pow_left (m := Fintype.card ι)).mul_left hdet).map (Int.castRingHom (ZMod N))
  refine eq_zero_of_mulVec_eq_zero_of_smul_eq_zero hd (by rw [smul_smul, hpc, zero_smul]) ?_
  rwa [mulVec_smul, smul_mulVec, smul_smul, mul_comm]

end Matrix
