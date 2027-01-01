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
import TauCeti.Algebra.Module.Torsion.Coprime
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Cancelling a matrix whose determinant is prime to a scalar

Let `B` be a square matrix over a commutative ring, and let `c * q = 0` with `q` prime to `det B`.
Then a vector `x` with `c • (B x) = 0` already satisfies `c • x = 0`.

If `p` is odd and prime to the determinant of an integer matrix `A`, this applies to `2 A`. Hence,
in `ZMod N` with `p * M * p = N`, a vector `x` killed by `2 * (p * M)` after applying `A` is
already killed by `p * M`.

## Main results

* `Matrix.smul_eq_zero_of_smul_mulVec_eq_zero`: the cancellation over a commutative ring.
* `Matrix.natCast_mul_smul_eq_zero_of_two_smul_mulVec_eq_zero`: the cancellation of `2 A` in
  `ZMod N`.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Cancelling a matrix with determinant prime to `q`.** Over a commutative ring, if
`c * q = 0` and `det B` is coprime to `q`, then `c • (B x) = 0` forces `c • x = 0`. -/
theorem smul_eq_zero_of_smul_mulVec_eq_zero {R : Type*} [CommRing R] {B : Matrix ι ι R} {c q : R}
    (hcq : c * q = 0) (hdet : IsCoprime B.det q) {x : ι → R} (h : c • (B *ᵥ x) = 0) :
    c • x = 0 := by
  -- Both `det B` and `q` kill `c • x`, and they are coprime.
  rw [← mulVec_smul] at h
  have hsum (i : ι) : ∑ j, B i j • (c • x) j = 0 := by
    simpa only [mulVec_apply_eq_sum, Pi.zero_apply, smul_eq_mul] using congrFun h i
  have hd : B.det • c • x = 0 := funext (det_smul_eq_zero_of_sum_smul_eq_zero B hsum)
  have hq : q • c • x = 0 := by rw [smul_smul, mul_comm, hcq, zero_smul]
  exact (Submodule.mem_bot R).1 <|
    hdet.mem_of_smul_mem ((Submodule.mem_bot R).2 hd) ((Submodule.mem_bot R).2 hq)

/-- **Killing the `2 A`-image.** If `p` is odd and prime to `det A`, then in `ZMod N` with
`p * M * p = N`, the vanishing of `(2 * (p * M)) • (A x)` forces `(p * M) • x = 0`: the determinant
of `2 A` is prime to `p`, and `p * M * p` vanishes in `ZMod N`. -/
theorem natCast_mul_smul_eq_zero_of_two_smul_mulVec_eq_zero {A : Matrix ι ι ℤ} {N M p : ℕ}
    (hpM : p * M * p = N) (hodd : Odd p) (hdet : IsCoprime A.det p) (x : ι → ZMod N)
    (h : (2 * ((p * M : ℕ) : ZMod N)) • (A.map (Int.cast : ℤ → ZMod N) *ᵥ x) = 0) :
    ((p * M : ℕ) : ZMod N) • x = 0 := by
  have hcq : ((p * M : ℕ) : ZMod N) * ((p : ℤ) : ZMod N) = 0 := by
    rw [Int.cast_natCast, ← Nat.cast_mul, hpM, ZMod.natCast_self]
  have h2 : IsCoprime (2 : ℤ) p := by
    simpa using Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 hodd)
  have hd : IsCoprime ((2 : ZMod N) • A.map (Int.cast : ℤ → ZMod N)).det ((p : ℤ) : ZMod N) := by
    simpa [det_smul, Int.cast_det] using
      ((h2.pow_left (m := Fintype.card ι)).mul_left hdet).map (Int.castRingHom (ZMod N))
  refine smul_eq_zero_of_smul_mulVec_eq_zero hcq hd ?_
  rwa [smul_mulVec, smul_smul, mul_comm]

end Matrix
