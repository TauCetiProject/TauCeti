/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.AlgebraicK1
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The Eilenberg swindle for algebraic `K₁`

Let `φ, ψ, χ : A → B` be ring homomorphisms, and suppose that `χ` is the direct sum of `φ` and `ψ`
inside `B`: there are `s, s', t, t' : B` with `s' s = 1`, `t' t = 1` and
`χ a = s φ(a) s' + t ψ(a) t'` for all `a`. Then `χ_* = φ_* ψ_*` on algebraic `K₁`
(`TauCeti.AlgebraicK1.map_eq_mul_of_eq_add`): the row `(s, t)` is an isomorphism `B² ≃ B` carrying
`diag(φ(u), ψ(u))` to `χ(u)`.

In particular, if an endomorphism `φ` of a ring `R` is the direct sum of the identity and of `φ`
itself, then `φ_*(x) = x φ_*(x)` for every class `x`, and so `K₁(R)` is trivial
(`TauCeti.AlgebraicK1.subsingleton_of_eq_add`). The motivating example is the countable
amplification of the bounded operators on an infinite-dimensional Hilbert space, a sum of infinitely
many copies of the identity from which one copy is split off. This is the counterpart for `K₁` of
`TauCeti.ProjectionKZero.subsingleton_of_isometries`.

## References

* C. Weibel, *The K-book: An Introduction to Algebraic K-theory*, GSM 145 (2013), Chapter II,
  Section 2, for flasque rings and their `K₀`.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Section 12.2, for the same argument for stable multiplier algebras.
-/

public section

open Matrix

namespace TauCeti.AlgebraicK1

variable {A B : Type*} [Ring A] [Ring B]

/-- **`K₁` is additive on direct sums of homomorphisms.** If `s' s = 1`, `t' t = 1` and
`χ a = s φ(a) s' + t ψ(a) t'` for all `a`, then `χ_* = φ_* ψ_*` on algebraic `K₁`. The relations
`s' t = 0` and `t' s = 0` follow, since `s s' + t t' = χ 1 = 1`. -/
theorem map_eq_mul_of_eq_add {φ ψ χ : A →+* B} {s s' t t' : B} (hs : s' * s = 1)
    (ht : t' * t = 1) (hχ : ∀ a, χ a = s * φ a * s' + t * ψ a * t') :
    map χ = map φ * map ψ := by
  have h1 : s * s' + t * t' = 1 := by simpa using (hχ 1).symm
  have hst : s' * t = 0 := by
    have h : s' * t * t' = 0 := by
      simpa [mul_add, ← mul_assoc, hs] using congrArg (s' * ·) h1
    simpa [mul_assoc, ht] using congrArg (· * t) h
  have hts : t' * s = 0 := by
    have h : t' * s * s' = 0 := by
      simpa [mul_add, ← mul_assoc, ht] using congrArg (t' * ·) h1
    simpa [mul_assoc, hs] using congrArg (· * s) h
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨n, u, rfl⟩ := exists_mk x
  -- the isomorphism `P : Bⁿ ⊕ Bⁿ → Bⁿ` and its inverse `Q`
  let P : Matrix (Fin n) (Fin n ⊕ Fin n) B := fromCols (diagonal fun _ ↦ s) (diagonal fun _ ↦ t)
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n) B :=
    fromRows (diagonal fun _ ↦ s') (diagonal fun _ ↦ t')
  have hQP : Q * P = 1 := by
    simp [P, Q, hs, ht, hst, hts, fromBlocks_one]
  have hPQ : P * Q = 1 := by
    simp [P, Q, fromCols_mul_fromRows, h1]
  let w : GL (Fin n ⊕ Fin n) B :=
    fromBlocksGL (Units.map φ.mapMatrix.toMonoidHom u, Units.map ψ.mapMatrix.toMonoidHom u)
  let W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) B := w
  have hw : ((Units.map χ.mapMatrix.toMonoidHom u : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) =
      P * W * Q := by
    ext i j
    simp [P, Q, W, w, fromCols_mul_fromBlocks, fromCols_mul_fromRows, hχ]
  have h := mkOfFintype_eq_mkOfFintype_of_coe_eq_one_add_mul (u := w)
    (v := Units.map χ.mapMatrix.toMonoidHom u) (a := (W - 1) * Q) (b := P)
    (by rw [Matrix.mul_assoc, hQP, Matrix.mul_one, add_sub_cancel])
    (by rw [hw, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ,
      add_sub_cancel])
  rw [mkOfFintype_fromBlocksGL] at h
  simpa using h.symm

/-- **The Eilenberg swindle for `K₁`.** If an endomorphism `φ` of a ring `R` is the direct sum of
the identity and of itself, `φ a = s a s' + t φ(a) t'` with `s' s = 1` and `t' t = 1`, then the
algebraic `K₁` of `R` is trivial. -/
theorem subsingleton_of_eq_add {R : Type*} [Ring R] {φ : R →+* R} {s s' t t' : R}
    (hs : s' * s = 1) (ht : t' * t = 1) (hφ : ∀ a, φ a = s * a * s' + t * φ a * t') :
    Subsingleton (AlgebraicK1 R) := by
  have h : map φ = map (RingHom.id R) * map φ := map_eq_mul_of_eq_add hs ht hφ
  refine subsingleton_of_forall_eq 1 fun x ↦ ?_
  simpa using DFunLike.congr_fun h x

end TauCeti.AlgebraicK1
