/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Imaginary quadratic extensions are not contained in cyclic quartic extensions

Let `K` be an ordered field and `L = K(√d)` with `d < 0`. The norms from `L` are the elements
`u ^ 2 - v ^ 2 * d`, so they are nonnegative, and the primitive square root of unity `-1` is not
one of them. By `TauCeti.exists_norm_eq_of_isCyclic`, the extension `L / K` is not contained in a
cyclic extension of degree four. For `K = ℚ` and `d = -1` this says that `ℚ(i)` is not contained in
a cyclic quartic extension of `ℚ`, because `-1` is not a sum of two rational squares.
-/

public section

open Module

namespace TauCeti.Examples.CyclicQuartic

/-- **Imaginary quadratic extensions are not contained in cyclic quartic extensions.** Let `K` be an
ordered field, and let `L / K` be a quadratic extension containing a square root of some `d < 0`. A
Galois extension `M / K` of degree four that contains `L` is not cyclic. -/
theorem not_isCyclic_of_sq_eq_of_neg {K L M : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [Algebra.IsQuadraticExtension K L] [IsGalois K M]
    (hM : finrank K M = 4) {d : K} (hd : d < 0) {x : L} (hx : x ^ 2 = algebraMap K L d) :
    ¬ IsCyclic Gal(M/K) := by
  intro _
  have : FiniteDimensional K M := finite_of_finrank_pos (by omega)
  have hLM : finrank L M = 2 := by
    have := finrank_mul_finrank K L M
    rw [Algebra.IsQuadraticExtension.finrank_eq_two K L] at this
    omega
  obtain ⟨b, hb⟩ := exists_norm_eq_of_isCyclic (K := K) (L := L) (M := M) (ζ := -1)
    (hLM ▸ IsPrimitiveRoot.neg_one 0 (by norm_num))
  have hxK : x ∉ Set.range (algebraMap K L) := by
    rintro ⟨r, rfl⟩
    rw [← map_pow, (algebraMap K L).injective.eq_iff] at hx
    exact (sq_nonneg r).not_gt (hx ▸ hd)
  obtain ⟨v, u, rfl⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul K L hxK b
  rw [Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq hxK hx] at hb
  nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg v) (neg_nonneg.2 hd.le)]

/-- `ℚ(i)` is not contained in a cyclic quartic extension of `ℚ`. -/
example {L M : Type*} [Field L] [Field M] [Algebra ℚ L] [Algebra ℚ M] [Algebra L M]
    [IsScalarTower ℚ L M] [Algebra.IsQuadraticExtension ℚ L] [IsGalois ℚ M]
    (hM : finrank ℚ M = 4) {i : L} (hi : i ^ 2 = -1) : ¬ IsCyclic Gal(M/ℚ) :=
  not_isCyclic_of_sq_eq_of_neg hM (d := -1) (by norm_num) (x := i) (by simp [hi])

end TauCeti.Examples.CyclicQuartic
