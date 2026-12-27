/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Integer points on an ellipsoid with an arbitrary centre

Let `w i` be positive weights. This file proves that the ellipsoid `∑ i, w i * (x i + a i) ^ 2 = c`
contains only finitely many integer points, for every centre `-a` and every value `c`.

Over an Archimedean ordered ring this holds for the solid ellipsoid
`∑ i, w i * (x i + a i) ^ 2 ≤ c`, because the inequality bounds every coordinate. If the weights are
rational, then no order is needed on the ring that contains the centre and the value: they may lie
in an arbitrary nontrivial `ℚ`-algebra `A`, such as the field of complex numbers. To see this, apply
to the equation a `ℚ`-linear form `π` on `A` with `π 1 = 1`. Completing the squares over `ℚ` gives
`∑ i, w i * (x i + π (a i)) ^ 2 = π c - ∑ i, w i * (π (a i ^ 2) - π (a i) ^ 2)`, which is the
equation of an ellipsoid over `ℚ`.

The weights make the form diagonal. For an arbitrary positive definite form with integer values, and
the centre `0`, see `QuadraticMap.PosDef.finite_setOf_apply_le`.

## Main results

* `TauCeti.finite_setOf_sum_mul_intCast_add_sq_le`: over an Archimedean ordered ring, only finitely
  many integer vectors `n` satisfy `∑ i, w i * (n i + a i) ^ 2 ≤ c`.
* `TauCeti.finite_setOf_sum_smul_intCast_add_sq_eq`: **for positive rational weights, and for `a`
  and `c` over an arbitrary nontrivial `ℚ`-algebra, only finitely many integer vectors `n` satisfy
  `∑ i, w i • (n i + a i) ^ 2 = c`**.
-/

public section

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **A solid ellipsoid over an Archimedean ordered ring contains only finitely many integer
points**, whatever its centre. -/
theorem finite_setOf_sum_mul_intCast_add_sq_le {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Archimedean R] {w : ι → R} (hw : ∀ i, 0 < w i) (a : ι → R) (c : R) :
    {n : ι → ℤ | ∑ i, w i * (n i + a i) ^ 2 ≤ c}.Finite := by
  let _ := Archimedean.floorRing R
  choose N hN using fun i ↦ Archimedean.arch c (hw i)
  refine (Set.Finite.pi' fun i ↦ Set.finite_Icc ⌈-(N i + 1 : R) - a i⌉ ⌊(N i + 1 : R) - a i⌋).subset
    fun n hn i ↦ ?_
  have h : (n i + a i) ^ 2 ≤ N i := by
    refine le_of_mul_le_mul_left ?_ (hw i)
    calc w i * (n i + a i) ^ 2 ≤ ∑ j, w j * (n j + a j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg (n j + a j)))
            (Finset.mem_univ i)
      _ ≤ c := hn
      _ ≤ w i * N i := (hN i).trans_eq (nsmul_eq_mul' _ _)
  rw [Set.mem_Icc, Int.ceil_le, Int.le_floor]
  constructor <;> nlinarith [sq_nonneg (n i + a i - 1), sq_nonneg (n i + a i + 1)]

/-- **An ellipsoid with positive rational weights contains only finitely many integer points**,
whatever its centre and its value. The centre and the value lie in an arbitrary nontrivial
`ℚ`-algebra `A`, on which no order is assumed. -/
theorem finite_setOf_sum_smul_intCast_add_sq_eq {A : Type*} [Ring A] [Algebra ℚ A] [Nontrivial A]
    {w : ι → ℚ} (hw : ∀ i, 0 < w i) (a : ι → A) (c : A) :
    {n : ι → ℤ | ∑ i, w i • ((n i : A) + a i) ^ 2 = c}.Finite := by
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := A))
  -- completing the square under `π`
  have hsq (n : ℤ) (x : A) : π ((n + x) ^ 2) = (n + π x) ^ 2 + (π (x ^ 2) - π x ^ 2) := by
    have h : ((n : A) + x) ^ 2 = (n ^ 2) • (1 : A) + (2 * n) • x + x ^ 2 := by
      rw [(Int.cast_commute n x).add_sq, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      rw [mul_one]
    rw [h, map_add, map_add, map_zsmul, map_zsmul, hπ, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  refine (finite_setOf_sum_mul_intCast_add_sq_le hw (fun i ↦ π (a i))
    (π c - ∑ i, w i * (π (a i ^ 2) - π (a i) ^ 2))).subset fun n hn ↦ ?_
  have h := congrArg π hn
  simp only [map_sum, map_smul, hsq, smul_eq_mul, mul_add, Finset.sum_add_distrib] at h
  exact (eq_sub_of_add_eq h).le

end TauCeti
