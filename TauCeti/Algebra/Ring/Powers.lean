/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.MinimalAxioms
import TauCeti.Algebra.Ring.GeomSum

/-!
# Coincidence sets of distinct natural powers in a commutative semiring

In a commutative semiring `K` with cancellation away from zero (`IsCancelMulZero K`), the
coincidence set `{x : K | x ^ m = x ^ n}` is finite for all `m ≠ n`
(`TauCeti.finite_setOf_pow_eq_pow`).
-/

public section

open Polynomial

namespace TauCeti

-- Nominal copy of `K` carrying a local `CommRing` structure when `1 + u = 0`, avoiding duplicate
-- algebraic instances on `K` itself.
private structure AsRing (K : Type*) where
  val : K

-- When `1 + u = 0` in `K`, equip the nominal wrapper `AsRing K` with `CommRing.ofMinimalAxioms`
-- (`-a = u * a`) and transfer `Polynomial.finite_setOfPred_isRoot` back along `AsRing K ≃+* K`.
private theorem finite_setOf_pow_eq_pow_of_exists_one_add_eq_zero {K : Type*}
    [CommSemiring K] [IsCancelMulZero K] {m n : ℕ} (hmn : m ≠ n) (hneg : ∃ u : K, 1 + u = 0) :
    {x : K | x ^ m = x ^ n}.Finite := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Set.subsingleton_of_subsingleton.finite
  · obtain ⟨u, hu⟩ := hneg
    let : Add (AsRing K) := ⟨fun a b => ⟨a.val + b.val⟩⟩
    let : Zero (AsRing K) := ⟨⟨0⟩⟩
    let : Mul (AsRing K) := ⟨fun a b => ⟨a.val * b.val⟩⟩
    let : One (AsRing K) := ⟨⟨1⟩⟩
    let : Neg (AsRing K) := ⟨fun a => ⟨u * a.val⟩⟩
    let : CommRing (AsRing K) := CommRing.ofMinimalAxioms
      (fun a b c => congrArg AsRing.mk (add_assoc a.val b.val c.val))
      (fun a => congrArg AsRing.mk (zero_add a.val))
      (fun a => congrArg AsRing.mk (by
        calc u * a.val + a.val = (1 + u) * a.val := by ring
          _ = 0 := by rw [hu, zero_mul]))
      (fun a b c => congrArg AsRing.mk (mul_assoc a.val b.val c.val))
      (fun a b => congrArg AsRing.mk (mul_comm a.val b.val))
      (fun a => congrArg AsRing.mk (one_mul a.val))
      (fun a b c => congrArg AsRing.mk (left_distrib a.val b.val c.val))
    have : Nontrivial (AsRing K) :=
      let ⟨a, b, hab⟩ := exists_pair_ne K
      ⟨⟨⟨a⟩, ⟨b⟩, fun h => hab (congrArg AsRing.val h)⟩⟩
    have : NoZeroDivisors (AsRing K) :=
      ⟨fun {a b} h => (mul_eq_zero.mp (congrArg AsRing.val h)).imp
        (congrArg AsRing.mk) (congrArg AsRing.mk)⟩
    have : IsDomain (AsRing K) := NoZeroDivisors.to_isDomain _
    let e : AsRing K ≃+* K :=
      { toFun := AsRing.val, invFun := AsRing.mk,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
    let P : (AsRing K)[X] := X ^ m - X ^ n
    have hP : P ≠ 0 := fun h => by
      have hm := congrArg (fun p : (AsRing K)[X] => p.coeff m) h
      simp [P, hmn] at hm
    refine ((finite_setOfPred_isRoot hP).image e).subset fun x hx => ?_
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    simp only [IsRoot.def, P, eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact e.injective (by simpa [map_pow] using hx)

-- When `1` has no additive inverse in `K` and `m < n = m + k + 1`, every `y ∉ {0, 1}` with
-- `y ^ m = y ^ n` satisfies `y ^ (k + 1) = 1`, so the geometric sum `∑ i < k + 1, y ^ i` is `0`,
-- which gives an additive inverse of `1`.
private theorem finite_setOf_pow_eq_pow_of_lt_of_not_exists_one_add_eq_zero {K : Type*}
    [CommSemiring K] [IsCancelMulZero K] {m n : ℕ} (hlt : m < n) (hneg : ¬ ∃ u : K, 1 + u = 0) :
    {x : K | x ^ m = x ^ n}.Finite := by
  refine (Set.toFinite ({0, 1} : Set K)).subset fun y hy => ?_
  by_contra hy01
  have ⟨hy0, hy1⟩ : y ≠ 0 ∧ y ≠ 1 := by simpa [Set.mem_insert_iff, not_or] using hy01
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hpow : y ^ (k + 1) = 1 :=
    (mul_left_cancel₀ (pow_ne_zero m hy0) (by rw [mul_one, ← pow_add, ← add_assoc]; exact hy)).symm
  have hs0 : ∑ i ∈ Finset.range (k + 1), y ^ i = 0 :=
    (geom_sum_eq_zero_iff_pow_eq_one hy1 (k + 1)).mpr hpow
  exact hneg ⟨y * ∑ i ∈ Finset.range k, y ^ i, by rw [add_comm, ← geom_sum_succ, hs0]⟩

/-- In a commutative semiring with cancellation away from zero, the set of elements satisfying
`x ^ m = x ^ n` is finite whenever `m ≠ n`. -/
theorem finite_setOf_pow_eq_pow {K : Type*} [CommSemiring K] [IsCancelMulZero K]
    {m n : ℕ} (hmn : m ≠ n) : {x : K | x ^ m = x ^ n}.Finite := by
  by_cases hneg : ∃ u : K, 1 + u = 0
  · exact finite_setOf_pow_eq_pow_of_exists_one_add_eq_zero hmn hneg
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact finite_setOf_pow_eq_pow_of_lt_of_not_exists_one_add_eq_zero hlt hneg
    · simpa only [eq_comm] using
        finite_setOf_pow_eq_pow_of_lt_of_not_exists_one_add_eq_zero hgt hneg

end TauCeti
