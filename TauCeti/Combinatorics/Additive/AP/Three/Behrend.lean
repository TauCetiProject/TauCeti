/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Additive.AP.Three.Behrend

import TauCeti.Algebra.Order.BigOperators.WeightedMean

/-!
# Complements to Behrend's construction

Facts about Mathlib's `Behrend.map`, which reads a vector `x : Fin n → ℕ` as the base-`d` digits
of the natural number `∑ k, x k * d ^ k`.

## Main results

* `Behrend.map_lt_pow`: if every coordinate of `x` is less than `d`, then `Behrend.map d x` is
  less than `d ^ n`.
* `Behrend.sum_smul_eq_of_sum_mul_map_eq`: if `(∑ aᵢ) (d - 1) < D`, a relation
  `∑ aᵢ map D vᵢ = (∑ aᵢ) map D w` between digit vectors `vᵢ, w ∈ {0, …, d - 1}ⁿ` holds digitwise:
  `∑ aᵢ vᵢ = (∑ aᵢ) w`.
* `Behrend.eq_of_sum_mul_map_eq`: if moreover all `aᵢ > 0` and the `vᵢ` and `w` lie on one sphere
  `Behrend.sphere n d R`, then every `vᵢ = w`, since `∑ aᵢ ‖vᵢ - w‖² = 0`.
-/

public section

open Finset

namespace Behrend

/-- If every coordinate of `x` is less than `d`, then `Behrend.map d x < d ^ n`. -/
theorem map_lt_pow {n d : ℕ} {x : Fin n → ℕ} (hx : ∀ k, x k < d) : map d x < d ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (x := x ∘ Fin.succ) fun k => hx k.succ
    have h0 := hx 0
    rw [map_succ', pow_succ]
    linarith [Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)]

/-- **The digit step.** If `(∑ aᵢ) (d - 1) < D`, vectors `vᵢ, w ∈ {0, …, d - 1}ⁿ` whose base-`D`
readings satisfy `∑ aᵢ map D vᵢ = (∑ aᵢ) map D w` satisfy `∑ aᵢ vᵢ = (∑ aᵢ) w`, since all
digits of both sides are below `D`. -/
theorem sum_smul_eq_of_sum_mul_map_eq {ι : Type*} [Fintype ι] {n d D : ℕ} {a : ι → ℕ}
    (hD : (∑ i, a i) * (d - 1) < D) {v : ι → Fin n → ℕ} {w : Fin n → ℕ} (hv : ∀ i, v i ∈ box n d)
    (hw : w ∈ box n d) (h : ∑ i, a i * map D (v i) = (∑ i, a i) * map D w) :
    ∑ i, a i • v i = (∑ i, a i) • w := by
  have hle (x : Fin n → ℕ) (hx : x ∈ box n d) (j : Fin n) : x j ≤ d - 1 :=
    Nat.le_sub_one_of_lt (mem_box.1 hx j)
  refine map_injOn (d := D) (fun j => ?_) (fun j => ?_) ?_
  · simp only [Fintype.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine lt_of_le_of_lt ?_ hD
    rw [sum_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hle _ (hv i) j)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact (Nat.mul_le_mul_left _ (hle w hw j)).trans_lt hD
  · simpa only [map_sum, map_nsmul, smul_eq_mul] using h

/-- **Behrend's sphere step for weighted means.** Let `vᵢ` and `w` lie on the sphere
`Behrend.sphere n d R`, let all `aᵢ > 0` and `(∑ aᵢ) (d - 1) < D`. If the base-`D` readings
satisfy `∑ aᵢ map D vᵢ = (∑ aᵢ) map D w`, then every `vᵢ = w`. -/
theorem eq_of_sum_mul_map_eq {ι : Type*} [Fintype ι] {n d D R : ℕ} {a : ι → ℕ}
    (ha : ∀ i, 0 < a i) (hD : (∑ i, a i) * (d - 1) < D) {v : ι → Fin n → ℕ} {w : Fin n → ℕ}
    (hv : ∀ i, v i ∈ sphere n d R) (hw : w ∈ sphere n d R)
    (h : ∑ i, a i * map D (v i) = (∑ i, a i) * map D w) : ∀ i, v i = w := by
  have hsum := sum_smul_eq_of_sum_mul_map_eq hD (fun i => sphere_subset_box (hv i))
    (sphere_subset_box hw) h
  simp only [sphere, mem_filter] at hv hw
  have heq := TauCeti.eq_of_sum_mul_eq_of_sum_sq_eq (a := fun i => (a i : ℤ))
    (fun i => by exact_mod_cast ha i) (v := fun i j => (v i j : ℤ)) (w := fun j => (w j : ℤ))
    (fun i => by exact_mod_cast (hv i).2.trans hw.2.symm) fun j => by
      have := congrFun hsum j
      simp only [Fintype.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact_mod_cast this
  exact fun i => funext fun j => by exact_mod_cast congrFun (heq i) j

end Behrend
