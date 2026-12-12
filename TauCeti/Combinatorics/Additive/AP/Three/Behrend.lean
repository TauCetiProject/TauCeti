/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Complements to Behrend's construction

Facts about Mathlib's `Behrend.map`, which reads a vector `x : Fin n → ℕ` as the base-`d` digits
of the natural number `∑ k, x k * d ^ k`.

## Main results

* `Behrend.map_lt_pow`: if every coordinate of `x` is less than `d`, then `Behrend.map d x` is
  less than `d ^ n`.
* `Behrend.sum_smul_eq_of_map_eq`: if `(∑ aᵢ) (d - 1) < D`, a relation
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
theorem sum_smul_eq_of_map_eq {ι : Type*} [Fintype ι] {n d D : ℕ} {a : ι → ℕ}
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

/-- If `b w = ∑ aᵢ vᵢ` with positive weights `aᵢ` summing to `b`, and every `vᵢ` has the same
squared norm as `w`, then every `vᵢ` equals `w`: indeed `∑ aᵢ ‖vᵢ - w‖² = 0`. -/
private theorem eq_of_sum_mul_eq_of_sum_sq_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℤ} (ha : ∀ i, 0 < a i) {v : ι → κ → ℤ} {w : κ → ℤ}
    (hv : ∀ i, ∑ j, v i j ^ 2 = ∑ j, w j ^ 2) (h : ∀ j, ∑ i, a i * v i j = (∑ i, a i) * w j) :
    ∀ i, v i = w := by
  have h1 (i : ι) : ∑ j, (v i j - w j) ^ 2 = 2 * ∑ j, w j ^ 2 - 2 * ∑ j, w j * v i j := by
    have := hv i
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, mul_comm (v i _)]
    linarith
  have hzero : ∑ i, a i * ∑ j, (v i j - w j) ^ 2 = 0 := by
    have hc : ∑ i, a i * ∑ j, w j * v i j = ∑ j, w j * ∑ i, a i * v i j := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    calc ∑ i, a i * ∑ j, (v i j - w j) ^ 2
        = 2 * ((∑ i, a i) * ∑ j, w j ^ 2) - 2 * ∑ i, a i * ∑ j, w j * v i j := by
          rw [sum_mul]
          simp only [h1, mul_sub, sum_sub_distrib, mul_sum]
          congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp only [hc, h, mul_left_comm (w _), ← mul_sum, ← sq]; ring
  intro i
  have hi := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (ha i).le (sum_nonneg fun j _ => sq_nonneg (v i j - w j))).1 hzero i (mem_univ _)
  have hs := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v i j - w j)).1
    ((mul_eq_zero.1 hi).resolve_left (ha i).ne')
  exact funext fun j => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hs j (mem_univ _)))

/-- **Behrend's sphere step for weighted means.** Let `vᵢ` and `w` lie on the sphere
`Behrend.sphere n d R`, let all `aᵢ > 0` and `(∑ aᵢ) (d - 1) < D`. If the base-`D` readings
satisfy `∑ aᵢ map D vᵢ = (∑ aᵢ) map D w`, then every `vᵢ = w`. -/
theorem eq_of_sum_mul_map_eq {ι : Type*} [Fintype ι] {n d D R : ℕ} {a : ι → ℕ}
    (ha : ∀ i, 0 < a i) (hD : (∑ i, a i) * (d - 1) < D) {v : ι → Fin n → ℕ} {w : Fin n → ℕ}
    (hv : ∀ i, v i ∈ sphere n d R) (hw : w ∈ sphere n d R)
    (h : ∑ i, a i * map D (v i) = (∑ i, a i) * map D w) : ∀ i, v i = w := by
  have hsum := sum_smul_eq_of_map_eq hD (fun i => sphere_subset_box (hv i))
    (sphere_subset_box hw) h
  simp only [sphere, mem_filter] at hv hw
  have heq := eq_of_sum_mul_eq_of_sum_sq_eq (a := fun i => (a i : ℤ))
    (fun i => by exact_mod_cast ha i) (v := fun i j => (v i j : ℤ)) (w := fun j => (w j : ℤ))
    (fun i => by exact_mod_cast (hv i).2.trans hw.2.symm) fun j => by
      have := congrFun hsum j
      simp only [Fintype.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact_mod_cast this
  exact fun i => funext fun j => by exact_mod_cast congrFun (heq i) j

end Behrend
