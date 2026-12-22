/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Shift
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Dynamics.BirkhoffSum.BowenProperty

/-!
# Lipschitz functions on a one-sided subshift of finite type

For `θ ∈ [0, 1)`, the functions on `sftOneSided A` that are Lipschitz for the metric
`d_θ x y = θ ^ min {k | x k ≠ y k}` are those with `|f x - f y| ≤ K θ ^ m` whenever `x` and `y`
agree on the first `m` coordinates. They form the submodule `TauCeti.sftLipschitz A θ` of the
continuous functions.

For a potential with such a bound, the Birkhoff sums over `n` steps at two points that agree on the
first `n + m` coordinates differ by at most `K / (1 - θ) * θ ^ m` (bounded distortion,
`TauCeti.abs_birkhoffSum_sftShift_sub_le`).

## Main definitions

* `TauCeti.sftLipschitz A θ`: the submodule of continuous functions that are Lipschitz for `d_θ`.

## Main results

* `TauCeti.sftLipschitz_mono`: a Lipschitz function for `d_θ` is Lipschitz for `d_θ'` if
  `θ ≤ θ'`.
* `TauCeti.abs_birkhoffSum_sftShift_sub_le`: bounded distortion of Birkhoff sums.
-/

public section

namespace TauCeti

variable {α : Type*} {A : α → α → Bool}

/-- For `θ < 0`, a function with `|f x - f y| ≤ K θ ^ m` whenever `x` and `y` agree on the first `m`
coordinates is constant. -/
private theorem apply_eq_of_abs_sub_le_mul_pow_of_neg {f : sftOneSided A → ℝ} {θ K : ℝ}
    (hθ : θ < 0)
    (hf : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |f x - f y| ≤ K * θ ^ m)
    (a b : sftOneSided A) : f a = f b := by
  have hK : K ≤ 0 := nonpos_of_mul_nonneg_left (by simpa using hf 1 a a fun _ _ ↦ rfl) hθ
  have h := hf 0 a b (by simp)
  rw [pow_zero, mul_one] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (h.trans hK))

section Submodule

variable [TopologicalSpace α]

variable (A) in
/-- The functions on a one-sided subshift of finite type with `|f x - f y| ≤ K θ ^ m`, for some `K`,
whenever `x` and `y` agree on the first `m` coordinates. For `0 ≤ θ < 1` these are the functions
that are Lipschitz for the metric `d_θ x y = θ ^ min {k | x k ≠ y k}`; for `1 ≤ θ` they are the
bounded continuous functions, and for `θ < 0` the constant functions. -/
def sftLipschitz (θ : ℝ) : Submodule ℝ C(sftOneSided A, ℝ) where
  carrier := {f | ∃ K, ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
    |f x - f y| ≤ K * θ ^ m}
  zero_mem' := ⟨0, fun m x y _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨K, hK⟩ ⟨M, hM⟩
    refine ⟨K + M, fun m x y h ↦ ?_⟩
    rw [add_apply, add_apply, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hK m x y h) (hM m x y h))
  smul_mem' := by
    rintro c f ⟨K, hK⟩
    refine ⟨|c| * K, fun m x y h ↦ ?_⟩
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub,
      abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK m x y h) (abs_nonneg c)

theorem mem_sftLipschitz_iff {θ : ℝ} {f : C(sftOneSided A, ℝ)} :
    f ∈ sftLipschitz A θ ↔ ∃ K, ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
      |f x - f y| ≤ K * θ ^ m :=
  Iff.rfl

/-- A Lipschitz function for `d_θ` is Lipschitz for `d_θ'` if `θ ≤ θ'`. -/
theorem sftLipschitz_mono {θ θ' : ℝ} (h : θ ≤ θ') : sftLipschitz A θ ≤ sftLipschitz A θ' := by
  rintro f ⟨K, hK⟩
  rcases lt_or_ge θ 0 with hθ | hθ
  · -- For `θ < 0` only the constants are Lipschitz.
    refine ⟨0, fun m x y _ ↦ ?_⟩
    rw [apply_eq_of_abs_sub_le_mul_pow_of_neg hθ hK x y, sub_self, abs_zero, zero_mul]
  refine ⟨|K|, fun m x y hxy ↦ (hK m x y hxy).trans ?_⟩
  gcongr
  exact le_abs_self K

end Submodule

/-- Bounded distortion: if `x` and `y` agree on the first `n + m` coordinates, the Birkhoff sums
over `n` steps of a potential with Lipschitz constant `K` for `d_θ` differ by at most
`K / (1 - θ) * θ ^ m`. -/
theorem abs_birkhoffSum_sftShift_sub_le {φ : sftOneSided A → ℝ} {θ K : ℝ} (hθ₁ : θ < 1)
    (hφ : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |φ x - φ y| ≤ K * θ ^ m)
    (n m : ℕ) {x y : sftOneSided A} (hxy : ∀ k < n + m, x.val k = y.val k) :
    |birkhoffSum (sftShift A) φ n x - birkhoffSum (sftShift A) φ n y| ≤ K / (1 - θ) * θ ^ m := by
  have hK : 0 ≤ K := by simpa using hφ 0 x x fun _ _ ↦ rfl
  rcases lt_or_ge θ 0 with hθ₀ | hθ₀
  · -- For `θ < 0` the potential is constant.
    have : birkhoffSum (sftShift A) φ n x = birkhoffSum (sftShift A) φ n y := by
      rw [birkhoffSum, birkhoffSum]
      exact Finset.sum_congr rfl fun _ _ ↦ apply_eq_of_abs_sub_le_mul_pow_of_neg hθ₀ hφ _ _
    have h := hφ m x x fun _ _ ↦ rfl
    rw [sub_self, abs_zero] at h
    rw [this, sub_self, abs_zero, div_mul_eq_mul_div]
    exact div_nonneg h (sub_nonneg.2 hθ₁.le)
  rw [div_mul_eq_mul_div]
  refine abs_birkhoffSum_sub_le_of_abs_sub_le_pow_sub (by positivity) hθ₀ hθ₁ fun j hj ↦ ?_
  rw [mul_assoc, ← pow_add]
  refine (hφ (n + m - j) _ _ fun k hk ↦ ?_).trans ?_
  · rw [sftShift_iterate_apply, sftShift_iterate_apply, hxy _ (by omega)]
  · gcongr K * ?_
    exact pow_le_pow_of_le_one hθ₀ hθ₁.le (by omega)

end TauCeti
