/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.RingTheory.Localization.Away.Units

/-!
# Norms on modules over a localization

Let `E = O[1/π]` be a normed field, for a regular prime `π` of `O`, such that `‖a‖ ≤ 1` for `a` in
`O`; for instance, `E` is a nonarchimedean local field with ring of integers `O` and uniformizer
`π`. A norm on an `E`-module, or more generally a real function `N` with `N 0 = 0`, is homogeneous
over `E` if scalars in `O` do not increase it and `π` scales it by `‖π‖`. Indeed, every nonzero
element of `E` is a unit of `O` times a power of `π`.

## Main results

* `IsLocalization.Away.map_smul_eq_norm_mul_of_prime`: the criterion for homogeneity over `O[1/π]`.
-/

public section

/-- **Homogeneity over a localization.** Let `E = O[1/π]` be a normed field, for a regular prime `π`
of `O`, such that `‖a‖ ≤ 1` for `a` in `O`. Let `N` be a real function on an `E`-module with
`N 0 = 0`, for instance a norm. If scalars in `O` do not increase `N` and `π` scales it by `‖π‖`,
then `N (a • x) = ‖a‖ * N x` for all `a` in `E`. -/
theorem IsLocalization.Away.map_smul_eq_norm_mul_of_prime {O E V : Type*} [CommSemiring O]
    [NormedField E] [Algebra O E] [Zero V] [MulActionWithZero E V] (π : O) [IsLocalization.Away π E]
    (hπ : Prime π) (hreg : IsLeftRegular π) (hE : ∀ a : O, ‖algebraMap O E a‖ ≤ 1) {N : V → ℝ}
    (hN : N 0 = 0) (hO : ∀ (a : O) x, N (algebraMap O E a • x) ≤ N x)
    (hNπ : ∀ x, N (algebraMap O E π • x) = ‖algebraMap O E π‖ * N x) (a : E) (x : V) :
    N (a • x) = ‖a‖ * N x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hN]
  -- The scalars for which `N` is homogeneous form a group. It contains the units of `O` and `π`.
  let H : Subgroup Eˣ :=
    { carrier := {a | ∀ x, N ((a : E) • x) = ‖(a : E)‖ * N x}
      one_mem' x := by simp
      mul_mem' {a b} ha hb x := by rw [Units.val_mul, mul_smul, ha, hb, norm_mul, mul_assoc]
      inv_mem' {a} ha x := by
        rw [Units.val_inv_eq_inv_val, norm_inv,
          eq_inv_mul_iff_mul_eq₀ (norm_ne_zero_iff.2 a.ne_zero), ← ha, smul_inv_smul₀ a.ne_zero] }
  have hunit (u : Oˣ) : Units.map (algebraMap O E).toMonoidHom u ∈ H := fun x ↦ by
    have hcoe : (Units.map (algebraMap O E).toMonoidHom u : E) = algebraMap O E u := by simp
    rw [hcoe, TauCeti.norm_map_eq_one_of_isUnit hE u.isUnit, one_mul]
    refine (hO u x).antisymm ?_
    simpa only [smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul] using
      hO ↑u⁻¹ (algebraMap O E u • x)
  obtain ⟨u, k, h⟩ := exists_unit_mul_zpow_of_prime π hπ hreg (Units.mk0 a ha)
  have hmem : Units.mk0 a ha ∈ H := h ▸ H.mul_mem (hunit u)
    (H.zpow_mem (x := (algebraMap_isUnit (S := E) π).unit) hNπ k)
  exact hmem x
