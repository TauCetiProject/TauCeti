/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.RingTheory.Localization.Away.Units

/-!
# Norms on modules over a localization

Let `E = O[1/π]` be a normed field, for a regular prime `π` of `O`, such that the units of `O` have
norm one; for instance, `E` is a nonarchimedean local field with ring of integers `O` and
uniformizer `π`. A norm on an `E`-module, or more generally a real function `N` with `N 0 = 0`, is
homogeneous over `E` if the units of `O` do not increase it and `π` scales it by `‖π‖`. Indeed,
every nonzero element of `E` is a unit of `O` times a power of `π`.

## Main results

* `IsLocalization.Away.map_smul_eq_norm_mul_of_prime`: the criterion for homogeneity over `O[1/π]`.
-/

public section

/-- **Homogeneity over a localization.** Let `E = O[1/π]` be a normed field, for a regular prime `π`
of `O`, such that the units of `O` have norm one. Let `N` be a real function on an `E`-module with
`N 0 = 0`, for instance a norm. If the units of `O` do not increase `N` and `π` scales it by `‖π‖`,
then `N (a • x) = ‖a‖ * N x` for all `a` in `E`. -/
theorem IsLocalization.Away.map_smul_eq_norm_mul_of_prime {O E V : Type*} [CommSemiring O]
    [NormedField E] [Algebra O E] [Zero V] [MulActionWithZero E V] (π : O) [IsLocalization.Away π E]
    (hπ : Prime π) (hreg : IsLeftRegular π) (hE : ∀ u : Oˣ, ‖algebraMap O E u‖ = 1) {N : V → ℝ}
    (hN : N 0 = 0) (hO : ∀ (u : Oˣ) x, N (algebraMap O E u • x) ≤ N x)
    (hNπ : ∀ x, N (algebraMap O E π • x) = ‖algebraMap O E π‖ * N x) (a : E) (x : V) :
    N (a • x) = ‖a‖ * N x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hN]
  -- Write `a` as a unit of `O`, which leaves `N` unchanged, times a power of `π`.
  have hunit (u : Oˣ) (y : V) : N (algebraMap O E u • y) = N y := (hO u y).antisymm <| by
    simpa only [smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul] using
      hO u⁻¹ (algebraMap O E u • y)
  obtain ⟨u, k, rfl⟩ := (isUnit_iff_exists_unit_mul_zpow_of_prime π hπ hreg).1 ha.isUnit
  have hπ₀ : ‖algebraMap O E π‖ ≠ 0 := norm_ne_zero_iff.2 (algebraMap_isUnit π).ne_zero
  have hpow := TauCeti.apply_zpow_smul (f := N) (a := (algebraMap_isUnit (S := E) π).unit)
    (b := Units.mk0 _ hπ₀) (by simpa [Units.smul_def] using hNπ) k x
  rw [mul_smul, hunit, ← Units.smul_def, hpow, norm_mul, hE, one_mul]
  simp [Units.smul_def]
