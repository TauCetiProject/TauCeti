/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# One-sided bounds on linear functionals over a linearly ordered field

A one-sided bound on a linear functional improves when the vectors it is tested at can be rescaled.

Over a linearly ordered field `𝕜`, the nonnegative elements of an ordered `𝕜`-module are a cone:
they are stable under multiplication by nonnegative scalars. A linear functional that is bounded
below on this cone is therefore nonnegative on it, since a negative value at `w` would be scaled
below any bound along the ray through `w`.

A linear functional that is bounded above at the two multiples `±r⁻¹ • v` of a vector `v` is
bounded in absolute value at `v`.

## Main results

* `LinearMap.apply_nonneg_of_forall_le`: a linear functional bounded below on the nonnegative
  elements is nonnegative on them.
* `LinearMap.abs_apply_le_mul_of_forall_smul_le`: a linear functional that is at most `C` at
  `±r⁻¹ • v` is at most `C * r` in absolute value at `v`.
-/

public section

namespace LinearMap

/-- A linear functional on an ordered module over a linearly ordered field that is bounded below
on the nonnegative elements is nonnegative on them. -/
theorem apply_nonneg_of_forall_le {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommMonoid V] [Preorder V] [Module 𝕜 V] [PosSMulMono 𝕜 V]
    (ψ : V →ₗ[𝕜] 𝕜) {u : 𝕜} (hψ : ∀ w : V, 0 ≤ w → u ≤ ψ w) {w : V} (hw : 0 ≤ w) :
    0 ≤ ψ w := by
  have hu : u ≤ 0 := (hψ 0 le_rfl).trans_eq (map_zero ψ)
  -- `t • w` is nonnegative, so `u ≤ t ψ w`, for every `t ≥ 0`.
  by_contra! hneg
  have ht : 0 ≤ u / ψ w := div_nonneg_of_nonpos hu hneg.le
  have hle := hψ ((u / ψ w + 1) • w) (smul_nonneg (by linarith) hw)
  rw [map_smul, smul_eq_mul] at hle
  have hcancel : (u / ψ w + 1) * ψ w = u + ψ w := by
    field_simp [hneg.ne]
  linarith

/-- A linear functional that is at most `C` at `c • v` for `c = ±r⁻¹` is at most `C * r` in
absolute value at `v`. -/
theorem abs_apply_le_mul_of_forall_smul_le {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommMonoid V] [Module 𝕜 V] (f : V →ₗ[𝕜] 𝕜) {v : V} {C r : 𝕜}
    (hr : 0 < r) (h : ∀ c : 𝕜, |c| = r⁻¹ → f (c • v) ≤ C) : |f v| ≤ C * r := by
  have h1 := h r⁻¹ (abs_of_pos (inv_pos.2 hr))
  have h2 := h (-r⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.2 hr)])
  rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hr] at h1
  rw [map_smul, smul_eq_mul, neg_mul, ← mul_neg, inv_mul_le_iff₀ hr] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end LinearMap
