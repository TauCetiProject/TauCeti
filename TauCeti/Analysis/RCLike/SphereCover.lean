/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.RootsOfUnity.Norming
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Covering the scalar unit sphere by small balls

For every `K ≥ 1`, the unit sphere of `𝕜 = ℝ` or `ℂ` is covered by `K` closed balls of radius
`π / K` centred on the sphere. Over `ℂ` the centres are the `K`-th roots of unity, since an arc
of angle at most `π / K` has a chord of length at most `π / K`; over `ℝ` the two signs suffice.

Together with rotation invariance this bounds below the mass that a rotation-invariant
probability law on the unit sphere gives to each small ball.
-/

public section

open Real

namespace RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Over a field with `I = 0`, the two signs cover the unit sphere at radius `π / K`. -/
private theorem exists_cover_of_I_eq_zero (hI : (I : 𝕜) = 0) {K : ℕ} (hK : K ≠ 0) :
    ∃ c : Fin K → 𝕜, (∀ j, ‖c j‖ = 1) ∧ ∀ z : 𝕜, ‖z‖ = 1 → ∃ j, ‖z - c j‖ ≤ π / K := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK)
  refine ⟨fun j ↦ if (j : ℕ) = 0 then 1 else -1, fun j ↦ by dsimp only; split_ifs <;> simp, ?_⟩
  intro z hz
  have hz' : z = (re z : 𝕜) := by
    conv_lhs => rw [← re_add_im z, hI, mul_zero, add_zero]
  have hre : re z = 1 ∨ re z = -1 := by
    rw [hz', norm_ofReal] at hz
    exact abs_eq zero_le_one |>.1 hz
  rcases hre with h | h
  · refine ⟨⟨0, Nat.pos_of_ne_zero hK⟩, ?_⟩
    rw [hz', h]
    simp [div_nonneg pi_pos.le hK0.le]
  · rcases Nat.lt_or_ge K 2 with hK2 | hK2
    · refine ⟨⟨0, Nat.pos_of_ne_zero hK⟩, ?_⟩
      have hK1 : (K : ℝ) = 1 := by norm_cast; omega
      rw [hz', h, hK1]
      norm_num
      linarith [two_le_pi]
    · refine ⟨⟨1, hK2⟩, ?_⟩
      rw [hz', h]
      simp [div_nonneg pi_pos.le hK0.le]

/-- Over a field with `im I = 1`, the inverse `K`-th roots of unity cover the unit sphere at
radius `π / K`. -/
private theorem exists_cover_of_im_I_eq_one (hI : im (I : 𝕜) = 1) {K : ℕ} (hK : K ≠ 0) :
    ∃ c : Fin K → 𝕜, (∀ j, ‖c j‖ = 1) ∧ ∀ z : 𝕜, ‖z‖ = 1 → ∃ j, ‖z - c j‖ ≤ π / K := by
  let e := complexLinearIsometryEquiv hI
  let u (j : Fin K) : ℂ := Circle.exp (2 * π * j / K)
  refine ⟨fun j ↦ e.symm (u j)⁻¹, fun j ↦ ?_, fun z hz ↦ ?_⟩
  · rw [e.symm.norm_map, norm_inv, show ‖u j‖ = 1 from Circle.norm_coe _, inv_one]
  obtain ⟨j, hj⟩ := Complex.exists_cos_mul_norm_le_re_circleExp_mul (e z)
    (Nat.pos_of_ne_zero hK)
  have hu : ‖u j‖ = 1 := Circle.norm_coe _
  have hw : ‖u j * e z‖ = 1 := by rw [norm_mul, hu, e.norm_map, hz, one_mul]
  have hsq : ‖u j * e z - 1‖ ^ 2 ≤ (π / K) ^ 2 := by
    rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one hw]
    rw [e.norm_map, hz, mul_one] at hj
    nlinarith [one_sub_sq_div_two_le_cos (x := π / K)]
  refine ⟨j, ?_⟩
  have heq : ‖z - e.symm (u j)⁻¹‖ = ‖u j * e z - 1‖ := by
    rw [← e.norm_map, map_sub, e.apply_symm_apply]
    rw [← one_mul ‖e z - (u j)⁻¹‖, ← hu, ← norm_mul, mul_sub,
      mul_inv_cancel₀ (norm_ne_zero_iff.1 (hu ▸ one_ne_zero))]
  rw [heq]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- For every `K ≥ 1` the scalar unit sphere is covered by `K` closed balls of radius `π / K`
centred on the sphere. -/
theorem exists_sphere_subset_iUnion_closedBall {K : ℕ} (hK : K ≠ 0) :
    ∃ c : Fin K → 𝕜, (∀ j, c j ∈ Metric.sphere (0 : 𝕜) 1) ∧
      Metric.sphere (0 : 𝕜) 1 ⊆ ⋃ j, Metric.closedBall (c j) (π / K) := by
  obtain ⟨c, hc, hcover⟩ := (I_eq_zero_or_im_I_eq_one (K := 𝕜)).elim
    (exists_cover_of_I_eq_zero · hK) (exists_cover_of_im_I_eq_one · hK)
  refine ⟨c, fun j ↦ mem_sphere_zero_iff_norm.2 (hc j), fun z hz ↦ ?_⟩
  obtain ⟨j, hj⟩ := hcover z (mem_sphere_zero_iff_norm.1 hz)
  exact Set.mem_iUnion.2 ⟨j, by rwa [Metric.mem_closedBall, dist_eq_norm]⟩

end RCLike
