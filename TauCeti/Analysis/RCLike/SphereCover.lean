/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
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

omit [RCLike 𝕜] in
/-- Every real number lies within `π / K` of a multiple `2π j / K`, `0 ≤ j < K`, shifted by a
multiple of `2π`. -/
private theorem exists_lt_abs_sub_le (t : ℝ) {K : ℕ} (hK : K ≠ 0) :
    ∃ j < K, ∃ q : ℤ, |t - (2 * π * j / K + q * (2 * π))| ≤ π / K := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK)
  set m : ℤ := round (t * K / (2 * π))
  have hmK := abs_sub_round (t * K / (2 * π))
  have hjnn : 0 ≤ m % (K : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hK)
  have hjlt : m % (K : ℤ) < K := Int.emod_lt_of_pos _ (by exact_mod_cast hK0)
  refine ⟨(m % (K : ℤ)).toNat, by omega, m / (K : ℤ), ?_⟩
  have hjcast : (((m % (K : ℤ)).toNat : ℕ) : ℝ) = ((m % (K : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hjnn
  have hshift : 2 * π * (((m % (K : ℤ)).toNat : ℕ) : ℝ) / K + ((m / (K : ℤ) : ℤ) : ℝ) * (2 * π) =
      2 * π * m / K := by
    rw [hjcast, Int.emod_def]
    push_cast
    field_simp
    ring
  rw [hshift, show t - 2 * π * m / K = (2 * π / K) * (t * K / (2 * π) - m) by field_simp,
    abs_mul, abs_of_pos (by positivity), le_div_iff₀ hK0]
  calc 2 * π / K * |t * K / (2 * π) - m| * K = 2 * π * |t * K / (2 * π) - m| := by
        field_simp
    _ ≤ 2 * π * (1 / 2) := by gcongr
    _ = π := by ring

/-- Over a field with `im I = 1`, the `K`-th roots of unity cover the unit sphere at radius
`π / K`. -/
private theorem exists_cover_of_im_I_eq_one (hI : im (I : 𝕜) = 1) {K : ℕ} (hK : K ≠ 0) :
    ∃ c : Fin K → 𝕜, (∀ j, ‖c j‖ = 1) ∧ ∀ z : 𝕜, ‖z‖ = 1 → ∃ j, ‖z - c j‖ ≤ π / K := by
  let c : Fin K → 𝕜 := fun j ↦ (cos (2 * π * j / K) : 𝕜) + (sin (2 * π * j / K) : 𝕜) * I
  have hre (t : ℝ) : re ((cos t : 𝕜) + (sin t : 𝕜) * I) = cos t := by simp
  have him (t : ℝ) : im ((cos t : 𝕜) + (sin t : 𝕜) * I) = sin t := by simp [hI]
  have hnorm_sq (w : 𝕜) : ‖w‖ ^ 2 = re w ^ 2 + im w ^ 2 := by rw [norm_sq_eq_def]; ring
  refine ⟨c, fun j ↦ ?_, fun z hz ↦ ?_⟩
  · have h := hnorm_sq (c j)
    rw [hre, him, cos_sq_add_sin_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])
  -- The argument `t` of `z`, viewed as a complex number.
  let w : ℂ := ⟨re z, im z⟩
  have hw : ‖w‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow, ← one_pow 2, ← hz, hnorm_sq]
    ring
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ one_ne_zero)
  set t := Complex.arg w
  have hcos : cos t = re z := by simp [t, Complex.cos_arg hw0, hw, w]
  have hsin : sin t = im z := by simp [t, Complex.sin_arg, hw, w]
  obtain ⟨j, hj, q, hts⟩ := exists_lt_abs_sub_le t hK
  set s := 2 * π * j / K + q * (2 * π)
  refine ⟨⟨j, hj⟩, ?_⟩
  have hdist : ‖z - c ⟨j, hj⟩‖ ^ 2 ≤ (t - s) ^ 2 := by
    rw [hnorm_sq, map_sub, map_sub, hre, him, ← cos_add_int_mul_two_pi _ q,
      ← sin_add_int_mul_two_pi _ q, ← hcos, ← hsin]
    have := one_sub_sq_div_two_le_cos (x := t - s)
    rw [cos_sub] at this
    nlinarith [cos_sq_add_sin_sq t, cos_sq_add_sin_sq s]
  calc ‖z - c ⟨j, hj⟩‖ ≤ |t - s| := by
        rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]; exact hdist
    _ ≤ π / K := hts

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
