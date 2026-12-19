/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Holomorphy and size of the resolvent

For an element `a` of a Banach algebra over a nontrivially normed field, Mathlib proves that the
resolvent `z ↦ (z1 - a)⁻¹` has a derivative at every point of the resolvent set. This file packages
that fact as differentiability on the resolvent set, the form in which it enters contour integrals
of the resolvent. It also records that a sphere enclosing the spectrum lies in the resolvent set,
which is how large circles serve as comparison contours for these integrals.

If the powers of `a` are bounded, `‖aⁿ‖ ≤ M`, then the Neumann series `∑ z⁻⁽ⁿ⁺¹⁾ aⁿ` converges
for every `‖z‖ > 1`, not only for `‖z‖ > ‖a‖`, and its sum is the resolvent
(`spectrum.hasSum_resolvent_of_norm_pow_le`); in particular the spectrum of a power-bounded element
lies in the closed unit disc (`spectrum.mem_resolventSet_of_norm_pow_le`).

The resolvent is large near the spectrum: for `z` in the resolvent set and a spectral point `w`,
`1 ≤ ‖(z1 - a)⁻¹‖ |z - w| ‖1‖` (`spectrum.one_le_norm_resolvent_mul_norm_sub`). Over `ℂ`, beyond a
nonzero spectral point `w₀` of maximal modulus, the points `t w₀` with `t > 1` lie in the resolvent
set and satisfy `1 ≤ ‖(t w₀ 1 - b)⁻¹‖ (t - 1) |w₀| ‖1‖`
(`spectrum.one_le_norm_resolvent_mul_of_isMaxOn`).
-/

public section

open Metric

namespace spectrum

/-- If the spectrum of `a` lies in the open ball of radius `R₀` about `0`, then every sphere about
`0` of radius at least `R₀` lies in the resolvent set. -/
theorem sphere_subset_resolventSet {𝕜 A : Type*} [NormedField 𝕜] [Ring A] [Algebra 𝕜 A] {a : A}
    {R₀ R : ℝ} (hR₀ : spectrum 𝕜 a ⊆ ball 0 R₀) (hR : R₀ ≤ R) :
    sphere (0 : 𝕜) R ⊆ resolventSet 𝕜 a := fun z hz ↦
  notMem_iff.mp fun hσ ↦
    (mem_ball_zero_iff.mp (hR₀ hσ)).not_ge (by rwa [mem_sphere_zero_iff_norm.mp hz])

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  [CompleteSpace A]

/-- The resolvent `z ↦ (z1 - a)⁻¹` is holomorphic on the resolvent set. -/
theorem differentiableOn_resolvent (a : A) : DifferentiableOn 𝕜 (resolvent a) (resolventSet 𝕜 a) :=
  fun _ hz ↦ (hasDerivAt_resolvent_const_left hz).differentiableAt.differentiableWithinAt

/-- If `‖aⁿ‖ ≤ M` for every `n` and `‖z‖ > 1`, then `z1 - a = z (1 - z⁻¹ a)` is a unit whose
inverse is `z⁻¹ ∑ (z⁻¹ a)ⁿ`. -/
private theorem exists_units_of_norm_pow_le {a : A} {M : ℝ} (ha : ∀ n : ℕ, ‖a ^ n‖ ≤ M) {z : 𝕜}
    (hz : 1 < ‖z‖) : Summable ((z⁻¹ • a) ^ ·) ∧ ∃ u : Aˣ, (u : A) = algebraMap 𝕜 A z - a ∧
      ((u⁻¹ : Aˣ) : A) = z⁻¹ • ∑' n : ℕ, (z⁻¹ • a) ^ n := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (one_pos.trans hz)
  have hlt : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hsum : Summable ((z⁻¹ • a) ^ ·) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hlt).mul_left M) fun n ↦ ?_
    rw [smul_pow, norm_smul, norm_pow, mul_comm M]
    gcongr
    exact ha n
  have hfac : algebraMap 𝕜 A z - a = z • (1 - z⁻¹ • a) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul, Algebra.algebraMap_eq_smul_one]
  refine ⟨hsum, ⟨algebraMap 𝕜 A z - a, z⁻¹ • ∑' n : ℕ, (z⁻¹ • a) ^ n, ?_, ?_⟩, rfl, rfl⟩
  · rw [hfac, smul_mul_smul_comm, mul_inv_cancel₀ hz0, one_smul, hsum.one_sub_mul_tsum_pow]
  · rw [hfac, smul_mul_smul_comm, inv_mul_cancel₀ hz0, one_smul, hsum.tsum_pow_mul_one_sub]

/-- An element whose powers are bounded has its spectrum in the closed unit disc: every `z` with
`‖z‖ > 1` lies in the resolvent set. -/
theorem mem_resolventSet_of_norm_pow_le {a : A} {M : ℝ} (ha : ∀ n : ℕ, ‖a ^ n‖ ≤ M) {z : 𝕜}
    (hz : 1 < ‖z‖) : z ∈ resolventSet 𝕜 a := by
  obtain ⟨-, u, hu, -⟩ := exists_units_of_norm_pow_le ha hz
  exact mem_resolventSet_iff.mpr (hu ▸ u.isUnit)

/-- **The Neumann series of the resolvent of a power-bounded element.** If `‖aⁿ‖ ≤ M` for every
`n`, then for `‖z‖ > 1` the resolvent is `(z1 - a)⁻¹ = ∑ z⁻⁽ⁿ⁺¹⁾ aⁿ`. For `‖z‖ > ‖a‖` this is the
usual Neumann series; the power bound extends its convergence to the whole exterior of the closed
unit disc. -/
theorem hasSum_resolvent_of_norm_pow_le {a : A} {M : ℝ} (ha : ∀ n : ℕ, ‖a ^ n‖ ≤ M) {z : 𝕜}
    (hz : 1 < ‖z‖) : HasSum (fun n : ℕ ↦ z⁻¹ ^ (n + 1) • a ^ n) (resolvent a z) := by
  obtain ⟨hsum, u, hu, hu'⟩ := exists_units_of_norm_pow_le ha hz
  rw [resolvent, ← hu, Ring.inverse_unit, hu']
  convert hsum.hasSum.const_smul z⁻¹ using 2 with n
  rw [smul_pow, smul_smul, pow_succ']

/-- Near the spectrum the resolvent is large: if `z1 - a` is invertible and `w` is a spectral
point, then `1 ≤ ‖(z1 - a)⁻¹‖ |z - w| ‖1‖`, since otherwise `w1 - a` would be a unit by
`Units.ofNearby`. -/
theorem one_le_norm_resolvent_mul_norm_sub {a : A} {z w : 𝕜} (hz : z ∈ resolventSet 𝕜 a)
    (hw : w ∈ spectrum 𝕜 a) : 1 ≤ ‖resolvent a z‖ * (‖z - w‖ * ‖(1 : A)‖) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · simp [spectrum.of_subsingleton] at hw
  by_contra! hlt
  obtain ⟨u, hu⟩ := hz
  have hRu : resolvent a z = ↑u⁻¹ := by rw [resolvent, ← hu, Ring.inverse_unit]
  have hpos : 0 < ‖resolvent a z‖ := hRu ▸ Units.norm_pos u⁻¹
  refine hw ⟨u.ofNearby (algebraMap 𝕜 A w - a) ?_, rfl⟩
  rw [hu, sub_sub_sub_cancel_right, ← map_sub, norm_algebraMap, norm_sub_rev, ← hRu]
  calc ‖z - w‖ * ‖(1 : A)‖
      = ‖resolvent a z‖⁻¹ * (‖resolvent a z‖ * (‖z - w‖ * ‖(1 : A)‖)) := by field_simp
    _ < ‖resolvent a z‖⁻¹ * 1 := by gcongr
    _ = ‖resolvent a z‖⁻¹ := mul_one _

/-- Beyond a nonzero spectral point `w₀` of maximal modulus the resolvent is large: for every
`t > 1` the point `t w₀` lies in the resolvent set, at distance `(t - 1) |w₀|` from `w₀`, so
`1 ≤ ‖(t w₀ 1 - b)⁻¹‖ (t - 1) |w₀| ‖1‖`. -/
theorem one_le_norm_resolvent_mul_of_isMaxOn {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {b : B} {w₀ : ℂ} (hw₀ : w₀ ∈ spectrum ℂ b)
    (hmax : IsMaxOn (‖·‖) (spectrum ℂ b) w₀) (hw₀0 : w₀ ≠ 0) {t : ℝ} (ht : 1 < t) :
    1 ≤ ‖resolvent b (t • w₀)‖ * ((t - 1) * ‖w₀‖ * ‖(1 : B)‖) := by
  have hz : ‖w₀‖ < ‖t • w₀‖ := by
    rw [norm_smul_of_nonneg (by linarith)]
    nlinarith [norm_pos_iff.2 hw₀0]
  have hdist : ‖t • w₀ - w₀‖ = (t - 1) * ‖w₀‖ := by
    rw [show t • w₀ - w₀ = (t - 1) • w₀ by rw [sub_smul, one_smul],
      norm_smul_of_nonneg (by linarith)]
  have hzres : t • w₀ ∈ resolventSet ℂ b :=
    notMem_iff.1 fun h ↦ (isMaxOn_iff.1 hmax _ h).not_gt hz
  simpa only [hdist, mul_assoc] using one_le_norm_resolvent_mul_norm_sub hzres hw₀

end spectrum
