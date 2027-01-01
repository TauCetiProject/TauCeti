/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.DyadicPartition

/-!
# Dyadic gaps

Let `ψ₀, ψ₁, ψ₂, …` be a smooth dyadic family of functions on a normed space
(`TauCeti.IsDyadicFamily`), such as a dyadic partition of unity. We say that it has *dyadic gap* `N`
(`TauCeti.IsDyadicGap`) if the supports of `ψₖ` and `ψⱼ` are separated by a sphere about the origin
whenever `k + N < j`: every point of the first has norm at most that of every point of the second.

This is the condition on the frequency supports under which the products `S_{j-N} u · ψⱼ(D) v` of
Bony's paraproduct, with `S_m = ∑_{k < m} ψₖ(D)`, have small low frequencies. The supports may touch
a common sphere, as they do for `N = 1` in the partition of a cutoff function equal to `1` on the
unit ball and to `0` outside the ball of radius `2`.

## Main declarations

* `TauCeti.IsDyadicGap`: the gap condition, with `TauCeti.isDyadicGap_iff` and
  `TauCeti.IsDyadicGap.norm_le`.
* `TauCeti.IsDyadicFamily.exists_isDyadicGap`: every smooth dyadic family has a dyadic gap.
* `TauCeti.isDyadicGap_telescope`: the partition of a cutoff function equal to `1` on the ball of
  radius `r` and to `0` outside the ball of radius `R` has dyadic gap `N` if `R ≤ 2^N r`.
* `ContDiffBump.isDyadicGap_inhomogeneousLittlewoodPaley`: the case of a bump function.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Section 2.8.1.
-/

public section

open Metric
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] {ψ : ℕ → E → ℝ} {N N' : ℕ}

/-- The sequence `ψ₀, ψ₁, ψ₂, …` of functions on `E` has **dyadic gap** `N` if, for `k + N < j`,
every point where `ψₖ` does not vanish has norm at most that of every point where `ψⱼ` does not
vanish. The two supports may touch a common sphere. -/
def IsDyadicGap (ψ : ℕ → E → ℝ) (N : ℕ) : Prop :=
  ∀ ⦃j k : ℕ⦄, k + N < j → ∀ ⦃ξ η : E⦄, ψ k ξ ≠ 0 → ψ j η ≠ 0 → ‖ξ‖ ≤ ‖η‖

/-- Unfolding `TauCeti.IsDyadicGap`. -/
theorem isDyadicGap_iff : IsDyadicGap ψ N ↔
    ∀ ⦃j k : ℕ⦄, k + N < j → ∀ ⦃ξ η : E⦄, ψ k ξ ≠ 0 → ψ j η ≠ 0 → ‖ξ‖ ≤ ‖η‖ :=
  Iff.rfl

/-- If `ψ` has dyadic gap `N` and `k + N < j`, every point where `ψₖ` does not vanish has norm at
most that of every point where `ψⱼ` does not vanish. -/
theorem IsDyadicGap.norm_le (h : IsDyadicGap ψ N) {j k : ℕ} (hjk : k + N < j) {ξ η : E}
    (hξ : ψ k ξ ≠ 0) (hη : ψ j η ≠ 0) : ‖ξ‖ ≤ ‖η‖ :=
  h hjk hξ hη

/-- A dyadic gap can be enlarged. -/
theorem IsDyadicGap.mono (h : IsDyadicGap ψ N) (hN : N ≤ N') : IsDyadicGap ψ N' :=
  fun _ _ hjk ↦ h (by omega)

variable [NormedSpace ℝ E]

/-- Every smooth dyadic family has a dyadic gap. -/
theorem IsDyadicFamily.exists_isDyadicGap (hψ : IsDyadicFamily ψ) : ∃ N, IsDyadicGap ψ N := by
  obtain ⟨a, _, ha, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  obtain ⟨b, -, hb⟩ := hψ.exists_nonneg_and_tsupport_subset_closedBall
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((b + 1) / a) (one_lt_two (α := ℝ))
  refine ⟨N, fun j k hjk ξ η hξ hη ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have h2 : (2 : ℝ) ^ k * 2 ^ N ≤ 2 ^ j := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two hjk.le
  have h3 : 2 ^ k * (b + 1) ≤ 2 ^ j * a := by
    calc 2 ^ k * (b + 1) ≤ 2 ^ k * (2 ^ N * a) := by
          gcongr
          exact ((div_lt_iff₀ ha).1 hN).le
      _ ≤ 2 ^ j * a := by rw [← mul_assoc]; gcongr
  have h4 : ‖ξ‖ ≤ 2 ^ k * b :=
    mem_closedBall_zero_iff.1 (hb k k le_rfl (subset_tsupport _ hξ))
  linarith [(hab j η hη).2]

/-- If the `ψₖ` with `k + N < j` and `ψⱼ` are separated by a dyadic gap, some sphere about `0`
separates their supports, and for a dyadic family its radius is at least `2^j a - 1`, with `a > 0`
independent of `j`. -/
theorem IsDyadicFamily.exists_forall_exists_separating_radius (hψ : IsDyadicFamily ψ)
    (hN : IsDyadicGap ψ N) : ∃ a : ℝ, 0 < a ∧ ∀ j : ℕ, ∃ R : ℝ, 2 ^ j * a - 1 ≤ R ∧
      (∀ k ξ, k + N < j → ψ k ξ ≠ 0 → ‖ξ‖ ≤ R) ∧ ∀ η, ψ j η ≠ 0 → R ≤ ‖η‖ := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  refine ⟨a, ha, fun j ↦ ?_⟩
  obtain ⟨R, hR, hR'⟩ := exists_between_of_forall_le
    (s := insert (2 ^ j * a - 1) {x | ∃ k ξ, k + N < j ∧ ψ k ξ ≠ 0 ∧ ‖ξ‖ = x})
    (t := insert (2 ^ j * max a b) {x | ∃ η, ψ j η ≠ 0 ∧ ‖η‖ = x})
    (Set.insert_nonempty _ _) (Set.insert_nonempty _ _) (by
      rintro x (rfl | ⟨k, ξ, hk, hξ, rfl⟩) y (rfl | ⟨η, hη, rfl⟩)
      · have : 2 ^ j * a ≤ 2 ^ j * max a b := by gcongr; exact le_max_left _ _
        linarith
      · linarith [(hab j η hη).2]
      · have := le_max_right a b
        have _ : 0 ≤ max a b := ha.le.trans (le_max_left a b)
        calc ‖ξ‖ ≤ 2 ^ k * b := (hab k ξ hξ).1
          _ ≤ 2 ^ k * max a b := by gcongr
          _ ≤ 2 ^ j * max a b := by gcongr; exacts [one_le_two, by omega]
      · exact hN hk hξ hη)
  exact ⟨R, hR (Set.mem_insert _ _), fun k ξ hk hξ ↦ hR (.inr ⟨k, ξ, hk, hξ, rfl⟩),
    fun η hη ↦ hR' (.inr ⟨η, hη, rfl⟩)⟩

/-- **The dyadic gap of the partition of a cutoff function.** Let `χ` be equal to `1` on the closed
ball of radius `r > 0` and to `0` outside the closed ball of radius `R`. If `R ≤ 2^N r`, then the
partition `ψ₀ = χ`, `ψⱼ = χ (2^{-j} ·) - χ (2^{1-j} ·)` has dyadic gap `N`. For `r = 1`, `R = 2`
one can take `N = 1`. -/
theorem isDyadicGap_telescope {χ : E → ℝ} {r R : ℝ} (hr : 0 < r) (h1 : ∀ ξ, ‖ξ‖ ≤ r → χ ξ = 1)
    (h0 : ∀ ξ, R < ‖ξ‖ → χ ξ = 0) (hψ0 : ψ 0 = χ)
    (hψ : ∀ j ξ, ψ (j + 1) ξ = χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ))
    (hN : R ≤ 2 ^ N * r) : IsDyadicGap ψ N := by
  intro j k hjk ξ η hξ hη
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [hψ] at hη
  have hξR : ‖ξ‖ ≤ 2 ^ k * R := by
    rcases k with _ | k
    · rw [hψ0] at hξ
      simpa using le_of_not_gt fun h ↦ hξ (h0 ξ h)
    · rw [hψ] at hξ
      exact (norm_le_and_le_norm_of_telescope_ne_zero hr h1 h0 hξ).1
  calc ‖ξ‖ ≤ 2 ^ k * (2 ^ N * r) := hξR.trans (by gcongr)
    _ = 2 ^ (k + N) * r := by rw [pow_add, mul_assoc]
    _ ≤ 2 ^ j * r := by gcongr; exacts [one_le_two, by omega]
    _ = 2 ^ (j + 1) * (r / 2) := by rw [pow_succ]; ring
    _ ≤ ‖η‖ := (norm_le_and_le_norm_of_telescope_ne_zero hr h1 h0 hη).2

end TauCeti

/-- The inhomogeneous Littlewood–Paley partition of a bump function `φ` has dyadic gap `N` if
`φ.rOut ≤ 2^N φ.rIn`. -/
theorem ContDiffBump.isDyadicGap_inhomogeneousLittlewoodPaley {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] (φ : ContDiffBump (0 : E)) {N : ℕ}
    (hN : φ.rOut ≤ 2 ^ N * φ.rIn) : TauCeti.IsDyadicGap φ.inhomogeneousLittlewoodPaley N :=
  TauCeti.isDyadicGap_telescope φ.rIn_pos
    (fun _ hξ ↦ φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hξ))
    (fun _ hξ ↦ φ.zero_of_le_dist (by simpa using hξ.le))
    φ.inhomogeneousLittlewoodPaley_zero φ.inhomogeneousLittlewoodPaley_succ_apply hN
