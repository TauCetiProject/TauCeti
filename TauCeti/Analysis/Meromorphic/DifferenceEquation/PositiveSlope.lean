/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.MaxAbsRowSum

/-!
# Positive integral slopes for analytic difference equations

Over a complete nontrivially normed field, the operator `x ↦ z^d D x(qz) - x(z)` on meromorphic
vector germs is bijective when `d > 0` and `‖q‖ < 1`, for every constant matrix `D`. Injectivity
and the Laurent-coefficient solution hold by forward recurrence from the lowest Laurent degree. When
`‖q‖ < 1`, the factor `q^(n - d)` contracts the recurrence step, giving a geometric bound on the
nonnegative coefficients and therefore a meromorphic germ solution.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque 355 (2013), §3.1 and Appendix A.7.
-/

public noncomputable section

open Filter Function
open scoped Matrix Topology

namespace TauCeti.meromorphicGerms

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]

local notation "K" => meromorphicGerms 𝕜 0

/-- For positive `d`, the normalized positive-slope difference operator is injective for every
unit dilation and every constant matrix. -/
theorem monomialMulRescaleSub_injective (q : 𝕜ˣ) {d : ℕ} (hd : 0 < d) (D : Matrix ι ι 𝕜) :
    Injective (monomialMulRescaleSub q d D) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨N, hN⟩ := exists_vectorLaurentCoeff_lower_bound x
  have hzero (k : ℕ) : vectorLaurentCoeff (-(N : ℤ) + k) x = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hprev : vectorLaurentCoeff (-(N : ℤ) + k - d) x = 0 := by
        by_cases hk : k < d
        · exact hN _ (by omega)
        · have hshift : -(N : ℤ) + k - d = -(N : ℤ) + ↑(k - d) := by omega
          rw [hshift]
          exact ih (k - d) (by omega)
      have hcoeff := congrArg (vectorLaurentCoeff (-(N : ℤ) + k)) hx
      rw [map_zero, vectorLaurentCoeff_monomialMulRescaleSub, hprev, Matrix.mulVec_zero,
        smul_zero, zero_sub, neg_eq_zero] at hcoeff
      exact hcoeff
  apply vectorLaurentCoeff_injective
  funext m
  dsimp only
  rw [map_zero]
  by_cases hm : m < -(N : ℤ)
  · exact hN m hm
  · have hshift : -(N : ℤ) + ↑((m + N).toNat) = m := by omega
    rw [← hshift]
    exact hzero (m + N).toNat

private def forwardRecurrenceNat (q : 𝕜ˣ) (d : ℕ) (hd : 0 < d) (D : Matrix ι ι 𝕜)
    (N : ℕ) (y : ℤ → ι → 𝕜) (k : ℕ) : ι → 𝕜 :=
  if d ≤ k then
    (q : 𝕜) ^ (-(N : ℤ) + k - d) •
      (D *ᵥ forwardRecurrenceNat q d hd D N y (k - d)) - y (-(N : ℤ) + k)
  else -y (-(N : ℤ) + k)
termination_by k
decreasing_by omega

private def forwardRecurrence (q : 𝕜ˣ) (d : ℕ) (hd : 0 < d) (D : Matrix ι ι 𝕜)
    (N : ℕ) (y : ℤ → ι → 𝕜) (m : ℤ) : ι → 𝕜 :=
  if m < -(N : ℤ) then 0 else forwardRecurrenceNat q d hd D N y (m + N).toNat

private theorem forwardRecurrence_eq_zero_of_lt (q : 𝕜ˣ) (d : ℕ) (hd : 0 < d)
    (D : Matrix ι ι 𝕜) (N : ℕ) (y : ℤ → ι → 𝕜) {m : ℤ} (hm : m < -(N : ℤ)) :
    forwardRecurrence q d hd D N y m = 0 := by
  rw [forwardRecurrence, ite_eq_left hm]

private theorem forwardRecurrence_eq (q : 𝕜ˣ) (d : ℕ) (hd : 0 < d) (D : Matrix ι ι 𝕜)
    (N : ℕ) {y : ℤ → ι → 𝕜} (hy : ∀ m < -(N : ℤ), y m = 0) (m : ℤ) :
    (q : 𝕜) ^ (m - d) • (D *ᵥ forwardRecurrence q d hd D N y (m - d)) -
      forwardRecurrence q d hd D N y m = y m := by
  by_cases hm : m < -(N : ℤ)
  · rw [forwardRecurrence_eq_zero_of_lt q d hd D N y (by omega : m - d < -(N : ℤ)),
      forwardRecurrence_eq_zero_of_lt q d hd D N y hm, Matrix.mulVec_zero, smul_zero,
      sub_zero, hy m hm]
  · let k : ℕ := (m + N).toNat
    have hk : -(N : ℤ) + k = m := by dsimp [k]; omega
    have hm' : forwardRecurrence q d hd D N y m = forwardRecurrenceNat q d hd D N y k := by
      rw [forwardRecurrence, ite_eq_right hm]
    rw [hm']
    conv_rhs => rw [← hk]
    rw [forwardRecurrenceNat]
    split_ifs with hdk
    · have hmd : ¬ m - d < -(N : ℤ) := by omega
      have hkd : (m - d + N).toNat = k - d := by dsimp [k]; omega
      rw [forwardRecurrence, ite_eq_right hmd, hkd, hk]
      abel
    · have hmd : m - d < -(N : ℤ) := by dsimp [k] at hdk; omega
      rw [forwardRecurrence_eq_zero_of_lt q d hd D N y hmd, Matrix.mulVec_zero, smul_zero,
        zero_sub, neg_neg, hk]

private theorem exists_weighted_bound_forwardRecurrence (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (D : Matrix ι ι 𝕜) (N : ℕ) {y : ℤ → ι → 𝕜}
    (hy₀ : ∀ m < -(N : ℤ), y m = 0) {r : 𝕜} {M : ℝ}
    (hy : ∀ n : ℕ, ‖r ^ n • y n‖ ≤ M) :
    ∃ B : ℝ, ∀ n : ℕ, ‖r ^ n • forwardRecurrence q d hd D N y n‖ ≤ B := by
  let c := forwardRecurrence q d hd D N y
  let A : ℝ := ‖r‖ ^ d * (Matrix.maxAbsRowSum D : ℝ)
  have ht : Tendsto (fun k : ℕ ↦ A * ‖(q : 𝕜)‖ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).const_mul A
  obtain ⟨K₀, hK₀⟩ :=
    eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let B : ℝ := max (2 * max M 0) (∑ j ∈ Finset.range (K₀ + d), ‖r ^ j • c j‖)
  refine ⟨B, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < K₀ + d
    · exact (Finset.single_le_sum (f := fun j : ℕ ↦ ‖r ^ j • c j‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · let k : ℕ := n - d
      have hcn : c n = (q : 𝕜) ^ (k : ℤ) • (D *ᵥ c k) - y n := by
        have heq := forwardRecurrence_eq q d hd D N hy₀ (n : ℤ)
        have hshift : (n : ℤ) - d = (k : ℤ) := by omega
        rw [hshift] at heq
        linear_combination (norm := abel) -heq
      have hscaled : r ^ n • c n =
          (r ^ d * (q : 𝕜) ^ k) • (D *ᵥ (r ^ k • c k)) - r ^ n • y n := by
        rw [hcn, smul_sub, Matrix.mulVec_smul, smul_smul, smul_smul, zpow_natCast,
          ← Nat.sub_add_cancel (by omega : d ≤ n), pow_add]
        congr 2; ring
      have hstep : ‖(r ^ d * (q : 𝕜) ^ k) • (D *ᵥ (r ^ k • c k))‖ ≤ (1 / 2 : ℝ) * B := by
        rw [norm_smul, norm_mul, norm_pow, norm_pow]
        calc
          _ ≤ ‖r‖ ^ d * ‖(q : 𝕜)‖ ^ k * ((Matrix.maxAbsRowSum D : ℝ) * ‖r ^ k • c k‖) := by
            gcongr; exact D.norm_mulVec_le (r ^ k • c k)
          _ = (A * ‖(q : 𝕜)‖ ^ k) * ‖r ^ k • c k‖ := by dsimp [A]; ring
          _ ≤ (1 / 2 : ℝ) * B :=
            mul_le_mul (hK₀ k (by omega)).le (ih k (by omega)) (norm_nonneg _) (by norm_num)
      have hM : ‖r ^ n • y n‖ ≤ (1 / 2 : ℝ) * B := by
        linarith [hy n, le_max_left M 0,
          le_max_left (2 * max M 0) (∑ j ∈ Finset.range (K₀ + d), ‖r ^ j • c j‖)]
      rw [hscaled]
      exact (norm_sub_le _ _).trans (by linarith)

section Complete

variable [CompleteSpace 𝕜]

/-- For positive `d` and a contracting dilation `‖q‖ < 1`, the normalized positive-slope
difference operator is surjective over a complete field. -/
theorem monomialMulRescaleSub_surjective (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (D : Matrix ι ι 𝕜) :
    Surjective (monomialMulRescaleSub q d D) := by
  intro y
  obtain ⟨N, hN⟩ := exists_vectorLaurentCoeff_lower_bound y
  obtain ⟨r, M, hr, hy⟩ := exists_weighted_vectorLaurentCoeff_bound y
  obtain ⟨B, hB⟩ := exists_weighted_bound_forwardRecurrence q hq hd D N hN hy
  obtain ⟨x, hx⟩ := exists_vector_of_laurentCoeff_bound hr
    (fun m hm ↦ forwardRecurrence_eq_zero_of_lt q d hd D N _ hm) hB
  refine ⟨x, vectorLaurentCoeff_injective (funext fun m ↦ ?_)⟩
  dsimp only
  rw [vectorLaurentCoeff_monomialMulRescaleSub, hx (m - d), hx m]
  exact forwardRecurrence_eq q d hd D N hN m

/-- For positive `d` and a contracting dilation `‖q‖ < 1`, the normalized positive-slope
difference operator is bijective over a complete field. -/
theorem monomialMulRescaleSub_bijective (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (D : Matrix ι ι 𝕜) :
    Bijective (monomialMulRescaleSub q d D) :=
  ⟨monomialMulRescaleSub_injective q hd D, monomialMulRescaleSub_surjective q hq hd D⟩

/-- For positive `d` and a contracting dilation `‖q‖ < 1`, the normalized positive-slope
difference operator is a linear equivalence over a complete field. -/
def monomialMulRescaleSubEquiv (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (D : Matrix ι ι 𝕜) :
    (ι → K) ≃ₗ[𝕜] (ι → K) :=
  LinearEquiv.ofBijective (monomialMulRescaleSub q d D)
    (monomialMulRescaleSub_bijective q hq hd D)

/-- Applying `monomialMulRescaleSubEquiv` agrees with `monomialMulRescaleSub`. -/
@[simp]
theorem monomialMulRescaleSubEquiv_apply (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (D : Matrix ι ι 𝕜) (x : ι → K) :
    monomialMulRescaleSubEquiv q hq hd D x = monomialMulRescaleSub q d D x := (rfl)

end Complete

end TauCeti.meromorphicGerms
