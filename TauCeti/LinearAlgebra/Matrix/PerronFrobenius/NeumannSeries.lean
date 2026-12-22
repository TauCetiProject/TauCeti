/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.Topology.Instances.Matrix

/-!
# The Neumann series criterion for nonnegative matrices

For an entrywise nonnegative real square matrix `B`, its complexification has spectral radius
less than one if and only if `1 - B` is invertible with entrywise nonnegative inverse. This
criterion recognizes nonsingular M-matrices of the form `1 - B`. Rescaling, if the spectral radius
of `P` is less than `c`, then `c - P` is a nonsingular M-matrix, so some vector `x` with positive
entries has `P x < c x` entrywise. Scaling a real matrix by `c` scales the spectral radius of its
complexification by `|c|` (`Matrix.spectralRadius_map_smul`).
-/

public section

open scoped Matrix Topology
open Filter

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Scaling a real square matrix by `c` scales the spectral radius of its complexification by
`|c|`. -/
theorem spectralRadius_map_smul (c : ℝ) (X : Matrix n n ℝ) :
    spectralRadius ℂ ((c • X).map ((↑) : ℝ → ℂ)) =
      ENNReal.ofReal |c| * spectralRadius ℂ (X.map ((↑) : ℝ → ℂ)) := by
  classical
  have hmap : (c • X).map ((↑) : ℝ → ℂ) = (c : ℂ) • X.map ((↑) : ℝ → ℂ) := by
    ext i j
    simp
  rw [hmap, spectralRadius_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

/-- For an entrywise nonnegative real square matrix `B`, the spectral radius of its
complexification is less than one if and only if `1 - B` is a unit with entrywise nonnegative
inverse. This is the nonsingular M-matrix criterion for `1 - B` (Saad, *Iterative Methods for
Sparse Linear Systems*, Theorem 1.29). -/
theorem spectralRadius_map_lt_one_iff_isUnit_one_sub_and_inv_nonneg
    {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) < 1 ↔
      IsUnit (1 - B) ∧ ∀ i j, 0 ≤ ((1 - B)⁻¹) i j := by
  constructor
  · intro hnil
    rw [← isTopologicallyNilpotent_iff_spectralRadius_map_lt_one] at hnil
    refine ⟨hnil.isUnit_one_sub_of_isOpenUnits, fun i j ↦ ?_⟩
    have hsum : Tendsto (fun k ↦ ∑ l ∈ Finset.range k, B ^ l) atTop (𝓝 (1 - B)⁻¹) := by
      simpa only [nonsing_inv_eq_ringInverse] using hnil.tendsto_geom_sum_of_isOpenUnits
    have hij : Tendsto (fun k ↦ (∑ l ∈ Finset.range k, B ^ l) i j) atTop
        (𝓝 (((1 - B)⁻¹) i j)) :=
      (continuous_apply_apply i j).continuousAt.tendsto.comp hsum
    refine ge_of_tendsto' hij fun k ↦ ?_
    rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun l _ ↦ pow_apply_nonneg hB l i j
  · rintro ⟨hu, hinv⟩
    rcases isEmpty_or_nonempty n with hn | hn
    · simp only [spectralRadius_of_subsingleton, zero_lt_one]
    obtain ⟨r, -, hρ, v, hv, hv₀, hBv⟩ := exists_mulVec_eq_smul_of_nonneg hB
    rw [hρ, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    by_contra! hr
    have hsub : (1 - B) *ᵥ v ≤ 0 := by
      simpa only [sub_mulVec, one_mulVec, hBv, sub_nonpos, one_smul] using
        (smul_le_smul_of_nonneg_right hr hv : (1 : ℝ) • v ≤ r • v)
    have hle₀ : v ≤ 0 := by
      simpa only [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu),
        one_mulVec, mulVec_zero] using mulVec_mono hinv hsub
    exact hv₀ (le_antisymm hle₀ hv)

omit [DecidableEq n] in
/-- If an entrywise nonnegative real square matrix `P` has spectral radius (of its
complexification) less than `c`, then some vector `x` with positive entries satisfies
`(P *ᵥ x) i < c * x i` for every `i`. -/
theorem exists_pos_mulVec_lt_of_spectralRadius_lt {P : Matrix n n ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {c : ℝ} (hlt : spectralRadius ℂ (P.map ((↑) : ℝ → ℂ)) < ENNReal.ofReal c) :
    ∃ x : n → ℝ, (∀ i, 0 < x i) ∧ ∀ i, (P *ᵥ x) i < c * x i := by
  classical
  have hc0 : 0 < c := ENNReal.ofReal_pos.1 (pos_of_gt hlt)
  set B : Matrix n n ℝ := c⁻¹ • P
  have hB (i j : n) : 0 ≤ B i j := mul_nonneg (inv_nonneg.2 hc0.le) (hP i j)
  have hρB : spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) < 1 := by
    rw [spectralRadius_map_smul, abs_of_nonneg (inv_nonneg.2 hc0.le)]
    calc ENNReal.ofReal c⁻¹ * spectralRadius ℂ (P.map ((↑) : ℝ → ℂ))
        < ENNReal.ofReal c⁻¹ * ENNReal.ofReal c :=
          ENNReal.mul_lt_mul_right (by simpa using hc0) ENNReal.ofReal_ne_top hlt
      _ = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc0.ne', ENNReal.ofReal_one]
  obtain ⟨hu, hinv⟩ := (spectralRadius_map_lt_one_iff_isUnit_one_sub_and_inv_nonneg hB).1 hρB
  set x := (1 - B)⁻¹ *ᵥ (1 : n → ℝ)
  have hBx : (1 - B) *ᵥ x = 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec]
  -- Row `i` of `(1 - B) x = 𝟙` reads `x i - c⁻¹ (P x) i = 1`.
  have hrow (i : n) : x i - c⁻¹ * (P *ᵥ x) i = 1 := by
    simpa only [B, sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.one_apply] using congrFun hBx i
  have hPx (i : n) : 0 ≤ (P *ᵥ x) i :=
    mulVec_nonneg hP (mulVec_nonneg hinv fun _ ↦ zero_le_one) i
  refine ⟨x, fun i ↦ ?_, fun i ↦ ?_⟩
  · nlinarith [hrow i, hPx i, inv_nonneg.2 hc0.le]
  · have h := hrow i
    field_simp at h
    linarith

end Matrix
