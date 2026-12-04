/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Topology.Instances.Matrix

/-!
# The Neumann series criterion for nonnegative matrices

For an entrywise nonnegative real square matrix `B`, its complexification has spectral radius
less than one if and only if `1 - B` is invertible with entrywise nonnegative inverse. This
criterion recognizes nonsingular M-matrices of the form `1 - B`.
-/

public section

open scoped Matrix Topology
open Filter

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For an entrywise nonnegative real square matrix `B`, the spectral radius of its
complexification is less than one if and only if `1 - B` is a unit with entrywise nonnegative
inverse. This is the nonsingular M-matrix criterion for `1 - B` (Saad, *Iterative Methods for
Sparse Linear Systems*, Theorem 1.29). -/
theorem spectralRadius_map_lt_one_iff_isUnit_one_sub_and_inv_nonneg
    (B : Matrix n n ℝ) (hB : ∀ i j, 0 ≤ B i j) :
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

end Matrix
