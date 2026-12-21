/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.TimeCompactness
public import TauCeti.MeasureTheory.Function.L1ContinuousOn

/-!
# Compactness in `C([0, T]; L¹_loc)` for conservation laws on the line

Approximate solutions `w k : ℝ → ℝ → ℝ` of a scalar conservation law, functions of time and space,
that are bounded by a constant, of uniformly bounded variation in space, and Lipschitz in time in
`L¹` up to errors `ρ k → 0`, have a subsequence that converges in `L¹(K)` uniformly in
`t ∈ [0, T]`, for every compact `K`, to a limit continuous in time with values in `L¹`
(`TauCeti.IsL1ContinuousOn`). This is the case of the line of the general compactness theorem
`TauCeti.exists_subseq_tendsto_iSup_setLIntegral_enorm_sub`.

## Main results

* `TauCeti.exists_subseq_tendsto_iSup_lintegral`: compactness in `C([0, T]; L¹_loc(ℝ))` for
  uniformly bounded functions of bounded variation with a Lipschitz modulus `L |t - s|` in time.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015, Theorem A.11, p. 437.
-/

public section

namespace TauCeti

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- **Compactness in `C([0, T]; L¹_loc)` on the line.** A sequence of space-time functions
`w k : ℝ → ℝ → ℝ` with a.e. strongly measurable slices, bounded by `C`, with
`|D (w k t)|(ℝ) ≤ V` for `t ∈ [0, T]`, and equicontinuous in time in `L¹` up to errors `ρ k → 0`,
`∫⁻ |w k t - w k s| ≤ L |t - s| + ρ k` on `[0, T]`, has a subsequence converging in `L¹(K)`
uniformly in `t ∈ [0, T]`, for every compact `K`, to a limit `w'` with a.e. strongly measurable
slices that is continuous in time with values in `L¹` on `[0, T]`. -/
theorem exists_subseq_tendsto_iSup_lintegral {w : ℕ → ℝ → ℝ → ℝ} {T C V L : ℝ} {ρ : ℕ → ℝ}
    (hmeas : ∀ k t, AEStronglyMeasurable (w k t) volume) (hbd : ∀ k t x, |w k t x| ≤ C)
    (hTV : ∀ k, ∀ t ∈ Icc 0 T, totalVariationOn volume ⊤ (w k t) ≤ ENNReal.ofReal V)
    (htime : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ∫⁻ x, ‖w k t x - w k s x‖ₑ ≤ ENNReal.ofReal (L * |t - s| + ρ k))
    (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w' : ℝ → ℝ → ℝ), StrictMono φ ∧
      (∀ t, AEStronglyMeasurable (w' t) volume) ∧ IsL1ContinuousOn w' (Icc 0 T) ∧
      ∀ K : Set ℝ, IsCompact K → Tendsto (fun j => ⨆ t ∈ Icc 0 T,
        ∫⁻ x in K, ‖w (φ j) t x - w' t x‖ₑ) atTop (𝓝 0) := by
  have hω : Tendsto (fun h : ℝ => ENNReal.ofReal (L * h)) (𝓝[≥] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul L).mono_left
      nhdsWithin_le_nhds)
  have hbd' (K : Set ℝ) (hK : IsCompact K) : ∃ M ≠ ⊤, ∀ k, ∀ t ∈ Icc 0 T,
      ∫⁻ x in K, ‖w k t x‖ₑ ≤ M := by
    refine ⟨ENNReal.ofReal C * volume K, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hK.measure_lt_top.ne, fun k t _ => ?_⟩
    calc ∫⁻ x in K, ‖w k t x‖ₑ ≤ ∫⁻ _ in K, ENNReal.ofReal C := lintegral_mono fun x => by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hbd k t x)
      _ = ENNReal.ofReal C * volume K := setLIntegral_const K _
  obtain ⟨φ, w', hφ, hw'm, hw'L, hw'⟩ := exists_subseq_tendsto_iSup_setLIntegral_enorm_sub
    (ω := fun h => ENNReal.ofReal (L * h)) (ρ := fun k => ENNReal.ofReal (ρ k))
    ENNReal.ofReal_ne_top (fun k t _ => hmeas k t) hbd' hTV
    (fun k s hs t ht => (htime k s hs t ht).trans ENNReal.ofReal_add_le) hω
    (by simpa using ENNReal.tendsto_ofReal hρ)
  exact ⟨φ, w', hφ, hw'm, isL1ContinuousOn_of_lintegral_enorm_sub_le hω hw'L, hw'⟩

end TauCeti
