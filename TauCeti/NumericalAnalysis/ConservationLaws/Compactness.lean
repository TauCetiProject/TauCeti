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
`t ∈ [0, T]`, for every compact `K`, to a limit `w'` continuous in `L¹_loc`. For each
`s ∈ [0, T]`, the integral of `|w' t - w' s|` over the whole line tends to zero as `t` tends to
`s` within `[0, T]` (`TauCeti.IsL1ContinuousOn`). This is the case
`Ω = ⊤` on the line of `TauCeti.exists_subseq_tendsto_iSup_setLIntegral_enorm_sub`.

## Main results

* `TauCeti.exists_subseq_tendsto_iSup_lintegral`: compactness in `C([0, T]; L¹_loc(ℝ))` for
  uniformly bounded functions of bounded variation with a Lipschitz modulus `L |t - s|` in time.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015, Theorem A.11, p. 437.
-/

public section

namespace TauCeti

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

/-- **Compactness in `C([0, T]; L¹_loc)` on the line.** A sequence of space-time functions
`w k : ℝ → ℝ → ℝ` with a.e. strongly measurable slices, bounded by `C`, with
`|D (w k t)|(ℝ) ≤ V` for `t ∈ [0, T]`, and equicontinuous in time in `L¹` up to errors `ρ k → 0`,
`∫⁻ |w k t - w k s| ≤ L |t - s| + ρ k` on `[0, T]`, has a subsequence converging in `L¹(K)`
uniformly in `t ∈ [0, T]`, for every compact `K`, to a limit `w'` with a.e. strongly measurable
slices. The limit satisfies `IsL1ContinuousOn w' (Icc 0 T)`, meaning that
`∫⁻ |w' t - w' s| → 0` as `t → s` within `[0, T]` for each `s ∈ [0, T]`. -/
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
  have hbd' (t : ℝ) (ht : t ∈ Icc 0 T) (K : Set ℝ) (hK : IsCompact K) :
      ∃ U : TopologicalSpace.Opens ℝ, K ⊆ (U : Set ℝ) ∧ U ≤ ⊤ ∧ ∃ M : ℝ≥0, ∀ k,
        ∫⁻ x in U, ‖w k t x‖ₑ ≤ M ∧ totalVariationOn volume U (w k t) ≤ M := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
    let M := ENNReal.ofReal C * volume (ball (0 : ℝ) r)
    have hM : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    refine ⟨⟨ball 0 r, isOpen_ball⟩, hr, le_top, (max M (ENNReal.ofReal V)).toNNReal, fun k => ?_⟩
    rw [ENNReal.coe_toNNReal (max_ne_top hM ENNReal.ofReal_ne_top)]
    refine ⟨?_, (totalVariationOn_mono le_top).trans ((hTV k t ht).trans (le_max_right _ _))⟩
    calc ∫⁻ x in ball (0 : ℝ) r, ‖w k t x‖ₑ
        ≤ ∫⁻ _ in ball (0 : ℝ) r, ENNReal.ofReal C := lintegral_mono fun x => by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hbd k t x)
      _ = M := setLIntegral_const _ _
      _ ≤ _ := le_max_left _ _
  obtain ⟨φ, w', hφ, hw'm, hw'L, hw'⟩ := exists_subseq_tendsto_iSup_setLIntegral_enorm_sub
    (Ω := ⊤) (ω := fun h => ENNReal.ofReal (L * h)) (ρ := fun k => ENNReal.ofReal (ρ k))
    (fun k t _ => by simpa using hmeas k t) (fun t ht K hK _ => hbd' t ht K hK)
    (fun k s hs t ht => by
      simpa using (htime k s hs t ht).trans ENNReal.ofReal_add_le) hω
    (by simpa using ENNReal.tendsto_ofReal hρ)
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hw'm hw'L
  exact ⟨φ, w', hφ, hw'm, isL1ContinuousOn_of_lintegral_enorm_sub_le hω hw'L,
    fun K hK => hw' K hK (subset_univ K)⟩

end TauCeti
