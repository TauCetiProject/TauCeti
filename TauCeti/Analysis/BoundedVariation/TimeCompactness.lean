/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.MeasureTheory.Function.TimeCompactness
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Compactness in `C([0, T]; L¹_loc)`

The compactness theorem of this file is the time-dependent form of the compactness of functions
of bounded variation, as used for the convergence of numerical schemes for conservation laws. Let
`Ω` be an open subset of a finite-dimensional real inner product space `E` with an additive Haar
measure `μ`, and let `w k t` be functions on `E`, for `k : ℕ` and times `t ∈ [0, T]`, such that

* the slices `w k t` are a.e. strongly measurable on `Ω`;
* at each time `t`, every compact `K ⊆ Ω` has an open neighbourhood `U ⊆ Ω` on which the `L¹`
  norms and variations of the slices are bounded uniformly in `k`;
* they are equicontinuous in time in `L¹(Ω)` up to errors `ρ k → 0`:
  `∫⁻_Ω |w k t - w k s| ≤ ω |t - s| + ρ k`, where `ω 0 = 0` and `ω h → 0` as `h → 0⁺`.

Then a subsequence `w (φ j)` converges in `L¹(K)` uniformly in `t ∈ [0, T]`, for every compact
`K ⊆ Ω`, to a limit `w'` whose slices are a.e. strongly measurable on `Ω` and satisfy
`∫⁻_Ω |w' t - w' s| ≤ ω |t - s|`. Thus the limit is continuous in `L¹_loc(Ω)` on `[0, T]`, with a
global `L¹(Ω)` estimate on time differences. The whole space is the case `Ω = ⊤`.
For `T < 0` the interval is empty and the statement is vacuous.

The proof uses `TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_le`
at each time and applies `TauCeti.exists_subseq_tendsto_iSup_setLIntegral_enorm_sub_of_slices` to
the compact subsets of `Ω`. Exhausting `Ω` by open sets with compact closures in `Ω` gives the
global time estimate.

## Main results

* `TauCeti.exists_subseq_tendsto_iSup_setLIntegral_enorm_sub`: compactness in
  `C([0, T]; L¹_loc(Ω))` for families of bounded variation on an open set `Ω`, equicontinuous in
  time up to vanishing errors.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015, Theorem A.11, p. 437.
-/

public section

namespace TauCeti

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {w : ℕ → ℝ → E → ℝ} {T : ℝ}
  {ω : ℝ → ℝ≥0∞} {ρ : ℕ → ℝ≥0∞}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- At a fixed time of `[0, T]`, every subsequence has a further subsequence converging
in `L¹_loc(Ω)`. -/
private theorem exists_subseq_tendsto_slice
    (hmeas : ∀ k, ∀ t ∈ Icc 0 T, AEStronglyMeasurable (w k t) (μ.restrict Ω))
    (hbd : ∀ t ∈ Icc 0 T, ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E,
      K ⊆ (U : Set E) ∧ U ≤ Ω ∧ ∃ M : ℝ≥0, ∀ k,
        ∫⁻ x in U, ‖w k t x‖ₑ ∂μ ≤ M ∧ totalVariationOn μ U (w k t) ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ψ : ℕ → ℕ) :
    ∃ v : E → ℝ, AEStronglyMeasurable v (μ.restrict Ω) ∧ ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      ∀ K, IsCompact K → K ⊆ Ω →
        Tendsto (fun n => ∫⁻ x in K, ‖w (ψ (ψ' n)) t x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
  obtain ⟨v, hv, ψ', hψ', hlim⟩ :=
    exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_le
      (Ω := Ω) (μ := μ) (u := fun n => w (ψ n) t) (fun n => hmeas (ψ n) t ht) fun K hK hKΩ => by
        obtain ⟨U, hU, hUΩ, M, hM⟩ := hbd t ht K hK hKΩ
        exact ⟨U, hU, hUΩ, M, fun n => hM (ψ n)⟩
  exact ⟨v, hv.aestronglyMeasurable, ψ', hψ', hlim⟩

/-- **Compactness in `C([0, T]; L¹_loc(Ω))`.** Let `Ω` be an open subset of `E` and let `w k t` be
functions on `E`, for `k : ℕ` and `t ∈ [0, T]`, that are a.e. strongly measurable on `Ω`. Suppose
that at each time every compact `K ⊆ Ω` has an open neighbourhood `U ⊆ Ω` on which their `L¹` norms
and variations are uniformly bounded in `k`. Assume `∫⁻_Ω |w k t - w k s| ≤ ω |t - s| + ρ k` with
`ρ k → 0`, `ω 0 = 0` and `ω h → 0` as `h → 0⁺`. Then a subsequence `w (φ j)` converges in `L¹(K)`,
uniformly in `t ∈ [0, T]`, for every compact `K ⊆ Ω`, to a limit `w'` with slices a.e. strongly
measurable on `Ω` and `∫⁻_Ω |w' t - w' s| ≤ ω |t - s|` on `[0, T]`.
The slices `w' t` for `t ∉ [0, T]` are junk values. -/
theorem exists_subseq_tendsto_iSup_setLIntegral_enorm_sub
    (hmeas : ∀ k, ∀ t ∈ Icc 0 T, AEStronglyMeasurable (w k t) (μ.restrict Ω))
    (hbd : ∀ t ∈ Icc 0 T, ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E,
      K ⊆ (U : Set E) ∧ U ≤ Ω ∧ ∃ M : ℝ≥0, ∀ k,
        ∫⁻ x in U, ‖w k t x‖ₑ ∂μ ≤ M ∧ totalVariationOn μ U (w k t) ≤ M)
    (htime : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ∫⁻ x in Ω, ‖w k t x - w k s x‖ₑ ∂μ ≤ ω |t - s| + ρ k)
    (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w' : ℝ → E → ℝ), StrictMono φ ∧
      (∀ t, AEStronglyMeasurable (w' t) (μ.restrict Ω)) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∫⁻ x in Ω, ‖w' t x - w' s x‖ₑ ∂μ ≤ ω |t - s|) ∧
      ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun j => ⨆ t ∈ Icc 0 T,
        ∫⁻ x in K, ‖w (φ j) t x - w' t x‖ₑ ∂μ) atTop (𝓝 0) := by
  -- On a compact `K ⊆ Ω` the measures `μ` and `μ.restrict Ω` agree.
  have hres {K : Set E} (hK : K ⊆ Ω) : (μ.restrict Ω).restrict K = μ.restrict K :=
    Measure.restrict_restrict_of_subset hK
  obtain ⟨φ, w', hφ, hm, hmod, hlim⟩ :=
    exists_subseq_tendsto_iSup_setLIntegral_enorm_sub_of_slices (μ := μ.restrict Ω)
      (𝒦 := {K | IsCompact K ∧ K ⊆ Ω}) (ω := fun _ => ω) (ρ := fun _ => ρ) hmeas
      (fun _ ht ψ _ => by
        obtain ⟨v, hv, ψ', hψ', h⟩ := exists_subseq_tendsto_slice hmeas hbd ht ψ
        exact ⟨v, hv, ψ', hψ', fun K hK => by simpa only [hres hK.2] using h K hK.1 hK.2⟩)
      (fun K _ k s hs t ht => (setLIntegral_le_lintegral K _).trans (htime k s hs t ht))
      (fun _ _ => hω) (fun _ _ => hρ)
  refine ⟨φ, w', hφ, hm, fun s hs t ht => ?_,
    fun K hK hKΩ => by simpa only [hres hKΩ] using hlim K ⟨hK, hKΩ⟩⟩
  -- Exhaust `Ω` by an increasing sequence of open sets with compact closures in `Ω`.
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨V, hVc, hVΩ, hVm, hVU, -⟩ := Ω.exists_monotone_isCompact_closure_iUnion_eq
  rw [← hVU, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun _ _ h => hVm h)]
  exact iSup_le fun n => (lintegral_mono_set subset_closure).trans <| by
    simpa only [hres (hVΩ n)] using hmod _ ⟨hVc n, hVΩ n⟩ s hs t ht

end TauCeti
