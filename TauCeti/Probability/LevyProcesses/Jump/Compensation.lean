/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.LevyProcesses.Jump.Measure
public import TauCeti.Probability.LevyProcesses.Triplet
public import TauCeti.Probability.Process.SkorokhodSpace.StopBefore
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.Jump.Poisson
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Jump.Restrict
import TauCeti.Probability.RandomMeasure.Compensation

/-!
# The compensation formula for the jumps of a Lévy process

Let `X` be a real Lévy process whose law at time `1` has the Lévy–Khintchine triplet `T`, with Lévy
measure `ν`, and write `ΔX_s = X s - X (s-)`. The jumps of `X` have compensator `ds ν(dr)`: for
every measurable `G ≥ 0` of a time, a path and a jump,

`E ∑_s G(s, stopBefore s X, ΔX_s) = E ∫_0^∞ ds ∫ ν(dr) G(s, stopBefore s X, r)`,

where the sum is over the jump times of `X`, and `TauCeti.Cadlag.stopBefore s X` is the path of `X`
before time `s`, frozen at `X (s-)`. More generally the formula holds for every nonnegative
predictable function of the time, the outcome and the jump, for a filtration `𝓕` such that the
increments of `X` after time `s` are independent of `𝓕 s`.

The proof has two steps. The number of jumps in a window `(s, t] × B` is almost surely a function of
the increments of `X` after time `s`, so it is independent of `𝓕 s`, and its mean is `(t - s) ν(B)`
because the jump measure is almost surely equal to a Poisson random measure
(`TauCeti.IsLevyProcess.exists_isPoissonRandomMeasure_ae_eq_levyJumpMeasure`). The formula then
extends from windows to predictable functions, by uniqueness of measures on a π-system
(`AEMeasurable.lintegral_lintegral_eq_of_forall_Ioc_prod`), and the path before the current time is
predictable (`MeasureTheory.Adapted.measurable_stopBefore_predictable`).

## Main results

* `TauCeti.IsLevyProcess.lintegral_lintegral_levyJumpMeasure`: the compensation formula for a
  predictable function of the jumps.
* `TauCeti.IsLevyProcess.lintegral_jumpPointMeasure_stopBefore`: the compensation formula for a
  function of the time, the path before it and the jump, and
  `TauCeti.IsLevyProcess.lintegral_tsum_stopBefore` its form as a sum over all times.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, Theorem 4.4.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

namespace IsLevyProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : LevyTriplet}

/-- **The compensation formula in one window.** If the increments of `X` after time `s` are
independent of `𝓕 s`, then `E[1_A J((s, s + r] × B)] = P(A) r ν(B)` for the jump measure `J` of `X`,
for `A` in `𝓕 s` and `B` measurable. -/
private theorem setLIntegral_levyJumpMeasure_window {X : ℝ≥0 → Ω → ℝ} (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {𝓕 : Filtration ℝ≥0 mΩ} {s : ℝ≥0}
    (hind : Indep (.comap (fun ω (u : Ici s) ↦ X u ω - X s ω) inferInstance) (𝓕 s) P)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) (r : ℝ≥0) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ ω in A, levyJumpMeasure X ω (Ioc s (s + r) ×ˢ B) ∂P =
      P A * (r * T.levyMeasure B) := by
  have hW : MeasurableSet (Ioc s (s + r) ×ˢ B) := measurableSet_Ioc.prod hB
  obtain ⟨Y, hYm, -, hXY⟩ := hX.exists_cadlag_ae_forall_eq
  let Z (ω : Ω) : Cadlag ℝ := Cadlag.restart s (Y ω)
  let F (ω : Ω) : ℝ≥0∞ := (Z ω).jumpPointMeasure (Ioc 0 r ×ˢ B)
  have hF : (fun ω ↦ levyJumpMeasure X ω (Ioc s (s + r) ×ˢ B)) =ᵐ[P] F := by
    filter_upwards [hXY] with ω hω
    simp only [levyJumpMeasure_def, hω, Cadlag.ofFun_coe, F, Z, Cadlag.jumpPointMeasure_restart,
      Cadlag.jumpPointMeasure_shift, Measure.map_prodMap_sub_Ioc_prod]
    exact (Measure.restrict_eq_self _ (prod_mono Ioc_subset_Ioi_self (subset_univ B))).symm
  -- The mean number of jumps in the window is its mass for the intensity of the jump measure.
  have hmean : ∫⁻ ω, F ω ∂P = r * T.levyMeasure B := by
    obtain ⟨N, hN, hXN⟩ := hX.exists_isPoissonRandomMeasure_ae_eq_levyJumpMeasure hT
    have hΛ : (nnvolume.prod T.levyMeasure) (Ioc s (s + r) ×ˢ B) = r * T.levyMeasure B := by
      rw [Measure.nnvolume_prod_Ioc, add_tsub_cancel_left]
    rw [← lintegral_congr_ae hF, ← hΛ, ← hN.lintegral_apply hW]
    exact lintegral_congr_ae (hXN.mono fun ω hω ↦ by simp only [hω])
  have hAF : ∫⁻ ω in A, levyJumpMeasure X ω (Ioc s (s + r) ×ˢ B) ∂P =
      ∫⁻ ω, A.indicator (fun _ ↦ 1) ω * F ω ∂P := by
    rw [lintegral_congr_ae (ae_restrict_of_ae hF), ← lintegral_indicator (𝓕.le s A hA)]
    exact lintegral_congr fun ω ↦ by by_cases h : ω ∈ A <;> simp [h]
  have hincr : Measurable fun ω (u : Ici s) ↦ Y ω u - Y ω s := Measurable.of_eval fun u ↦
    ((Cadlag.measurable_eval _).comp hYm).sub ((Cadlag.measurable_eval _).comp hYm)
  -- `F` is a function of the increments of `Y` after time `s`, which are independent of `𝓕 s`.
  let m : MeasurableSpace Ω := .comap (fun ω (u : Ici s) ↦ Y ω u - Y ω s) inferInstance
  have hm : m ≤ mΩ := hincr.comap_le
  have hindm : Indep (𝓕 s) m P :=
    (hind.comap_congr_left (hXY.mono fun ω hω ↦ funext fun u ↦ by simp only [hω])).symm
  have hZm : Measurable[m] Z := by
    refine (@Cadlag.measurable_iff_eval _ _ _ _ _ _ m _).2 fun u ↦ ?_
    simp only [Z, Cadlag.restart_apply]
    exact (measurable_pi_apply (⟨s + u, mem_Ici.2 le_self_add⟩ : Ici s)).comp
      (comap_measurable fun ω (u : Ici s) ↦ Y ω u - Y ω s)
  have hFm : Measurable[m] F :=
    (Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp
      (Cadlag.measurable_jumpPointMeasure.comp hZm)
  rw [hAF, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (𝓕.le s) hm
    hindm (measurable_const.indicator hA) hFm, lintegral_indicator_const (𝓕.le s A hA), one_mul,
    hmean]

/-- **The compensation formula for predictable functions of the jumps.** Let `X` be a Lévy process
whose law at time `1` has the triplet `T`, with Lévy measure `ν`, and let `𝓕` be a filtration such
that, for every `s`, the increments `X u - X s`, `u ≥ s`, are independent of `𝓕 s`. For every
`H ≥ 0` measurable for the product of the predictable σ-algebra of `𝓕` with the Borel sets of `ℝ`,
the mean of the sum of `H((s, ω), X s ω - X (s-) ω)` over the jump times `s` of `X` is
`E ∫ ds ∫ ν(dr) H((s, ω), r)`. Both sides may be infinite, and only almost all paths need to be
càdlàg. -/
theorem lintegral_lintegral_levyJumpMeasure {X : ℝ≥0 → Ω → ℝ} (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {𝓕 : Filtration ℝ≥0 mΩ}
    (hind : ∀ s : ℝ≥0,
      Indep (.comap (fun ω (u : Ici s) ↦ X u ω - X s ω) inferInstance) (𝓕 s) P)
    {H : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞} (hH : Measurable[𝓕.predictable.prod inferInstance] H) :
    ∫⁻ ω, ∫⁻ p, H ((p.1, ω), p.2) ∂levyJumpMeasure X ω ∂P =
      ∫⁻ ω, ∫⁻ s, ∫⁻ r, H ((s, ω), r) ∂T.levyMeasure ∂nnvolume ∂P := by
  have := hX.isProbabilityMeasure
  obtain ⟨N, hN, hXN⟩ := hX.exists_isPoissonRandomMeasure_ae_eq_levyJumpMeasure hT
  exact AEMeasurable.lintegral_lintegral_eq_of_forall_Ioc_prod
    (hN.measurable.aemeasurable.congr hXN.symm)
    (.of_forall (levyJumpMeasure_singleton_zero_prod_univ X))
    (fun s t hst A B hA hB _ ↦ by
      simpa only [add_tsub_cancel_of_le hst] using
        hX.setLIntegral_levyJumpMeasure_window hT (hind s) hA (t - s) hB) hH

/-- **The compensation formula for the jumps of a Lévy process.** Let the random càdlàg path `X` be
a Lévy process whose law at time `1` has the triplet `T`, with Lévy measure `ν`. For every
measurable `G ≥ 0` of a time, a path and a jump, the mean of the sum of
`G s (stopBefore s X) (X s - X (s-))` over the jump times `s` of `X` is
`E ∫ ds ∫ ν(dr) G s (stopBefore s X) r`. Both sides may be infinite. -/
theorem lintegral_jumpPointMeasure_stopBefore {X : Ω → Cadlag ℝ}
    (hX : IsLevyProcess (fun t ω ↦ X ω t) P) (hT : HasLevyTriplet (P.map fun ω ↦ X ω 1) T)
    {G : ℝ≥0 → Cadlag ℝ → ℝ → ℝ≥0∞}
    (hG : Measurable fun p : ℝ≥0 × Cadlag ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) :
    ∫⁻ ω, ∫⁻ p, G p.1 (Cadlag.stopBefore p.1 (X ω)) p.2 ∂(X ω).jumpPointMeasure ∂P =
      ∫⁻ ω, ∫⁻ s, ∫⁻ r, G s (Cadlag.stopBefore s (X ω)) r ∂T.levyMeasure ∂nnvolume ∂P := by
  have := hX.isProbabilityMeasure
  -- Use the filtration generated by `X`.
  let 𝓕 := Filtration.naturalOfMeasurable (fun t ω ↦ X ω t) hX.measurable
  have hadapted : Adapted 𝓕 fun t ω ↦ X ω t :=
    (Filtration.naturalOfMeasurable_le_iff _ hX.measurable _).1 le_rfl
  have h := hX.lintegral_lintegral_levyJumpMeasure hT (𝓕 := 𝓕)
    (hadapted.indep_comap_sub_Ici fun _ _ ↦
      hX.hasIndepIncrements.indep_comap_sub_naturalOfMeasurable hX.measurable hX.ae_eval_zero)
    (H := fun q ↦ G q.1.1 (Cadlag.stopBefore q.1.1 (X q.1.2)) q.2)
    (hG.comp ((𝓕.measurable_fst_predictable.comp measurable_fst).prodMk
      ((hadapted.measurable_stopBefore_predictable.comp measurable_fst).prodMk measurable_snd)))
  simpa only [levyJumpMeasure_def, Cadlag.ofFun_coe] using h

/-- **The compensation formula for the jumps of a Lévy process, as a sum over all times.** If `G`
vanishes on the jump `0`, then in `lintegral_jumpPointMeasure_stopBefore` the sum over the jump
times of `X` is the sum over all times `s`, since the other times contribute `0`. -/
theorem lintegral_tsum_stopBefore {X : Ω → Cadlag ℝ}
    (hX : IsLevyProcess (fun t ω ↦ X ω t) P) (hT : HasLevyTriplet (P.map fun ω ↦ X ω 1) T)
    {G : ℝ≥0 → Cadlag ℝ → ℝ → ℝ≥0∞}
    (hG : Measurable fun p : ℝ≥0 × Cadlag ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
    (hG0 : ∀ s x, G s x 0 = 0) :
    ∫⁻ ω, ∑' s : ℝ≥0, G s (Cadlag.stopBefore s (X ω)) (X ω s - leftLim (X ω) s) ∂P =
      ∫⁻ ω, ∫⁻ s, ∫⁻ r, G s (Cadlag.stopBefore s (X ω)) r ∂T.levyMeasure ∂nnvolume ∂P := by
  rw [← hX.lintegral_jumpPointMeasure_stopBefore hT hG]
  refine lintegral_congr fun ω ↦ (Cadlag.lintegral_jumpPointMeasure (X ω)
    (f := fun p ↦ G p.1 (Cadlag.stopBefore p.1 (X ω)) p.2) ?_ fun s ↦ hG0 s _).symm
  have hs : Measurable fun s : ℝ≥0 ↦ Cadlag.stopBefore (s : ℝ≥0∞) (X ω) :=
    Cadlag.measurable_stopBefore₂.comp (measurable_coe_nnreal_ennreal.prodMk measurable_const)
  exact hG.comp (measurable_fst.prodMk ((hs.comp measurable_fst).prodMk measurable_snd))

end IsLevyProcess

end TauCeti
