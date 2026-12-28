/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Order.Filter.AtTopBot.CompleteLattice

/-!
# Fatou's inequality and monotone convergence for Lorentz norms

Uniform weak `Lᵖ` bounds pass to an almost everywhere lower limit of extended nonnegative
functions. In particular, if a maximal function is dominated by the lower limit of maximal
truncations, their uniform weak bound also bounds the full maximal function.

At all exponents, the Lorentz gauge of the supremum of an increasing sequence of extended
nonnegative functions is the supremum of their gauges, and the gauge of a maximal function
`⨆ t, f t` is the supremum of the gauges of its running suprema `⨆ t ≤ T, f t`.

## Main declarations

* `TauCeti.eLorentzNorm_top_le_of_ae_le_liminf`: Fatou's inequality for weak norms.
* `TauCeti.eLorentzNorm_iSup_eq_iSup_eLorentzNorm`,
  `TauCeti.eLorentzNorm_iSup_eq_iSup_eLorentzNorm_biSup_le`: monotone convergence for increasing
  sequences and for running suprema.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- **Fatou's inequality for uniformly bounded weak norms.** If `F` is almost everywhere
dominated by the lower limit of a sequence `f n`, and each `f n` has weak `Lᵖ` norm at most `C`,
then so does `F`. The functions may take the value infinity. -/
theorem eLorentzNorm_top_le_of_ae_le_liminf {f : ℕ → α → ℝ≥0∞} {F : α → ℝ≥0∞}
    {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞} (hF : AEMeasurable F μ)
    (hlim : ∀ᵐ x ∂μ, F x ≤ liminf (fun n ↦ f n x) atTop)
    (hbound : ∀ n, eLorentzNorm (f n) (ENNReal.ofReal r) ∞ μ ≤ C) :
    eLorentzNorm F (ENNReal.ofReal r) ∞ μ ≤ C := by
  apply (ENNReal.rpow_le_rpow_iff hr).1
  apply eLorentzNorm_top_rpow_le_of_rpow_mul_measure_le hr hF.aestronglyMeasurable
  intro t _
  -- A strict superlevel of the lower limit is covered by the increasing eventual superlevels.
  let A : ℕ → Set α := fun n ↦ ⋂ k ≥ n, {x | ENNReal.ofReal t < f k x}
  have hA : Monotone A := fun _ _ h ↦ Set.iInter₂_mono' fun k hk ↦ ⟨k, h.trans hk, le_rfl⟩
  have hsub : {x | ENNReal.ofReal t < F x} ≤ᵐ[μ] ⋃ n, A n := by
    filter_upwards [hlim] with x hx hxt
    obtain ⟨n, hn⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf (hxt.trans_le hx))
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iInter₂.2 hn⟩
  calc ENNReal.ofReal t ^ r * μ {x | ENNReal.ofReal t < ‖F x‖ₑ}
      ≤ ENNReal.ofReal t ^ r * μ (⋃ n, A n) := by
        simpa only [eNorm_eq_self] using mul_le_mul_right (measure_mono_ae hsub) _
    _ = ⨆ n, ENNReal.ofReal t ^ r * μ (A n) := by
        rw [hA.measure_iUnion, ENNReal.mul_iSup]
    _ ≤ C ^ r := iSup_le fun n ↦
      (mul_le_mul_right (measure_mono (Set.iInter₂_subset n le_rfl)) _).trans
        ((rpow_mul_measure_le_eLorentzNorm_top_rpow hr t).trans
          (ENNReal.rpow_le_rpow (hbound n) hr.le))

/-- **Monotone convergence for the Lorentz gauge.** The gauge `‖·‖_{p, q}` of the pointwise supremum
of an almost everywhere increasing sequence of almost everywhere measurable functions with values
in `[0, ∞]` is the supremum of their gauges. -/
theorem eLorentzNorm_iSup_eq_iSup_eLorentzNorm {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, AEMeasurable (f n) μ) (hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x) {p q : ℝ≥0∞} :
    eLorentzNorm (fun x ↦ ⨆ n, f n x) p q μ = ⨆ n, eLorentzNorm (f n) p q μ := by
  have hsup : AEStronglyMeasurable (fun x ↦ ⨆ n, f n x) μ :=
    (AEMeasurable.iSup hf).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp
  · simp [hsup, (hf _).aestronglyMeasurable]
  have hle {m n : ℕ} (hmn : m ≤ n) : f m ≤ᵐ[μ] f n := hmono.mono fun _ hx ↦ hx hmn
  have hdir : Directed (fun g h ↦ g ≤ᵐ[μ] h) f := fun m n ↦
    ⟨max m n, hle (le_max_left m n), hle (le_max_right m n)⟩
  simp only [eLorentzNorm_eq_eLpNorm hsup hp,
    eLorentzNorm_eq_eLpNorm (hf _).aestronglyMeasurable hp, eNorm_eq_self,
    μ.decreasingRearrangement_iSup_of_ae_directed hdir, ENNReal.mul_iSup]
  exact eLpNorm_iSup_eq_iSup_eLpNorm
    (fun n ↦ (μ.measurable_rpow_mul_decreasingRearrangement _ _).aemeasurable)
    (ae_of_all _ fun t _ _ hmn ↦
      mul_le_mul_right (μ.decreasingRearrangement_mono_ae (hle hmn) t) _)

/-- **Monotone convergence for the Lorentz gauge of a running supremum.** For a family of functions
with values in `[0, ∞]` indexed by a directed order whose filter `atTop` is countably generated, and
whose running suprema `⨆ t ≤ T, f t` are almost everywhere measurable, the gauge `‖·‖_{p, q}` of the
supremum over all indices is the supremum over `T` of the gauges of the running suprema. The index
need not be countable. -/
theorem eLorentzNorm_iSup_eq_iSup_eLorentzNorm_biSup_le {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] [(atTop : Filter ι).IsCountablyGenerated] {f : ι → α → ℝ≥0∞}
    (hf : ∀ T, AEMeasurable (fun x ↦ ⨆ t ≤ T, f t x) μ) {p q : ℝ≥0∞} :
    eLorentzNorm (fun x ↦ ⨆ t, f t x) p q μ = ⨆ T, eLorentzNorm (fun x ↦ ⨆ t ≤ T, f t x) p q μ := by
  cases isEmpty_or_nonempty ι
  · simp only [iSup_of_empty, bot_eq_zero]
    exact eLorentzNorm_zero
  have h := map_iSup_eq_iSup_map_biSup_le (f := f) (Φ := fun g ↦ eLorentzNorm g p q μ)
    fun u hu ↦ by
      simpa only [← iSup_apply] using eLorentzNorm_iSup_eq_iSup_eLorentzNorm (fun n ↦ hf (u n))
        (ae_of_all _ fun x _ _ hmn ↦ biSup_mono fun _ ht ↦ ht.trans (hu hmn))
  simpa only [← iSup_apply] using h

end TauCeti
