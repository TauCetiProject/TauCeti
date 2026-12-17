/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz

/-!
# Fatou's inequality for weak Lorentz norms

Uniform weak `Lᵖ` bounds pass to an almost everywhere lower limit of extended nonnegative
functions. In particular, if a maximal function is dominated by the lower limit of maximal
truncations, their uniform weak bound also bounds the full maximal function.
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
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  have hf (n : ℕ) : AEStronglyMeasurable (f n) μ :=
    aestronglyMeasurable_of_eLorentzNorm_ne_top ((hbound n).trans_lt hC.lt_top).ne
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
    _ ≤ C ^ r := iSup_le fun n ↦ by
      have h := (le_iSup (fun c : ℝ≥0∞ ↦ c * μ {x | c < ‖f n x‖ₑ} ^ r⁻¹)
        (ENNReal.ofReal t)).trans (by
          simpa only [eLorentzNorm_top_eq_iSup_mul_measure_rpow (hf n)
            (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top,
            ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le] using hbound n)
      have hp := ENNReal.rpow_le_rpow h hr.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ hr.ne', ENNReal.rpow_one] at hp
      exact (mul_le_mul_right (measure_mono (Set.iInter₂_subset n le_rfl)) _).trans hp

end TauCeti
