/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Lower semicontinuity of relative entropy along density and total variation convergence

For a finite reference measure `ρ`, relative entropy is lower semicontinuous along sequences of
measures whose Radon–Nikodym densities with respect to `ρ` converge `ρ`-almost everywhere: the
measure with the limit density has relative entropy at most the `liminf` of the entropies. The
proof is Fatou's lemma applied to the entropy integrand `InformationTheory.klFun` of the
densities.

It is also lower semicontinuous for the total variation distance, on an arbitrary measurable space,
because `klDiv μ ρ` is the supremum over bounded measurable functions `f` of
`∫ f dμ - ∫ (exp f - 1) dρ`, and each of these is continuous in `μ` for the total variation distance
(`TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one`).

## Main results

* `TauCeti.klDiv_withDensity_le_liminf`: if the densities of measures `p n` converge
  `ρ`-almost everywhere to `g`, then `klDiv (ρ.withDensity g) ρ` is at most
  `liminf (klDiv (p n) ρ)`.
* `Filter.Tendsto.klDiv_le_liminf_of_tvDist`: if `p i` converges to `μ` in total variation, then
  `klDiv μ ρ` is at most `liminf (klDiv (p i) ρ)`.
-/

public section

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal

namespace TauCeti

/-- **Lower semicontinuity of relative entropy along density convergence.** If the densities
`(p n).rnDeriv ρ` of measures `p n` converge `ρ`-almost everywhere to `g`, then the measure with
density `g` has relative entropy at most the `liminf` of the relative entropies `klDiv (p n) ρ`,
by Fatou's lemma. A measure which is not absolutely continuous has infinite entropy. -/
theorem klDiv_withDensity_le_liminf {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {p : ℕ → Measure α} {g : α → ℝ}
    [IsFiniteMeasure ρ] [IsFiniteMeasure (ρ.withDensity fun z ↦ ENNReal.ofReal (g z))]
    [∀ n, IsFiniteMeasure (p n)]
    (hlim : ∀ᵐ z ∂ρ, Tendsto (fun n ↦ ((p n).rnDeriv ρ z).toReal) atTop (𝓝 (g z))) :
    klDiv (ρ.withDensity fun z ↦ ENNReal.ofReal (g z)) ρ ≤
      liminf (fun n ↦ klDiv (p n) ρ) atTop := by
  set F : ℕ → α → ℝ := fun n z ↦ ((p n).rnDeriv ρ z).toReal
  have hg : AEMeasurable g ρ := aemeasurable_of_tendsto_metrizable_ae'
    (fun n ↦ (Measure.measurable_rnDeriv _ _).ennreal_toReal.aemeasurable) hlim
  have hg0 : 0 ≤ᵐ[ρ] g := hlim.mono fun z hz ↦ ge_of_tendsto' hz fun n ↦ ENNReal.toReal_nonneg
  calc klDiv (ρ.withDensity fun z ↦ ENNReal.ofReal (g z)) ρ
      = ∫⁻ z, ENNReal.ofReal (klFun (g z)) ∂ρ := by
        rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.rnDeriv_withDensity₀ ρ hg.ennreal_ofReal, hg0]
          with z hz hz0
        rw [hz, ENNReal.toReal_ofReal hz0]
    _ = ∫⁻ z, liminf (fun n ↦ ENNReal.ofReal (klFun (F n z))) atTop ∂ρ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with z hz
        exact (((ENNReal.continuous_ofReal.comp continuous_klFun).tendsto _).comp
          hz).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ z, ENNReal.ofReal (klFun (F n z)) ∂ρ) atTop :=
        lintegral_liminf_le' fun n ↦ by fun_prop
    _ ≤ liminf (fun n ↦ klDiv (p n) ρ) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
        by_cases h : p n ≪ ρ
        · exact (klDiv_eq_lintegral_klFun_of_ac h).ge
        · simp [klDiv_of_not_ac h]

/-- **Lower semicontinuity of relative entropy in total variation.** If finite measures `p i`
converge in total variation to a finite measure `μ`, then the relative entropy of `μ` with respect
to a finite measure `ρ` is at most the `liminf` of the relative entropies `klDiv (p i) ρ`. -/
theorem _root_.Filter.Tendsto.klDiv_le_liminf_of_tvDist {α ι : Type*} [MeasurableSpace α]
    {l : Filter ι} {p : ι → Measure α} {μ ρ : Measure α} [IsFiniteMeasure ρ] [IsFiniteMeasure μ]
    [∀ i, IsFiniteMeasure (p i)] (h : Tendsto (fun i ↦ tvDist (p i) μ) l (𝓝 0)) :
    klDiv μ ρ ≤ liminf (fun i ↦ klDiv (p i) ρ) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  rw [klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  -- The integral of a bounded function is continuous in total variation.
  have hint : Tendsto (fun i ↦ ∫ x, f x ∂(p i)) l (𝓝 (∫ x, f x ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦
      norm_integral_sub_integral_le_mul_tvDist hf.aestronglyMeasurable hf.aestronglyMeasurable
        (ae_of_all _ hC) (ae_of_all _ hC)) ?_
    simpa using h.const_mul C
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp (hint.sub_const _)).liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun i ↦ ?_)
  rw [klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  exact le_iSup₂_of_le f hf (le_iSup_of_le ⟨C, hC⟩ le_rfl)

end TauCeti
