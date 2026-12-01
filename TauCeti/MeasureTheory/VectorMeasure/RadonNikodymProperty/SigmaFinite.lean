/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.VectorMeasure.Operations
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# The Radon–Nikodým property with respect to arbitrary measures

The Radon–Nikodým property of a real normed space `X` with respect to a measure `μ`
(`TauCeti.HasRNPWith X μ`) depends only on the intrinsic property of `X` when `μ` is σ-finite. For
an arbitrary measure it also depends on `μ` itself. This file separates the two contributions.

The densities of vector measures are integrable, and an integrable function vanishes almost
everywhere off a measurable set on which `μ` is σ-finite. So if `X` is nonzero and has the
property with respect to `μ`, every finite measure `ν ≪ μ` is *carried by a σ-finite set* of `μ`:
there is a measurable set `s` with `μ.restrict s` σ-finite and `ν sᶜ = 0`
(`TauCeti.HasRNPWith.exists_sigmaFinite_restrict`); apply the property to the vector measure
`A ↦ ν(A) • x` for some `x ≠ 0`. Conversely, a vector measure whose variation is carried by such
a set `s` has a density as soon as it has one with respect to `μ.restrict s`. Hence, for nonzero
`X`, the property with respect to `μ` is the conjunction of the scalar property, which is exactly
the carrying condition (`TauCeti.hasRNPWith_rclike_iff`), and the property with respect to every
σ-finite restriction of `μ` (`TauCeti.hasRNPWith_iff_real_and_forall_sigmaFinite_restrict`).

For an s-finite measure the carrying condition applied to the equivalent finite measure
`μ.toFinite` forces σ-finiteness: a nonzero space has the Radon–Nikodým property with respect to
an s-finite measure only if the measure is σ-finite (`TauCeti.HasRNPWith.sigmaFinite`). For
instance no nonzero space, not even `ℝ`, has it with respect to the s-finite measure `∞ • δₐ`
(`TauCeti.not_hasRNPWith_top_smul_dirac`), although the scalars have the intrinsic property
(`TauCeti.hasRNP_rclike`). Thus the intrinsic property does not give the property with respect to
arbitrary positive measures.

## Main results

* `TauCeti.HasRNPWith.exists_sigmaFinite_restrict`: for nonzero `X`, every finite measure
  `ν ≪ μ` is carried by a measurable set on which `μ` is σ-finite.
* `TauCeti.HasRNPWith.of_forall_sigmaFinite_restrict`: conversely, if every finite `ν ≪ μ` is so
  carried, the property with respect to every σ-finite restriction of `μ` gives the property with
  respect to `μ`.
* `TauCeti.hasRNPWith_iff_real_and_forall_sigmaFinite_restrict`: for nonzero `X`, the property
  with respect to `μ` is the real property with respect to `μ` together with the property with
  respect to every σ-finite restriction of `μ`.
* `TauCeti.hasRNPWith_rclike_iff`: the real and complex scalars have the property with respect to
  `μ` exactly when every finite measure `ν ≪ μ` is carried by a σ-finite set of `μ`.
* `TauCeti.HasRNPWith.sigmaFinite` and `TauCeti.hasRNPWith_rclike_iff_sigmaFinite`: for s-finite
  `μ`, the property of a nonzero space forces σ-finiteness, and for the scalars it is
  σ-finiteness.
* `TauCeti.not_hasRNPWith_top_smul_dirac`: no nonzero space has the property with respect to
  `∞ • δₐ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Definition 1.3.9 and Theorem 1.3.26.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Measure S}

/-- A vector measure of finite variation whose variation is absolutely continuous with respect to
the restriction of `μ` to a measurable set `s` has a `μ`-integrable density as soon as `X` has the
Radon–Nikodým property with respect to `μ.restrict s`. -/
theorem HasRNPWith.exists_density_of_restrict {s : Set S} (hs : MeasurableSet s)
    (h : HasRNPWith X (μ.restrict s)) (m : VectorMeasure S X) [IsFiniteMeasure m.variation]
    (hac : m.variation ≪ μ.restrict s) :
    ∃ f : S → X, Integrable f μ ∧ m = μ.withDensityᵥ f := by
  obtain ⟨f, hf, rfl⟩ := h.exists_density m hac
  have hfs : Integrable (s.indicator f) μ := (integrable_indicator_iff hs).2 hf
  refine ⟨s.indicator f, hfs, ?_⟩
  ext A hA
  rw [withDensityᵥ_apply hf hA, withDensityᵥ_apply hfs hA, setIntegral_indicator hs,
    Measure.restrict_restrict hA]

/-- If a nonzero real normed space has the Radon–Nikodým property with respect to `μ`, then every
finite measure `ν ≪ μ` is carried by a measurable set on which `μ` is σ-finite. -/
theorem HasRNPWith.exists_sigmaFinite_restrict [Nontrivial X] (h : HasRNPWith X μ)
    (ν : Measure S) [IsFiniteMeasure ν] (hνμ : ν ≪ μ) :
    ∃ s, MeasurableSet s ∧ SigmaFinite (μ.restrict s) ∧ ν sᶜ = 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  -- The vector measure `A ↦ ν(A) • x` has finite variation, absolutely continuous with respect
  -- to `μ`, so it has an integrable density `f`.
  set m := VectorMeasure.mapRangeL (ContinuousLinearMap.toSpanSingleton ℝ x) ν.toSignedMeasure
  have : IsFiniteMeasure m.variation := isFiniteMeasure_of_le _ <| by
    simpa only [Measure.variation_toSignedMeasure] using
      VectorMeasure.variation_mapRangeL_le (ContinuousLinearMap.toSpanSingleton ℝ x)
        ν.toSignedMeasure
  have hac : m.variation ≪ μ := by
    refine (VectorMeasure.variation_mapRangeL_absolutelyContinuous _ _).trans ?_
    rwa [Measure.variation_toSignedMeasure]
  obtain ⟨f, hf, hmf⟩ := h.exists_density m hac
  -- The density vanishes almost everywhere off a set on which `μ` is σ-finite, so `ν` vanishes
  -- there too.
  have hfin := hf.aefinStronglyMeasurable
  have hc := hfin.measurableSet.compl
  refine ⟨hfin.sigmaFiniteSet, hfin.measurableSet, hfin.sigmaFinite_restrict, ?_⟩
  have h0 : m hfin.sigmaFiniteSetᶜ = 0 := by
    rw [hmf, withDensityᵥ_apply hf hc, integral_congr_ae hfin.ae_eq_zero_compl]
    exact integral_zero _ _
  rw [VectorMeasure.mapRangeL_apply, Measure.toSignedMeasure_apply_measurable hc,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_zero, measureReal_eq_zero_iff] at h0
  exact h0.resolve_right hx

/-- If every finite measure `ν ≪ μ` is carried by a measurable set on which `μ` is σ-finite, then
the Radon–Nikodým property with respect to every σ-finite restriction of `μ` gives the property
with respect to `μ`. -/
theorem HasRNPWith.of_forall_sigmaFinite_restrict
    (hcarr : ∀ ν : Measure S, IsFiniteMeasure ν → ν ≪ μ →
      ∃ s, MeasurableSet s ∧ SigmaFinite (μ.restrict s) ∧ ν sᶜ = 0)
    (h : ∀ s, MeasurableSet s → SigmaFinite (μ.restrict s) → HasRNPWith X (μ.restrict s)) :
    HasRNPWith X μ := by
  refine hasRNPWith_def.2 fun m _ hac => ?_
  obtain ⟨s, hs, hσ, hms⟩ := hcarr m.variation inferInstance hac
  -- The variation is carried by `s`, so it is absolutely continuous with respect to `μ.restrict s`.
  refine (h s hs hσ).exists_density_of_restrict hs m ?_
  rw [← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hms)]
  exact hac.restrict s

/-- **The Radon–Nikodým property with respect to an arbitrary measure.** A nonzero real normed
space has the Radon–Nikodým property with respect to `μ` exactly when `ℝ` has it, a condition on
`μ` alone, and the space has it with respect to every σ-finite restriction of `μ`. -/
theorem hasRNPWith_iff_real_and_forall_sigmaFinite_restrict [Nontrivial X] :
    HasRNPWith X μ ↔ HasRNPWith ℝ μ ∧
      ∀ s, MeasurableSet s → SigmaFinite (μ.restrict s) → HasRNPWith X (μ.restrict s) :=
  ⟨fun h => ⟨.of_forall_sigmaFinite_restrict (fun ν _ hνμ => h.exists_sigmaFinite_restrict ν hνμ)
      fun _ _ _ => hasRNPWith_rclike ℝ _, fun _ hs _ => h.restrict hs⟩,
    fun h => HasRNPWith.of_forall_sigmaFinite_restrict
      (fun ν _ hνμ => h.1.exists_sigmaFinite_restrict ν hνμ) h.2⟩

/-- A nonzero real normed space has the Radon–Nikodým property with respect to an s-finite measure
only if the measure is σ-finite. -/
theorem HasRNPWith.sigmaFinite [Nontrivial X] [SFinite μ] (h : HasRNPWith X μ) :
    SigmaFinite μ := by
  obtain ⟨s, -, hσ, hs⟩ :=
    h.exists_sigmaFinite_restrict μ.toFinite (toFinite_absolutelyContinuous μ)
  rwa [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (absolutelyContinuous_toFinite μ hs))]
    at hσ

/-- No nonzero real normed space has the Radon–Nikodým property with respect to the s-finite
measure `∞ • δₐ`, which gives infinite mass to every measurable set containing `a`. For `X = ℝ`
this happens although `ℝ` has the Radon–Nikodým property (`TauCeti.hasRNP_rclike`). -/
theorem not_hasRNPWith_top_smul_dirac [Nontrivial X] (a : S) :
    ¬HasRNPWith X ((∞ : ℝ≥0∞) • Measure.dirac a) := by
  intro h
  have := h.sigmaFinite
  set ρ := (∞ : ℝ≥0∞) • Measure.dirac a
  -- The spanning set containing `a` would have finite measure, but its measure is `∞`.
  have hn := measure_spanningSets_lt_top ρ (spanningSetsIndex ρ a)
  rw [smul_apply, Measure.dirac_apply' a (measurableSet_spanningSets ρ _),
    indicator_of_mem (mem_spanningSetsIndex ρ a), Pi.one_apply, smul_eq_mul, mul_one] at hn
  exact lt_irrefl _ hn

section RCLike

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The real and complex scalars have the Radon–Nikodým property with respect to `μ` exactly when
every finite measure `ν ≪ μ` is carried by a measurable set on which `μ` is σ-finite. -/
theorem hasRNPWith_rclike_iff :
    HasRNPWith 𝕜 μ ↔ ∀ ν : Measure S, IsFiniteMeasure ν → ν ≪ μ →
      ∃ s, MeasurableSet s ∧ SigmaFinite (μ.restrict s) ∧ ν sᶜ = 0 :=
  ⟨fun h ν _ hνμ => h.exists_sigmaFinite_restrict ν hνμ, fun hcarr =>
    HasRNPWith.of_forall_sigmaFinite_restrict hcarr fun _ _ _ => hasRNPWith_rclike 𝕜 _⟩

/-- The real and complex scalars have the Radon–Nikodým property with respect to an s-finite
measure exactly when the measure is σ-finite. -/
theorem hasRNPWith_rclike_iff_sigmaFinite [SFinite μ] :
    HasRNPWith 𝕜 μ ↔ SigmaFinite μ :=
  ⟨fun h => h.sigmaFinite, fun _ => hasRNPWith_rclike 𝕜 μ⟩

end RCLike

end TauCeti
