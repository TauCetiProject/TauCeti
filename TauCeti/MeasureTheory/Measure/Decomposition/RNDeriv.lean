/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Radon–Nikodym derivatives: real conversion, square roots and bounds

For a σ-finite measure `μ`, embedding the real-valued Radon–Nikodym derivative
`(μ.rnDeriv ν ·).toReal` back into `ℝ≥0∞` recovers `μ.rnDeriv ν` `ν`-almost everywhere
(`MeasureTheory.Measure.ofReal_toReal_rnDeriv`).

The square root `√(dμ/dν)` of the density of a finite measure `μ` is square-integrable with
respect to any reference measure `ν`
(`MeasureTheory.Measure.memLp_two_sqrt_toReal_rnDeriv`), since its square integrates to at most
the mass of `μ`. Square roots of densities are the objects compared in `L²(ν)` by the Hellinger
distance.

For finite `μ` and `ν` and any reference measure `κ`, the geometric mean `√(dμ/dκ · dν/dκ)` of
the two densities is integrable, being dominated by their arithmetic mean, and so is the squared
difference `(√(dμ/dκ) - √(dν/dκ))²` of their square roots.

A measure dominated by a multiple of a σ-finite measure, `μ ≤ c • ν`, has density at most `c`:
`dμ/dν ≤ c` holds `ν`-almost everywhere. For `c = ENNReal.ofReal M` this gives a measurable
real density `f` with `0 ≤ f ≤ M` everywhere and `μ = f ν`.

## Main results

* `MeasureTheory.Measure.ofReal_toReal_rnDeriv`: `ENNReal.ofReal ∘ (μ.rnDeriv ν ·).toReal`
  agrees `ν`-almost everywhere with `μ.rnDeriv ν` for σ-finite `μ`.
* `MeasureTheory.Measure.memLp_two_sqrt_toReal_rnDeriv`: `√(dμ/dν) ∈ L²(ν)` for finite `μ`.
* `MeasureTheory.Measure.integrable_sqrt_toReal_rnDeriv_mul`: `√(dμ/dκ · dν/dκ)` is
  `κ`-integrable for finite `μ` and `ν`.
* `MeasureTheory.Measure.integrable_sq_sqrt_toReal_rnDeriv_sub`: `(√(dμ/dκ) - √(dν/dκ))²` is
  `κ`-integrable for finite `μ` and `ν`.
* `MeasureTheory.Measure.rnDeriv_le_of_le_smul`: `dμ/dν ≤ c` almost everywhere if `μ ≤ c • ν`.
* `MeasureTheory.Measure.exists_eq_withDensity_of_le_smul`: `μ ≤ M • ν` is `f ν` for a measurable
  `f` with values in `[0, M]`.
* `MeasureTheory.Measure.absolutelyContinuous_iff_ae_rnDeriv_eq_zero_imp`,
  `MeasureTheory.Measure.mutuallySingular_iff_ae_rnDeriv_eq_zero_or`: for `μ` and `ν` dominated by
  `ξ`, absolute continuity `μ ≪ ν` and mutual singularity `μ ⟂ₘ ν` read off the densities
  `dμ/dξ` and `dν/dξ`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- For a σ-finite measure `μ`, embedding the real-valued Radon–Nikodym derivative
`(μ.rnDeriv ν ·).toReal` back into `ℝ≥0∞` recovers `μ.rnDeriv ν` `ν`-almost everywhere. -/
theorem ofReal_toReal_rnDeriv (μ ν : Measure α) [SigmaFinite μ] :
    (fun x ↦ ENNReal.ofReal (μ.rnDeriv ν x).toReal) =ᵐ[ν] μ.rnDeriv ν :=
  (μ.rnDeriv_lt_top ν).mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne

/-- The square root `√(dμ/dν)` of the density of a finite measure `μ` is square-integrable,
whatever the reference measure `ν`: its square integrates to at most the mass of `μ`. -/
theorem memLp_two_sqrt_toReal_rnDeriv (μ ν : Measure α) [IsFiniteMeasure μ] :
    MemLp (fun x ↦ √(μ.rnDeriv ν x).toReal) 2 ν := by
  refine (memLp_two_iff_integrable_sq
    (μ.measurable_rnDeriv _).ennreal_toReal.sqrt.aestronglyMeasurable).mpr ?_
  simpa only [Real.sq_sqrt ENNReal.toReal_nonneg] using integrable_toReal_rnDeriv

/-- The geometric mean `√(dμ/dκ · dν/dκ)` of the densities of finite measures `μ` and `ν` is
integrable, whatever the reference measure `κ`. -/
theorem integrable_sqrt_toReal_rnDeriv_mul (μ ν κ : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Integrable (fun x ↦ √((μ.rnDeriv κ x).toReal * (ν.rnDeriv κ x).toReal)) κ := by
  have hpq : Integrable (fun x ↦ ((μ.rnDeriv κ x).toReal + (ν.rnDeriv κ x).toReal) / 2) κ :=
    (integrable_toReal_rnDeriv.add integrable_toReal_rnDeriv).div_const 2
  refine hpq.mono ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((μ.measurable_rnDeriv κ).ennreal_toReal.mul
      (ν.measurable_rnDeriv κ).ennreal_toReal).sqrt.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact Real.sqrt_mul_le_half_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- The squared difference `(√(dμ/dκ) - √(dν/dκ))²` of the square roots of the densities of
finite measures `μ` and `ν` is integrable, whatever the reference measure `κ`. -/
theorem integrable_sq_sqrt_toReal_rnDeriv_sub (μ ν κ : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Integrable (fun x ↦ (√(μ.rnDeriv κ x).toReal - √(ν.rnDeriv κ x).toReal) ^ 2) κ := by
  simp only [Real.sq_sqrt_sub_sqrt ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact (integrable_toReal_rnDeriv.add integrable_toReal_rnDeriv).sub
    ((integrable_sqrt_toReal_rnDeriv_mul μ ν κ).const_mul 2)

/-- If `μ ≤ c • ν` for a σ-finite `ν`, the Radon–Nikodym derivative `dμ/dν` is at most `c`
`ν`-almost everywhere. This generalises `MeasureTheory.Measure.rnDeriv_le_one_of_le` (the case
`c = 1`), whose proof it follows. -/
theorem rnDeriv_le_of_le_smul {μ ν : Measure α} [SigmaFinite ν] {c : ℝ≥0∞} (h : μ ≤ c • ν) :
    μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ c := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) fun s _ _ ↦ ?_
  rw [setLIntegral_const, ← smul_eq_mul, ← smul_apply]
  exact (setLIntegral_rnDeriv_le s).trans (h s)

/-- A measure with `μ ≤ M • ν`, for a σ-finite `ν` and `0 ≤ M`, is `f ν` for a measurable density
`f` with `0 ≤ f ≤ M` everywhere. -/
theorem exists_eq_withDensity_of_le_smul {μ ν : Measure α} [SigmaFinite ν] {M : ℝ} (hM : 0 ≤ M)
    (h : μ ≤ ENNReal.ofReal M • ν) :
    ∃ f : α → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ M) ∧
      μ = ν.withDensity fun x ↦ ENNReal.ofReal (f x) := by
  have : SigmaFinite μ := sigmaFinite_of_le (M.toNNReal • ν) h
  refine ⟨fun x ↦ min (μ.rnDeriv ν x).toReal M,
    (μ.measurable_rnDeriv ν).ennreal_toReal.min measurable_const,
    fun x ↦ le_min ENNReal.toReal_nonneg hM, fun x ↦ min_le_right _ _, ?_⟩
  conv_lhs => rw [← withDensity_rnDeriv_eq μ ν (absolutelyContinuous_of_le_smul h)]
  refine withDensity_congr_ae ?_
  filter_upwards [rnDeriv_le_of_le_smul h] with x hx
  rw [min_eq_left (ENNReal.toReal_le_of_le_ofReal hM hx),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx)]

section Dominated

variable {μ ν ξ : Measure α}

/-- For `μ` and `ν` absolutely continuous with respect to `ξ`, `μ ≪ ν` exactly when the density
`dν/dξ` is nonzero `μ`-almost everywhere. -/
theorem absolutelyContinuous_iff_ae_rnDeriv_ne_zero [ν.HaveLebesgueDecomposition ξ] (hμ : μ ≪ ξ)
    (hν : ν ≪ ξ) : μ ≪ ν ↔ ∀ᵐ x ∂μ, ν.rnDeriv ξ x ≠ 0 := by
  refine ⟨fun h ↦ h.ae_le ((rnDeriv_pos hν).mono fun _ hx ↦ hx.ne'), fun h s hs ↦ ?_⟩
  rw [← withDensity_rnDeriv_eq ν ξ hν, withDensity_apply_eq_zero (ν.measurable_rnDeriv ξ)] at hs
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (hμ hs) (ae_iff.mp h))
  by_cases hx0 : ν.rnDeriv ξ x = 0
  · exact Or.inr (by simpa using hx0)
  · exact Or.inl ⟨hx0, hx⟩

/-- For `μ` and `ν` absolutely continuous with respect to `ξ`, `μ ≪ ν` exactly when, `ξ`-almost
everywhere, the density `dμ/dξ` vanishes wherever `dν/dξ` does. -/
theorem absolutelyContinuous_iff_ae_rnDeriv_eq_zero_imp [μ.HaveLebesgueDecomposition ξ]
    [ν.HaveLebesgueDecomposition ξ] (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    μ ≪ ν ↔ ∀ᵐ x ∂ξ, ν.rnDeriv ξ x = 0 → μ.rnDeriv ξ x = 0 := by
  refine ⟨ae_rnDeriv_eq_zero_imp, fun h ↦ ?_⟩
  rw [absolutelyContinuous_iff_ae_rnDeriv_ne_zero hμ hν]
  have h' := ae_withDensity_iff (μ := ξ) (p := fun x ↦ ν.rnDeriv ξ x ≠ 0)
    (μ.measurable_rnDeriv ξ)
  rw [withDensity_rnDeriv_eq μ ξ hμ] at h'
  exact h'.mpr (h.mono fun _ ↦ not_imp_not.mpr)

/-- For `μ` and `ν` absolutely continuous with respect to `ξ`, `μ ⟂ₘ ν` exactly when,
`ξ`-almost everywhere, one of the densities `dμ/dξ` and `dν/dξ` vanishes. -/
theorem mutuallySingular_iff_ae_rnDeriv_eq_zero_or [μ.HaveLebesgueDecomposition ξ]
    [ν.HaveLebesgueDecomposition ξ] (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    μ ⟂ₘ ν ↔ ∀ᵐ x ∂ξ, μ.rnDeriv ξ x = 0 ∨ ν.rnDeriv ξ x = 0 := by
  -- A measure `ρ ≪ ξ` vanishes on `s` iff `ξ` does on the part of `s` where `dρ/dξ ≠ 0`.
  have hzero (ρ : Measure α) [ρ.HaveLebesgueDecomposition ξ] (hρ : ρ ≪ ξ) (s : Set α) :
      ρ s = 0 ↔ ξ ({x | ρ.rnDeriv ξ x ≠ 0} ∩ s) = 0 := by
    rw [← withDensity_apply_eq_zero (ρ.measurable_rnDeriv _), withDensity_rnDeriv_eq ρ ξ hρ]
  constructor
  · rintro ⟨s, -, hμs, hνs⟩
    rw [hzero μ hμ] at hμs
    rw [hzero ν hν] at hνs
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (measure_union_null hμs hνs))
    simp only [mem_ofPred_eq, not_or] at hx
    by_cases hxs : x ∈ s
    · exact Or.inl ⟨hx.1, hxs⟩
    · exact Or.inr ⟨hx.2, hxs⟩
  · intro h
    refine ⟨{x | μ.rnDeriv ξ x = 0},
      measurableSet_eq_fun (μ.measurable_rnDeriv _) measurable_const, ?_, ?_⟩
    · rw [hzero μ hμ]
      convert measure_empty (μ := ξ)
      ext x
      simp
    · rw [hzero ν hν]
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp h)
      simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff] at hx ⊢
      tauto

end Dominated

end MeasureTheory.Measure
