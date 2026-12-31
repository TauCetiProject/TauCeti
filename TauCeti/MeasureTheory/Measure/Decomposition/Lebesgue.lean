/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.WithDensity.Lattice
import TauCeti.MeasureTheory.Measure.WithDensity.Restrict

/-!
# The Radon–Nikodym derivative on null sets and at atoms

On a `μ`-null set `s`, the Radon–Nikodym derivative `μ.rnDeriv ν` vanishes `ν`-almost everywhere
(`MeasureTheory.Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero`): its integral over `s` is
at most `μ s = 0`. Likewise, when `μ ≪ ν` and `ν` admits a Lebesgue decomposition with respect to
`κ`, vanishing of `ν.rnDeriv κ` forces vanishing of `μ.rnDeriv κ` `κ`-almost everywhere
(`MeasureTheory.Measure.ae_rnDeriv_eq_zero_imp`), and when `ν` is σ-finite the same holds for
`.toReal` (`MeasureTheory.Measure.ae_toReal_rnDeriv_eq_zero_imp`). When `μ` and `ν` are both
dominated by `ξ`, this vanishing condition characterizes `μ ≪ ν`
(`MeasureTheory.Measure.absolutelyContinuous_iff_ae_rnDeriv_eq_zero_imp`), and `μ ⟂ₘ ν` holds
exactly when one of `dμ/dξ` and `dν/dξ` vanishes `ξ`-almost everywhere
(`MeasureTheory.Measure.mutuallySingular_iff_ae_rnDeriv_eq_zero_or`). For σ-finite `μ ≪ ν`, a
measurable set `Z` and reals `ε`, `L`, it follows that `(ε * L)⁺ * μ Z` is the integral over `Z` of
the positive part of `ε * L * μ.rnDeriv ν`
(`MeasureTheory.Measure.toENNReal_mul_measure_eq_setLIntegral_ofReal_mul_rnDeriv`).

When `μ ≪ ν` and `μ` admits a Lebesgue decomposition relative to `ν`, the restriction
of `ν` to the nonzero set of the derivative has the same null sets as `μ`.

For a vector field `η` of norm one `μ`-almost everywhere and σ-finite `μ`, the first fact gives
`‖(dμ/dν).toReal • η‖ₑ = dμ/dν` `ν`-almost everywhere
(`MeasureTheory.Measure.ae_enorm_toReal_rnDeriv_smul_eq_rnDeriv`), so the Lebesgue decomposition
reads `μ = ‖(dμ/dν).toReal • η‖ₑ ν + μ.singularPart ν`
(`MeasureTheory.Measure.withDensity_enorm_toReal_rnDeriv_smul_add_singularPart`).

The Radon–Nikodym derivative `μ.rnDeriv ν` is a fixed representative of an almost-everywhere
defined density, so in general its value at a single point carries no information. At a point
`x` with `ν {x} ≠ 0`, it does: a measure with measurable density `f` gives `{x}` the mass
`f x * ν {x}` (`MeasureTheory.withDensity_apply_singleton`), the singular part of `μ` with respect
to `ν` cannot charge `{x}`, and so `μ.rnDeriv ν x * ν {x} = μ {x}`. None of this needs the
singleton `{x}` to be measurable. On a countable space with measurable singletons every point of
positive `ν`-mass is such an atom, and the derivative is the ratio of the masses there.

An s-finite measure `μ` has a Lebesgue decomposition with respect to a measure `ν` which need not be
σ-finite, if some function which is nonzero `μ`-almost everywhere has finite integral with respect
to `ν` (`MeasureTheory.Measure.haveLebesgueDecomposition_of_lintegral_ne_top`).

A measurable set on which `f ≤ g` `μ`-almost everywhere and outside which `g ≤ f` `μ`-almost
everywhere is a Hahn decomposition for `μ.withDensity f` and `μ.withDensity g`
(`MeasureTheory.isHahnDecomposition_withDensity`). In particular, for measures `P` and `Q`
dominated by a common measure `μ` with respect to which both admit a Lebesgue decomposition, the
set `{x | P.rnDeriv μ x ≤ Q.rnDeriv μ x}` is a Hahn decomposition for `P` and `Q`
(`MeasureTheory.isHahnDecomposition_setOf_rnDeriv_le`). The infimum `P ⊓ Q` has density
`min (dP/dμ) (dQ/dμ)` relative to `μ` as soon as `μ` dominates `P`
(`MeasureTheory.inf_eq_withDensity_min_rnDeriv`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {x : α}

/-- With a Lebesgue decomposition, an absolutely continuous measure has the same null sets as
the reference measure restricted to the nonzero set of its Radon–Nikodym derivative. -/
theorem Measure.AbsolutelyContinuous.ae_eq_ae_restrict_rnDeriv_ne_zero
    [μ.HaveLebesgueDecomposition ν] (h : μ ≪ ν) :
    ae μ = ae (ν.restrict {x | μ.rnDeriv ν x ≠ 0}) := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν h]
  exact ae_withDensity_eq_ae_restrict (Measure.measurable_rnDeriv μ ν).aemeasurable

/-- A measure with a measurable density `f` with respect to `ν` gives a point `x` the mass
`f x * ν {x}`, whether or not the singleton `{x}` is measurable. -/
theorem withDensity_apply_singleton {f : α → ℝ≥0∞} (hf : Measurable f) (x : α) :
    ν.withDensity f {x} = f x * ν {x} := by
  refine le_antisymm ?_ ((lintegral_singleton' hf x).symm.trans_le (withDensity_apply_le _ _))
  set t := toMeasurable ν {x} ∩ f ⁻¹' {f x}
  have hxt : x ∈ t := ⟨subset_toMeasurable ν {x} rfl, rfl⟩
  have htm : MeasurableSet t :=
    (measurableSet_toMeasurable ν {x}).inter (hf (measurableSet_singleton _))
  calc ν.withDensity f {x} ≤ ν.withDensity f t := measure_mono (Set.singleton_subset_iff.2 hxt)
    _ = f x * ν t := by
        rw [withDensity_apply _ htm, setLIntegral_congr_fun htm fun y (hy : y ∈ t) ↦ hy.2,
          setLIntegral_const]
    _ ≤ f x * ν {x} := by
        have htx : ν t ≤ ν {x} := (measure_mono Set.inter_subset_left).trans_eq
          (measure_toMeasurable {x})
        gcongr

/-- A measurable set `s` on which `f ≤ g` `μ`-almost everywhere and outside which `g ≤ f`
`μ`-almost everywhere is a Hahn decomposition for `μ.withDensity f` and `μ.withDensity g`.
This generalizes Mathlib's `MeasureTheory.isHahnDecomposition_withDensity_of_ae_le_one`
(the single-density case `g = 1`) to two densities. -/
theorem isHahnDecomposition_withDensity {f g : α → ℝ≥0∞} {s : Set α} (hs : MeasurableSet s)
    (h_le : f ≤ᵐ[μ.restrict s] g) (h_ge : g ≤ᵐ[μ.restrict sᶜ] f) :
    IsHahnDecomposition (μ.withDensity f) (μ.withDensity g) s where
  measurableSet := hs
  le_on := by
    rw [restrict_withDensity hs, restrict_withDensity hs]
    exact withDensity_mono h_le
  ge_on_compl := by
    rw [restrict_withDensity hs.compl, restrict_withDensity hs.compl]
    exact withDensity_mono h_ge

/-- The set where the Radon–Nikodym derivative of `P` with respect to a common dominating
measure `μ` for which both `P` and `Q` have a Lebesgue decomposition (e.g. `μ` σ-finite and
`P`, `Q` s-finite) is at most that of `Q` is a Hahn decomposition for `P` and `Q`. Its
complement is `{x | Q.rnDeriv μ x < P.rnDeriv μ x}`. -/
theorem isHahnDecomposition_setOf_rnDeriv_le {P Q : Measure α} [P.HaveLebesgueDecomposition μ]
    [Q.HaveLebesgueDecomposition μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    IsHahnDecomposition P Q {x | P.rnDeriv μ x ≤ Q.rnDeriv μ x} := by
  have hs : MeasurableSet {x | P.rnDeriv μ x ≤ Q.rnDeriv μ x} :=
    measurableSet_le (P.measurable_rnDeriv μ) (Q.measurable_rnDeriv μ)
  have h := isHahnDecomposition_withDensity (μ := μ) hs (ae_restrict_mem hs)
    ((ae_restrict_mem hs.compl).mono fun _ hx ↦ (not_le.1 hx).le)
  rwa [P.withDensity_rnDeriv_eq μ hP, Q.withDensity_rnDeriv_eq μ hQ] at h

/-- The infimum of two measures `P` and `Q` with Lebesgue decompositions with respect to `μ`
(automatic for σ-finite `μ` and s-finite `P` and `Q`) has density `min (dP/dμ) (dQ/dμ)` relative to
`μ` when `μ` dominates `P`. The part of `Q` singular to `μ` does not contribute. -/
theorem inf_eq_withDensity_min_rnDeriv {P Q : Measure α} [P.HaveLebesgueDecomposition μ]
    [Q.HaveLebesgueDecomposition μ] (hP : P ≪ μ) :
    P ⊓ Q = μ.withDensity fun x ↦ min (P.rnDeriv μ x) (Q.rnDeriv μ x) := by
  -- The singular part of `Q` is carried by a `μ`-null set, which `P ⊓ Q` does not charge.
  have hinf : P ⊓ Q = P ⊓ μ.withDensity (Q.rnDeriv μ) := by
    refine le_antisymm (le_inf inf_le_left (Measure.le_iff.2 fun A _ ↦ ?_))
      (inf_le_inf_left P (Q.withDensity_rnDeriv_le μ))
    have hs := Q.mutuallySingular_singularPart μ
    have hnull : (P ⊓ Q) hs.nullSetᶜ = 0 :=
      Measure.absolutelyContinuous_of_le inf_le_left (hP hs.measure_compl_nullSet)
    have hQB {B : Set α} (hB : Q.singularPart μ B = 0) :
        Q B = μ.withDensity (Q.rnDeriv μ) B := by
      conv_lhs => rw [← Q.singularPart_add_rnDeriv μ]
      rw [_root_.add_apply, hB, zero_add]
    calc (P ⊓ Q) A = (P ⊓ Q) (A ∩ hs.nullSet) := (measure_inter_conull hnull).symm
      _ ≤ Q (A ∩ hs.nullSet) := Measure.le_iff'.1 inf_le_right _
      _ = μ.withDensity (Q.rnDeriv μ) (A ∩ hs.nullSet) :=
        hQB (measure_mono_null Set.inter_subset_right hs.measure_nullSet)
      _ ≤ μ.withDensity (Q.rnDeriv μ) A := measure_mono Set.inter_subset_left
  rw [hinf]
  conv_lhs => rw [← P.withDensity_rnDeriv_eq μ hP]
  exact (withDensity_inf (P.measurable_rnDeriv μ).aemeasurable
    (Q.measurable_rnDeriv μ).aemeasurable).symm

namespace Measure

/-- An s-finite measure `μ` has a Lebesgue decomposition with respect to `ν` if some function `f`,
almost everywhere measurable and nonzero for `μ`, has finite integral with respect to `ν`. The
measure `ν` need not be σ-finite. -/
theorem haveLebesgueDecomposition_of_lintegral_ne_top [SFinite μ] {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hf_zero : ∀ᵐ x ∂μ, f x ≠ 0) (hf_top : ∫⁻ x, f x ∂ν ≠ ∞) :
    μ.HaveLebesgueDecomposition ν := by
  -- Replace `f` by a measurable function `g ≤ f` which is equal to `f` almost everywhere for `μ`.
  obtain ⟨g, hg, hg_zero, hg_top⟩ : ∃ g : α → ℝ≥0∞, Measurable g ∧ (∀ᵐ x ∂μ, g x ≠ 0) ∧
      ∫⁻ x, g x ∂ν ≠ ∞ := by
    obtain ⟨s, hs, hs_meas, hμs⟩ := exists_measurable_superset_of_null hf.ae_eq_mk
    refine ⟨sᶜ.indicator (hf.mk f), hf.measurable_mk.indicator hs_meas.compl, ?_,
      ne_top_of_le_ne_top hf_top (lintegral_mono (Set.indicator_le fun x hx ↦ ?_))⟩
    · filter_upwards [hf_zero, measure_eq_zero_iff_ae_notMem.1 hμs, hf.ae_eq_mk] with x h0 hx h_eq
      rwa [Set.indicator_of_mem hx, ← h_eq]
    · exact (not_not.1 fun h ↦ hx (hs h)).ge
  -- Decompose `μ` with respect to the finite measure `ρ` with density `g`.
  have := isFiniteMeasure_withDensity hg_top
  set ρ := ν.withDensity g
  have hs : MeasurableSet {x | g x ≠ 0} := (hg (measurableSet_singleton 0)).compl
  have h_ac : ν.restrict {x | g x ≠ 0} ≪ ρ :=
    ae_le_iff_absolutelyContinuous.1 (ae_withDensity_eq_ae_restrict hg.aemeasurable).ge
  have h_sing : μ.singularPart ρ {x | g x ≠ 0}ᶜ = 0 :=
    (singularPart_le μ ρ).absolutelyContinuous hg_zero
  refine ⟨(μ.singularPart ρ, g * μ.rnDeriv ρ), hg.mul (μ.measurable_rnDeriv ρ), ?_, ?_⟩
  · rw [← ν.restrict_add_restrict_compl hs]
    exact ((μ.mutuallySingular_singularPart ρ).mono_ac .rfl h_ac).add_right
      ⟨{x | g x ≠ 0}ᶜ, hs.compl, h_sing, by simp [restrict_apply hs.compl.compl, -compl_compl]⟩
  · rw [withDensity_mul ν hg (μ.measurable_rnDeriv ρ)]
    exact μ.haveLebesgueDecomposition_add ρ

/-- The Radon–Nikodym derivative of `μ` with respect to `ν` vanishes `ν`-almost everywhere on a
`μ`-null set. -/
theorem ae_rnDeriv_eq_zero_of_measure_eq_zero {s : Set α} (hs : μ s = 0) :
    ∀ᵐ x ∂ν, x ∈ s → μ.rnDeriv ν x = 0 :=
  (ae_restrict_iff (measurable_rnDeriv μ ν (measurableSet_singleton 0))).1 <|
    (lintegral_eq_zero_iff (measurable_rnDeriv μ ν)).1 <|
      le_antisymm ((setLIntegral_rnDeriv_le s).trans hs.le) zero_le

/-- If `μ ≪ ν`, then `κ`-almost everywhere the vanishing of `dν/dκ` forces the vanishing of
`dμ/dκ`. -/
theorem ae_rnDeriv_eq_zero_imp {κ : Measure α} [ν.HaveLebesgueDecomposition κ] (h : μ ≪ ν) :
    ∀ᵐ x ∂κ, ν.rnDeriv κ x = 0 → μ.rnDeriv κ x = 0 := by
  obtain ⟨t, htm, hsing, hκt⟩ := mutuallySingular_singularPart ν κ
  set s := {x | ν.rnDeriv κ x = 0} ∩ t
  have hsm : MeasurableSet s := (measurable_rnDeriv ν κ (measurableSet_singleton 0)).inter htm
  have hνs : ν s = 0 := by
    rw [haveLebesgueDecomposition_add ν κ, add_apply,
      measure_mono_null Set.inter_subset_right hsing, zero_add,
      withDensity_apply _ hsm, setLIntegral_congr_fun hsm fun x hx ↦ hx.1, lintegral_zero]
  filter_upwards [ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := κ) (h hνs),
    ae_iff.2 hκt] with x hxs hxt hν₀
  exact hxs ⟨hν₀, hxt⟩

/-- If `μ ≪ ν` with `ν` σ-finite, then `κ`-almost everywhere the vanishing of `(dν/dκ).toReal`
forces the vanishing of `(dμ/dκ).toReal`. -/
theorem ae_toReal_rnDeriv_eq_zero_imp {κ : Measure α} [SigmaFinite ν]
    [ν.HaveLebesgueDecomposition κ] (h : μ ≪ ν) :
    ∀ᵐ x ∂κ, (ν.rnDeriv κ x).toReal = 0 → (μ.rnDeriv κ x).toReal = 0 := by
  filter_upwards [ae_rnDeriv_eq_zero_imp (κ := κ) h, rnDeriv_lt_top ν κ] with x himp hfin hv
  have hν₀ : ν.rnDeriv κ x = 0 := (ENNReal.toReal_eq_zero_iff _).1 hv |>.resolve_right hfin.ne
  rw [himp hν₀, ENNReal.toReal_zero]

/-- If a vector field `η` has norm one `μ`-almost everywhere and `μ` is σ-finite, then
`‖(dμ/dν).toReal • η‖ₑ = dμ/dν` holds `ν`-almost everywhere: off the `μ`-null set where `|η| ≠ 1`
the norm of `η` is one, and on it `dμ/dν` vanishes `ν`-almost everywhere. -/
theorem ae_enorm_toReal_rnDeriv_smul_eq_rnDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SigmaFinite μ] {η : α → F} (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1) :
    (fun x ↦ ‖(μ.rnDeriv ν x).toReal • η x‖ₑ) =ᵐ[ν] μ.rnDeriv ν := by
  filter_upwards [ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := ν) (ae_iff.1 hη),
    rnDeriv_lt_top μ ν] with x hx hlt
  rw [eNorm_smul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
  by_cases h1 : ‖η x‖ = 1
  · simp [← ofReal_norm, h1]
  · simp [hx h1]

/-- **Lebesgue decomposition along a unit field.** If a vector field `η` has norm one
`μ`-almost everywhere, then `μ = ‖(dμ/dν).toReal • η‖ₑ ν + μ.singularPart ν`. -/
theorem withDensity_enorm_toReal_rnDeriv_smul_add_singularPart {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SigmaFinite μ] [μ.HaveLebesgueDecomposition ν] {η : α → F}
    (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1) :
    ν.withDensity (fun x ↦ ‖(μ.rnDeriv ν x).toReal • η x‖ₑ) + μ.singularPart ν = μ := by
  rw [withDensity_congr_ae (ae_enorm_toReal_rnDeriv_smul_eq_rnDeriv hη)]
  exact rnDeriv_add_singularPart μ ν

section Dominated

variable {ξ : Measure α}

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
    simp only [Set.mem_ofPred_eq, not_or] at hx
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
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff] at hx ⊢
      tauto

end Dominated

/-- For `μ ≪ ν` with `μ` σ-finite, a measurable set `Z` and a real `L` which is the extended real
`c` unless `μ Z = 0`, the term `(ε c)⁺ μ(Z)` is the integral over `Z` of the positive part of
`ε L dμ/dν`. -/
theorem toENNReal_mul_measure_eq_setLIntegral_ofReal_mul_rnDeriv [SigmaFinite μ]
    [μ.HaveLebesgueDecomposition ν] (hμ : μ ≪ ν) {Z : Set α} (hZ : MeasurableSet Z) {c : EReal}
    {L : ℝ} (hL : c = L ∨ μ Z = 0) (ε : ℝ) :
    (ε * c).toENNReal * μ Z =
      ∫⁻ x in Z, ENNReal.ofReal (ε * (L * (μ.rnDeriv ν x).toReal)) ∂ν := by
  rcases hL with hL | hL
  · rw [hL, ← EReal.coe_mul, EReal.real_coe_toENNReal, ← setLIntegral_rnDeriv' hμ hZ,
      ← lintegral_const_mul _ (measurable_rnDeriv _ _)]
    refine setLIntegral_congr_fun_ae hZ ((rnDeriv_ne_top μ ν).mono fun x hx _ => ?_)
    rw [← mul_assoc, ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  · rw [hL, mul_zero, setLIntegral_congr_fun_ae hZ <|
      (ae_rnDeriv_eq_zero_of_measure_eq_zero hL).mono fun x hx hxZ ↦ by rw [hx hxZ]]
    simp

/-- At an atom `x` of `ν`, the Radon–Nikodym derivative of `μ` with respect to `ν`, weighted by the
mass of the atom, is the `μ`-mass of `x`: the singular part of `μ` does not charge `{x}`. -/
theorem rnDeriv_mul_measure_singleton [μ.HaveLebesgueDecomposition ν] (hx : ν {x} ≠ 0) :
    μ.rnDeriv ν x * ν {x} = μ {x} := by
  have hsing : μ.singularPart ν {x} = 0 := by
    have hs := mutuallySingular_singularPart μ ν
    by_cases hxs : x ∈ hs.nullSet
    · exact measure_mono_null (Set.singleton_subset_iff.2 hxs) hs.measure_nullSet
    · exact absurd (measure_mono_null (Set.singleton_subset_iff.2 hxs) hs.measure_compl_nullSet)
        hx
  conv_rhs => rw [haveLebesgueDecomposition_add μ ν]
  rw [add_apply, hsing, zero_add, withDensity_apply_singleton (measurable_rnDeriv μ ν)]

/-- At an atom `x` of finite positive `ν`-mass, the Radon–Nikodym derivative of `μ` with respect to
`ν` is the ratio `μ {x} / ν {x}` of the masses. -/
theorem rnDeriv_eq_measure_singleton_div [μ.HaveLebesgueDecomposition ν] (hx : ν {x} ≠ 0)
    (hx' : ν {x} ≠ ∞) : μ.rnDeriv ν x = μ {x} / ν {x} := by
  rw [ENNReal.eq_div_iff hx hx', mul_comm, rnDeriv_mul_measure_singleton hx]

end Measure

end MeasureTheory
