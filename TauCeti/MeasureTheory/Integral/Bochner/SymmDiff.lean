/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Normed.Group.Indicator

/-!
# Set integrals over sets with a small symmetric difference

The integrals of a function over two measurable sets differ by at most the integral of its norm
over their symmetric difference. Thus `A ↦ ∫_A f dμ` is Lipschitz for the pseudo-distance
`(A, B) ↦ ∫⁻_{A ∆ B} ‖f‖ₑ dμ`, which is how setwise limits of integrals are controlled by
approximating measurable sets. Bounding `‖f‖ₑ` by a density `g` turns this pseudo-distance into
the measure with density `g` of the symmetric difference. In particular the integrals of an
integrable function over sets converging in measure converge.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal symmDiff Topology

namespace TauCeti

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The integrals of `f` over two measurable sets differ by at most the integral of `‖f‖ₑ` over
their symmetric difference. -/
theorem edist_setIntegral_le_setLIntegral_symmDiff {f : α → E} {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hfs : IntegrableOn f s μ)
    (hft : IntegrableOn f t μ) :
    edist (∫ x in s, f x ∂μ) (∫ x in t, f x ∂μ) ≤ ∫⁻ x in s ∆ t, ‖f x‖ₑ ∂μ := by
  rw [eDist_eq_eNorm_sub, ← integral_indicator hs, ← integral_indicator ht,
    ← integral_sub (hfs.integrable_indicator hs) (hft.integrable_indicator ht),
    ← lintegral_indicator (hs.symmDiff ht)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun x => ?_)
  rw [← apply_indicator_symmDiff eNorm_neg, eNorm_indicator_eq_indicator_eNorm]

/-- If `‖f‖ₑ ≤ g` almost everywhere, then the integrals of `f` over two measurable sets differ by
at most the measure with density `g` of their symmetric difference. -/
theorem edist_setIntegral_le_withDensity_symmDiff {f : α → E} {g : α → ℝ≥0∞} {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hfs : IntegrableOn f s μ)
    (hft : IntegrableOn f t μ) (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ g x) :
    edist (∫ x in s, f x ∂μ) (∫ x in t, f x ∂μ) ≤ μ.withDensity g (s ∆ t) := by
  rw [withDensity_apply _ (hs.symmDiff ht)]
  exact (edist_setIntegral_le_setLIntegral_symmDiff hs ht hfs hft).trans
    (lintegral_mono_ae (ae_restrict_of_ae hfg))

/-- **Continuity of the set integral in the set.** If `f` is integrable and the measurable sets
`s i` converge to the measurable set `t` in measure inside a set `K` off which `f` vanishes, then
the integrals of `f` over `s i` converge to the integral of `f` over `t`. -/
theorem tendsto_setIntegral_of_tendsto_measure_symmDiff_inter {ι : Type*} {l : Filter ι}
    {f : α → E} {s : ι → Set α} {t K : Set α} (hf : Integrable f μ)
    (hs : ∀ i, MeasurableSet (s i)) (ht : MeasurableSet t) (hfK : ∀ x ∉ K, f x = 0)
    (h : Tendsto (fun i => μ ((s i ∆ t) ∩ K)) l (𝓝 0)) :
    Tendsto (fun i => ∫ x in s i, f x ∂μ) l (𝓝 (∫ x in t, f x ∂μ)) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_setLIntegral_zero hf.2.ne h) (fun _ => zero_le) fun i => ?_
  refine (edist_setIntegral_le_setLIntegral_symmDiff (hs i) ht hf.integrableOn
    hf.integrableOn).trans ?_
  -- Only the part of the symmetric difference in the support of `f` contributes.
  have hN : NullMeasurableSet (Function.support f) μ := hf.1.nullMeasurableSet_support
  calc ∫⁻ x in s i ∆ t, ‖f x‖ₑ ∂μ
      = ∫⁻ x in s i ∆ t, (Function.support f).indicator (fun x => ‖f x‖ₑ) x ∂μ := by
        refine lintegral_congr fun x => ?_
        by_cases hx : f x = 0 <;> simp [hx]
    _ = ∫⁻ x in Function.support f ∩ s i ∆ t, ‖f x‖ₑ ∂μ := by
        rw [lintegral_indicator₀ (hN.mono_ac Measure.restrict_le_self.absolutelyContinuous),
          Measure.restrict_restrict₀ (hN.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    _ ≤ ∫⁻ x in (s i ∆ t) ∩ K, ‖f x‖ₑ ∂μ :=
        lintegral_mono_set fun x hx => ⟨hx.2, by_contra fun hxK => hx.1 (hfK x hxK)⟩

end TauCeti
