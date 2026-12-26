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
the measure with density `g` of the symmetric difference. Hölder's inequality bounds it by the
product of the `L^p` seminorm of `f` on the symmetric difference and a power of the measure of the
symmetric difference (`TauCeti.edist_setIntegral_le_eLpNorm_symmDiff_mul`). For Lebesgue measure on
the line, this gives the Hölder continuity in the endpoints of the integrals over intervals of a
function in `L^p`, `p > 1`.

The integrals of an integrable function over sets converging in measure converge, whether or not
the sets are measurable
(`MeasureTheory.Integrable.tendsto_setIntegral_of_tendsto_measure_symmDiff_inter`).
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

/-- **Hölder's inequality for the difference of two set integrals.** For `1 ≤ p ≤ ∞`, the integrals
of `f` over two measurable sets differ by at most the `L^p` seminorm of `f` on their symmetric
difference, times the measure of the symmetric difference to the power `1 - 1 / p`. No
integrability is assumed: if `f` is not integrable on the symmetric difference, the bound is `∞`,
and if it is, but not on the two sets, then both integrals are `0` by convention. -/
theorem edist_setIntegral_le_eLpNorm_symmDiff_mul {f : α → E} {p : ℝ≥0∞} (hp : 1 ≤ p) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    edist (∫ x in s, f x ∂μ) (∫ x in t, f x ∂μ) ≤
      eLpNorm f p (μ.restrict (s ∆ t)) * μ (s ∆ t) ^ (1 - 1 / p.toReal) := by
  have hle : eLpNorm f 1 (μ.restrict (s ∆ t)) ≤
      eLpNorm f p (μ.restrict (s ∆ t)) * μ (s ∆ t) ^ (1 - 1 / p.toReal) := by
    simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ.restrict (s ∆ t)) (f := f)
      hp one_pos
  refine le_trans ?_ hle
  by_cases hf : IntegrableOn f (s ∆ t) μ
  swap
  · rw [IntegrableOn, ← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
      not_lt, top_le_iff] at hf
    exact hf ▸ le_top
  by_cases hfs : IntegrableOn f s μ
  · exact (edist_setIntegral_le_setLIntegral_symmDiff hs ht hfs
      ((hf.union hfs).mono_set (le_symmDiff_sup_left s t))).trans lintegral_eNorm_le_eLpNorm_one
  · have hft : ¬IntegrableOn f t μ := fun hft ↦
      hfs ((hf.union hft).mono_set (le_symmDiff_sup_right s t))
    simp [integral_undef hfs, integral_undef hft]

/-- **Continuity of the set integral in the set.** If `f` is integrable and the sets `s i` converge
to the set `t` in (outer) measure inside a set `K` off which `f` vanishes, then the integrals of `f`
over `s i` converge to the integral of `f` over `t`. None of the sets need be measurable. -/
theorem _root_.MeasureTheory.Integrable.tendsto_setIntegral_of_tendsto_measure_symmDiff_inter
    {ι : Type*} {l : Filter ι} {f : α → E} {s : ι → Set α} {t K : Set α} (hf : Integrable f μ)
    (hfK : ∀ x ∉ K, f x = 0) (h : Tendsto (fun i => μ ((s i ∆ t) ∩ K)) l (𝓝 0)) :
    Tendsto (fun i => ∫ x in s i, f x ∂μ) l (𝓝 (∫ x in t, f x ∂μ)) := by
  -- Only the part of a set in the support of `f` contributes to the integral.
  have hsupp (A : Set α) : ∫ x in A, f x ∂μ = ∫ x in Function.support f ∩ A, f x ∂μ := by
    rw [← Measure.restrict_restrict₀ (hf.1.nullMeasurableSet_support.mono_ac
      Measure.restrict_le_self.absolutelyContinuous), setIntegral_support]
  -- The integrals agree off the measurable hull `H i` of `(s i ∆ t) ∩ K`, which is small.
  let H (i : ι) : Set α := toMeasurable μ ((s i ∆ t) ∩ K)
  have hsplit (i : ι) (A : Set α) :
      ∫ x in A, f x ∂μ = ∫ x in H i ∩ A, f x ∂μ + ∫ x in (H i)ᶜ ∩ A, f x ∂μ := by
    have hH : MeasurableSet (H i) := measurableSet_toMeasurable _ _
    rw [← Measure.restrict_restrict hH, ← Measure.restrict_restrict hH.compl,
      integral_add_compl hH hf.integrableOn]
  have hoff (i : ι) : ∫ x in (H i)ᶜ ∩ s i, f x ∂μ = ∫ x in (H i)ᶜ ∩ t, f x ∂μ := by
    rw [hsupp, hsupp ((H i)ᶜ ∩ t)]
    congr 2
    ext x
    have hx : x ∈ (s i ∆ t) ∩ K → x ∈ H i := fun hx => subset_toMeasurable _ _ hx
    have hxK : f x ≠ 0 → x ∈ K := fun hx => by_contra fun hxK => hx (hfK x hxK)
    simp only [mem_inter_iff, Function.mem_support, mem_compl_iff, mem_symmDiff] at hx ⊢
    tauto
  have hzero (A : ι → Set α) : Tendsto (fun i => ∫ x in H i ∩ A i, f x ∂μ) l (𝓝 0) :=
    hf.tendsto_setIntegral_nhds_zero <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h (fun _ => zero_le) fun i =>
        (measure_mono inter_subset_left).trans_eq (measure_toMeasurable _)
  rw [← sub_zero (∫ x in t, f x ∂μ), ← tendsto_sub_nhds_zero_iff]
  have hlim := (hzero s).sub (hzero fun _ => t)
  rw [sub_zero] at hlim
  refine hlim.congr fun i => ?_
  rw [hsplit i (s i), hsplit i t, hoff i]
  abel

end TauCeti
