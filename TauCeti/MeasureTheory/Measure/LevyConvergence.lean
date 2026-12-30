/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Algebra.SeparationQuotient.Section
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.CramerWold
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.Comap
import TauCeti.Topology.Algebra.Module.SecondCountable

/-!
# Existence of a law from convergent characteristic functions

A pointwise limit along a nontrivial countably generated filter of characteristic functions of
probability measures on a weakly locally compact real semi-inner-product space (in particular,
any finite-dimensional real inner product space) is itself a characteristic function, provided it
is continuous at zero. There is a unique probability measure with that characteristic function to
which the original family converges weakly. In particular, constructing approximating laws and
computing their characteristic-function limit suffices to construct a limiting law; a candidate
measure need not be supplied in advance.

`MeasureTheory.Measure.ext_of_charFun_of_weaklyLocallyCompact` supplies uniqueness of a finite
measure from its characteristic function alone under these same weakly locally compact seminormed
hypotheses (deriving second-countability from local compactness and applying
`MeasureTheory.Measure.ext_of_charFun_of_secondCountable`).

`exists_probabilityMeasure_of_tendsto_charFun` supplies this existence form of Lévy's continuity
theorem. It complements Mathlib's `ProbabilityMeasure.tendsto_of_tendsto_charFun`, whose input
already includes a limiting probability measure and is restricted to sequences on normed spaces.

`exists_finiteMeasure_of_tendsto_charFun` is the same statement for finite measures. The masses
are the values of the characteristic functions at zero, so they converge; when the limit mass is
positive, the normalized measures converge by the probability case, and otherwise the measures
tend to zero.

## References

* P. Billingsley, *Probability and Measure*, third edition, Wiley, 1995, section 29
  (the continuity theorem for characteristic functions).
-/

public section

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [WeaklyLocallyCompactSpace E]

/-- Lévy's continuity theorem (existence form) on the separation quotient of a weakly locally
compact real semi-inner-product space, where the quotient is normed and finite-dimensional. -/
private theorem exists_probabilityMeasure_of_tendsto_charFun_separationQuotient {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] [MeasurableSpace (SeparationQuotient E)]
    [BorelSpace (SeparationQuotient E)] {μ : ι → ProbabilityMeasure (SeparationQuotient E)}
    {f : SeparationQuotient E → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun i ↦ charFun (μ i) t) l (𝓝 (f t))) :
    ∃! μ₀ : ProbabilityMeasure (SeparationQuotient E), charFun μ₀ = f ∧ Tendsto μ l (𝓝 μ₀) := by
  have : LocallyCompactSpace (SeparationQuotient E) :=
    SeparationQuotient.isOpenQuotientMap_mk.locallyCompactSpace
  have : FiniteDimensional ℝ (SeparationQuotient E) := .of_locallyCompactSpace ℝ
  obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto l
  have hcomp (t : SeparationQuotient E) :
      Tendsto (fun n ↦ charFun (μ (u n)) t) atTop (𝓝 (f t)) := (h t).comp hu
  have htight : IsTightMeasureSet (range (fun n ↦ (μ (u n) : Measure (SeparationQuotient E)))) :=
    isTightMeasureSet_of_tendsto_charFun hf hcomp
  have hcompact : IsCompact (closure (range (μ ∘ u))) :=
    isCompact_closure_of_isTightMeasureSet (by
      convert htight using 1
      exact (Set.range_comp' ProbabilityMeasure.toMeasure (μ ∘ u)).symm)
  obtain ⟨μ₀, -, hcluster⟩ := hcompact (f := map (μ ∘ u) atTop)
    (tendsto_principal.mpr (.of_forall fun n ↦ subset_closure (mem_range_self n)))
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hchar : charFun μ₀ = f := funext fun t ↦
    tendsto_nhds_unique (tendsto_charFun_apply_of_tendsto hlim (tendsto_const_nhds (x := t)))
      ((hcomp t).mono_left hU)
  exact existsUnique_of_exists_of_unique ⟨μ₀, hchar, tendsto_of_seq_tendsto fun v hv ↦
    ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ by
      simpa only [Function.comp_def, hchar] using (h t).comp hv⟩
    fun _ _ h₁ h₂ ↦ tendsto_nhds_unique h₁.2 h₂.2

variable [MeasurableSpace E] [BorelSpace E]

/-- Two finite measures on a weakly locally compact real semi-inner-product space with the same
characteristic function are equal. This supplies characteristic-function uniqueness under the
hypotheses of `exists_probabilityMeasure_of_tendsto_charFun` and
`exists_finiteMeasure_of_tendsto_charFun`, where `[SecondCountableTopology E]` is not an automatic
instance. -/
theorem _root_.MeasureTheory.Measure.ext_of_charFun_of_weaklyLocallyCompact
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : charFun μ = charFun ν) :
    μ = ν :=
  have := SecondCountableTopology.of_locallyCompact_module ℝ E
  Measure.ext_of_charFun_of_secondCountable h

/-- **Lévy's continuity theorem, including existence.** If the characteristic functions of a
family of probability measures on a weakly locally compact real semi-inner-product space converge
pointwise along a nontrivial countably generated filter to a function continuous at zero, there is
a unique probability measure with that characteristic function to which the family converges
weakly (uniqueness from the characteristic function alone is given by
`MeasureTheory.Measure.ext_of_charFun_of_weaklyLocallyCompact`). Continuity is required only at
zero; normalization of the limit follows from the probability measures in the family. -/
theorem exists_probabilityMeasure_of_tendsto_charFun {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {μ : ι → ProbabilityMeasure E} {f : E → ℂ}
    (hf : ContinuousAt f 0) (h : ∀ t, Tendsto (fun i ↦ charFun (μ i) t) l (𝓝 (f t))) :
    ∃! μ₀ : ProbabilityMeasure E, charFun μ₀ = f ∧ Tendsto μ l (𝓝 μ₀) := by
  borelize (SeparationQuotient E)
  let s := SeparationQuotient.outCLM ℝ E
  have hq_cont : Continuous (SeparationQuotient.mk (X := E)) := SeparationQuotient.continuous_mk
  have hmap_qs (ν : Measure (SeparationQuotient E)) :
      (ν.map s).map SeparationQuotient.mk = ν := by
    rw [Measure.map_map hq_cont.measurable s.continuous.measurable,
      SeparationQuotient.mk_comp_outCLM ℝ E, Measure.map_id]
  have hmap_inv (ρ : ProbabilityMeasure E) : (ρ.map SeparationQuotient.mk).map s = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.map_injective_of_isInducing SeparationQuotient.isInducing_mk
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, hmap_qs]
  have hchar_mk (ν : Measure E) (t : E) :
      charFun (ν.map SeparationQuotient.mk) (SeparationQuotient.mk t) = charFun ν t := by
    rw [charFun_apply, charFun_apply,
      integral_map hq_cont.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [SeparationQuotient.inner_mk_mk]
  have hchar_q (ν : Measure E) (v : SeparationQuotient E) :
      charFun (ν.map SeparationQuotient.mk) v = charFun ν (s v) := by
    conv_lhs => rw [← SeparationQuotient.mk_outCLM ℝ v]
    exact hchar_mk ν (s v)
  obtain ⟨ν₀, ⟨hν₀_char, hν₀_lim⟩, -⟩ :=
    exists_probabilityMeasure_of_tendsto_charFun_separationQuotient
      (μ := fun i ↦ (μ i).map SeparationQuotient.mk) (f := f ∘ s)
      ((map_zero s ▸ hf : ContinuousAt f (s 0)).comp s.continuous.continuousAt) fun v ↦ by
        simpa [ProbabilityMeasure.toMeasure_map, hchar_q] using h (s v)
  refine existsUnique_of_exists_of_unique ⟨ν₀.map s, funext fun t ↦ ?_, ?_⟩
    fun _ _ h₁ h₂ ↦ tendsto_nhds_unique h₁.2 h₂.2
  · rw [ProbabilityMeasure.toMeasure_map, ← hchar_mk, hmap_qs, hν₀_char, Function.comp_apply]
    exact tendsto_nhds_unique
      (by simpa only [← hchar_q, hchar_mk] using h (s (SeparationQuotient.mk t))) (h t)
  · exact ((ProbabilityMeasure.continuous_map s.continuous).tendsto ν₀ |>.comp hν₀_lim).congr
      fun i ↦ hmap_inv (μ i)

/-- **Lévy's continuity theorem for finite measures, including existence.** If the
characteristic functions of a family of finite measures on a weakly locally compact real
semi-inner-product space converge pointwise along a nontrivial countably generated filter to a
function continuous at zero, there is a unique finite measure with that characteristic function to
which the family converges weakly (uniqueness from the characteristic function alone is given by
`MeasureTheory.Measure.ext_of_charFun_of_weaklyLocallyCompact`). -/
theorem exists_finiteMeasure_of_tendsto_charFun {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {μ : ι → FiniteMeasure E} {f : E → ℂ}
    (hf : ContinuousAt f 0) (h : ∀ t, Tendsto (fun i ↦ charFun (μ i) t) l (𝓝 (f t))) :
    ∃! μ₀ : FiniteMeasure E, charFun μ₀ = f ∧ Tendsto μ l (𝓝 μ₀) := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ h₁ h₂ ↦ tendsto_nhds_unique h₁.2 h₂.2
  have hreal (ν : FiniteMeasure E) : (ν : Measure E).real univ = ν.mass := by
    simp [measureReal_def, ← FiniteMeasure.ennreal_mass]
  -- The masses are the values at zero of the characteristic functions.
  have hmass_re : Tendsto (fun i ↦ ((μ i).mass : ℝ)) l (𝓝 (f 0).re) := by
    simpa [charFun_zero, hreal, Function.comp_def] using
      (Complex.continuous_re.tendsto _).comp (h 0)
  let m : NNReal := ⟨(f 0).re, ge_of_tendsto' hmass_re fun _ ↦ NNReal.coe_nonneg _⟩
  have hmass : Tendsto (fun i ↦ (μ i).mass) l (𝓝 m) := NNReal.tendsto_coe.1 hmass_re
  by_cases hm : m = 0
  · -- If the masses tend to zero, so do the measures and their characteristic functions.
    have hmass0 : Tendsto (fun i ↦ (μ i).mass) l (𝓝 0) := hm ▸ hmass
    refine ⟨0, funext fun t ↦ ?_, FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hmass0⟩
    have h0 : Tendsto (fun i ↦ charFun (μ i : Measure E) t) l (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun i ↦ (norm_charFun_le t).trans_eq (hreal (μ i))) (NNReal.tendsto_coe.2 hmass0))
    rw [FiniteMeasure.toMeasure_zero, charFun_zero_measure]
    exact tendsto_nhds_unique h0 (h t)
  · -- Positive limit mass: normalize to probability measures and rescale the limit.
    have hne : ∀ᶠ i in l, μ i ≠ 0 :=
      (hmass.eventually (lt_mem_nhds (pos_iff_ne_zero.2 hm))).mono fun i hi h0 ↦ by simp [h0] at hi
    have hnorm {ν : FiniteMeasure E} (hν : ν ≠ 0) (t : E) :
        charFun (ν.normalize : Measure E) t = (ν.mass : ℂ)⁻¹ * charFun ν t := by
      rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ hν, charFun_smul_nnreal_measure,
        NNReal.coe_inv, Complex.ofReal_inv]
    obtain ⟨P, ⟨hP, hlim⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun
      (μ := fun i ↦ (μ i).normalize) (f := fun t ↦ (m : ℂ)⁻¹ * f t)
      (continuousAt_const.mul hf) fun t ↦
        (((((Complex.continuous_ofReal.comp NNReal.continuous_coe).tendsto _).comp
          hmass).inv₀ (by simpa using hm)).mul (h t)).congr'
          (hne.mono fun i hi ↦ by simpa only [Function.comp_apply] using (hnorm hi t).symm)
    refine ⟨m • P.toFiniteMeasure, funext fun t ↦ ?_, (hmass.smul
        (((ProbabilityMeasure.toFiniteMeasure_isEmbedding E).continuous.tendsto P).comp hlim)).congr
        fun i ↦ (μ i).self_eq_mass_smul_normalize.symm⟩
    rw [FiniteMeasure.toMeasure_smul, charFun_smul_nnreal_measure,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hP]
    field_simp [(by exact_mod_cast hm : (m : ℂ) ≠ 0)]

end TauCeti
