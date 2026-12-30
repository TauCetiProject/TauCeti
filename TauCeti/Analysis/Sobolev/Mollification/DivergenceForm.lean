/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Mollification.TestField
public import TauCeti.MeasureTheory.Function.MemLpLoc

/-!
# Testing a weak equation in divergence form with bounded Sobolev fields

Let `G i` be finitely many fields on an open set `Ω` with values in a finite-dimensional inner
product space `V`, locally in the exponent conjugate to `s`, let `J` be a locally integrable field,
and let `v i` be vectors. If the equation `-∑ i, ∂_{v i} (G i) = J` holds in the sense of
distributions, that is

`∑ i, ∫_Ω ⟪∂_{v i} η, G i⟫ = ∫_Ω ⟪η, J⟫` for all test functions `η` on `Ω`,

then it may be tested with every bounded compactly supported `u` on `Ω` whose weak derivative is in
`Lˢ(Ω)` (`TauCeti.HasWeakFDerivOn.sum_setIntegral_inner_eq_of_forall_testFunction`). The case
`s = 2` with `G i ∈ L²_loc` and `J ∈ L¹_loc` is that of critical nonlinear equations such as the
harmonic map and Yang–Mills equations.

## Main results

* `TauCeti.HasWeakFDerivOn.memLp_restrict_of_memLpLoc`: weak derivatives in `Lˢ_loc` of compactly
  supported functions are in `Lˢ`.
* `TauCeti.HasWeakFDerivOn.integrableOn_inner_apply`,
  `TauCeti.integrableOn_inner_of_memLp_top`: the pairings in the tested equation converge.
* `TauCeti.HasWeakFDerivOn.sum_setIntegral_inner_eq_of_forall_testFunction`: the extension of
  the weak equation to bounded Sobolev test fields.

## References

L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.3.1.
-/

public section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace ENNReal Distributions Topology

namespace TauCeti

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {Ω : Opens E} {s : ℝ≥0∞} {u : E → V} {Du : E → E →L[ℝ] V}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A bounded field with compact support in `Ω` has an integrable pairing with every field locally
integrable on `Ω`. -/
theorem integrableOn_inner_of_memLp_top (huc : HasCompactSupport u) (huΩ : tsupport u ⊆ Ω)
    (hub : MemLp u ⊤ μ) {J : E → V} (hJ : LocallyIntegrableOn J Ω μ) :
    IntegrableOn (fun x ↦ ⟪u x, J x⟫_ℝ) Ω μ := by
  have hK : IntegrableOn (fun x ↦ ⟪u x, J x⟫_ℝ) (tsupport u) μ :=
    memLp_one_iff_integrable.1 <| (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).memLp_of_bilin 1
      (hub.restrict _) (memLp_one_iff_integrable.2
        (hJ.integrableOn_compact_subset huΩ huc.isCompact))
  refine hK.of_ae_sdiff_eq_zero Ω.isOpen.measurableSet.nullMeasurableSet (.of_forall fun x hx ↦ ?_)
  rw [image_eq_zero_of_notMem_tsupport hx.2, inner_zero_left]

/-- If `u` has compact support in `Ω`, then a weak derivative of `u` that is locally `Lˢ` on `Ω`
lies in `Lˢ(Ω)`. -/
theorem HasWeakFDerivOn.memLp_restrict_of_memLpLoc {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {u : E → W} {Du : E → E →L[ℝ] W} (hu : HasWeakFDerivOn μ Ω u Du)
    (huc : HasCompactSupport u) (huΩ : tsupport u ⊆ Ω) (hDu : MemLpLoc s Ω Du μ) :
    MemLp Du s (μ.restrict Ω) := by
  have hK := (memLp_indicator_iff_restrict (μ := μ) (p := s) (f := Du)
    (isClosed_tsupport u).measurableSet.nullMeasurableSet).2
      (memLpLoc_iff.1 hDu _ huΩ huc.isCompact)
  refine (hK.restrict Ω).ae_eq ?_
  filter_upwards [hu.ae_eq_zero_of_notMem_tsupport] with x hx
  by_cases hxK : x ∈ tsupport u
  · rw [indicator_of_mem hxK]
  · rw [indicator_of_notMem hxK, hx hxK]

/-- Let `u` have compact support in `Ω` and a weak derivative `Du ∈ Lˢ(Ω)`. Then the pairing of
`Du c` with every field locally in the conjugate exponent on `Ω` is integrable. -/
theorem HasWeakFDerivOn.integrableOn_inner_apply (hu : HasWeakFDerivOn μ Ω u Du)
    (huc : HasCompactSupport u) (huΩ : tsupport u ⊆ Ω) [Fact (1 ≤ s)]
    (hDu : MemLp Du s (μ.restrict Ω)) {G : E → V} (hG : MemLpLoc s.conjExponent Ω G μ) (c : E) :
    IntegrableOn (fun x ↦ ⟪Du x c, G x⟫_ℝ) Ω μ := by
  have : ENNReal.HolderConjugate s s.conjExponent := .conjExponent Fact.out
  have hK : IntegrableOn (fun x ↦ ⟪Du x c, G x⟫_ℝ) (tsupport u) μ :=
    memLp_one_iff_integrable.1 <| (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).memLp_of_bilin 1
      ((hDu.mono_measure (Measure.restrict_mono huΩ le_rfl)).continuousLinearMap_comp
        (ContinuousLinearMap.apply ℝ V c)) (memLpLoc_iff.1 hG _ huΩ huc.isCompact)
  refine hK.of_ae_sdiff_eq_zero Ω.isOpen.measurableSet.nullMeasurableSet ?_
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1
    (hu.ae_apply_eq_zero_of_notMem_tsupport c)] with x hx hxΩ
  rw [hx hxΩ.1 hxΩ.2, inner_zero_left]

variable [HasContDiffBump E] [μ.IsAddHaarMeasure]

/-- **A weak equation in divergence form may be tested with bounded Sobolev fields.** Let
`-∑ i, ∂_{v i} (G i) = J` hold on `Ω` in the sense of distributions, where the `G i` are locally in
the exponent conjugate to `s` and `J` is locally integrable. Then

`∑ i, ∫_Ω ⟪Du (v i), G i⟫ = ∫_Ω ⟪u, J⟫`

for every bounded `u` with compact support in `Ω` and a weak derivative `Du ∈ Lˢ(Ω)`. -/
theorem HasWeakFDerivOn.sum_setIntegral_inner_eq_of_forall_testFunction [CompleteSpace V]
    {ι : Type*} [Fintype ι] {v : ι → E} {G : ι → E → V} {J : E → V} [Fact (1 ≤ s)]
    (hG : ∀ i, MemLpLoc s.conjExponent Ω (G i) μ) (hJ : LocallyIntegrableOn J Ω μ)
    (h : ∀ η : 𝓓(Ω, V), ∑ i, ∫ x in Ω, ⟪fderiv ℝ (η : E → V) x (v i), G i x⟫_ℝ ∂μ =
      ∫ x in Ω, ⟪η x, J x⟫_ℝ ∂μ)
    (hu : HasWeakFDerivOn μ Ω u Du) (huc : HasCompactSupport u) (huΩ : tsupport u ⊆ Ω)
    (hub : MemLp u ⊤ μ) (hDu : MemLp Du s (μ.restrict Ω)) :
    ∑ i, ∫ x in Ω, ⟪Du x (v i), G i x⟫_ℝ ∂μ = ∫ x in Ω, ⟪u x, J x⟫_ℝ ∂μ := by
  obtain ⟨K, hKc, hKm, hKΩ, huK, ρ, φ, hρ, hφ, hφs, hderiv⟩ :=
    hu.exists_seq_testFunction_convolution_normed huc huΩ hub le_top hDu Fact.out
  have hΩm : NullMeasurableSet (Ω : Set E) μ := Ω.isOpen.measurableSet.nullMeasurableSet
  -- The integrands vanish off `K`, so the integrals over `Ω` are integrals over `K`.
  have hL (i : ι) : ∫ x in Ω, ⟪Du x (v i), G i x⟫_ℝ ∂μ = ∫ x in K, ⟪Du x (v i), G i x⟫_ℝ ∂μ := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩm hKΩ ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1
      (hu.ae_apply_eq_zero_of_notMem_tsupport (v i))] with x hx hxΩ
    rw [hx hxΩ.1 fun h' ↦ hxΩ.2 (huK h'), inner_zero_left]
  have hR : ∫ x in Ω, ⟪u x, J x⟫_ℝ ∂μ = ∫ x in K, ⟪u x, J x⟫_ℝ ∂μ :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩm hKΩ (.of_forall fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hx.2 (huK h'), inner_zero_left])
  simp only [hL, hR]
  -- The equation tested with the mollifications of `u`, as integrals over the whole space.
  have hφh (n : ℕ) : ∫ x, ⟪φ n x, J x⟫_ℝ ∂μ =
      ∑ i, ∫ x, ⟪fderiv ℝ (φ n : E → V) x (v i), G i x⟫_ℝ ∂μ := by
    have hout {x : E} (hx : x ∉ (Ω : Set E)) : x ∉ tsupport (φ n : E → V) :=
      fun h' ↦ hx ((φ n).tsupport_subset h')
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E)) fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hout hx), inner_zero_left], ← h (φ n)]
    refine Finset.sum_congr rfl fun i _ ↦ setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx ↦ ?_
    rw [fderiv_of_notMem_tsupport ℝ (hout hx), zero_apply, inner_zero_left]
  -- Pass to the limit.
  exact tendsto_nhds_unique (tendsto_finsetSum _ fun i _ ↦
      tendsto_integral_inner_fderiv_mollify hKm hKΩ hρ hφs hderiv hDu (v i)
        (memLpLoc_iff.1 (hG i) K hKΩ hKc))
    ((tendsto_integral_inner_mollify hKm hρ hφ hφs hub
      (hJ.integrableOn_compact_subset hKΩ hKc)).congr hφh)

end TauCeti
