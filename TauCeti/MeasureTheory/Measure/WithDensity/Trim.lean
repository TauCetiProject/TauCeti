/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Weights measurable for a sub-σ-algebra

Let `m ≤ m0` be a sub-σ-algebra. If `μ` is σ-finite on `m`, there is an everywhere positive
`m`-measurable weight with arbitrarily small integral
(`MeasureTheory.exists_pos_lintegral_lt_of_sigmaFinite_trim`), and weighting `μ` by a finite
`m`-measurable density keeps it σ-finite on `m`
(`MeasureTheory.Measure.sigmaFinite_trim_withDensity`). A function with finite Lebesgue integral has
arbitrarily small integral off some `m`-measurable set of finite measure
(`MeasureTheory.exists_setLIntegral_compl_lt_of_sigmaFinite_trim`), the `m`-measurable form of
Mathlib's `exists_setLIntegral_compl_lt`. Comparing two measures on the sets of `m` compares their
integrals of every `m`-measurable function
(`MeasureTheory.lintegral_le_lintegral_of_forall_measure_le`), and comparing two densities on the
sets of `m` compares their integrals against every `m`-measurable multiplier
(`MeasureTheory.lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le`), with no σ-finiteness of
`μ` on `m`. Likewise, if a measure `ν` on a product `T × α` is compared with the masses `∫_A g dμ`
on the rectangles `S ×ˢ A` with `A` in `m`, for a fixed `S`, then the comparison holds with an
`m`-measurable weight
(`MeasureTheory.setLIntegral_mul_le_setLIntegral_prod_of_forall_setLIntegral_le`,
`MeasureTheory.setLIntegral_mul_eq_setLIntegral_prod_of_forall_setLIntegral_eq`). If `X` is an
`m`-measurable density of `μ` with respect to `ν` on `m`, lower integrals of `m`-measurable
functions against `μ` over `m`-measurable sets are lower integrals against `ν` weighted by `X`
(`MeasureTheory.setLIntegral_eq_setLIntegral_mul_of_forall_setLIntegral_eq`).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {α : Type*} {m m0 : MeasurableSpace α}

/-- If `μ` is σ-finite on a sub-σ-algebra `m`, there is an everywhere positive `m`-measurable
function with arbitrarily small integral. -/
theorem exists_pos_lintegral_lt_of_sigmaFinite_trim (hm : m ≤ m0) (μ : Measure α)
    [SigmaFinite (μ.trim hm)] {ε : ℝ≥0∞} (ε0 : ε ≠ 0) :
    ∃ w : α → ℝ≥0, (∀ x, 0 < w x) ∧ Measurable[m] w ∧ ∫⁻ x, w x ∂μ < ε := by
  obtain ⟨w, hpos, hmeas, hlt⟩ :=
    @exists_pos_lintegral_lt_of_sigmaFinite α m (μ.trim hm) _ ε ε0
  refine ⟨w, hpos, hmeas, ?_⟩
  rwa [← lintegral_trim hm hmeas.coe_nnreal_ennreal]

/-- An `m`-measurable finite density preserves σ-finiteness on `m`. -/
theorem Measure.sigmaFinite_trim_withDensity {hm : m ≤ m0} {μ : Measure α}
    [SigmaFinite (μ.trim hm)] {ρ : α → ℝ≥0} (hρm : Measurable[m] ρ) :
    SigmaFinite ((μ.withDensity fun x ↦ ρ x).trim hm) := by
  rw [trim_withDensity hm hρm.coe_nnreal_ennreal]
  infer_instance

/-- If `μ` is σ-finite on a sub-σ-algebra `m` and `F` has finite integral, then `F` has
arbitrarily small integral off some `m`-measurable set of finite measure. -/
theorem exists_setLIntegral_compl_lt_of_sigmaFinite_trim (hm : m ≤ m0) {μ : Measure α}
    [SigmaFinite (μ.trim hm)] {F : α → ℝ≥0∞} (hF : ∫⁻ x, F x ∂μ ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s, MeasurableSet[m] s ∧ μ s < ∞ ∧ ∫⁻ x in sᶜ, F x ∂μ < ε := by
  set S := spanningSets (μ.trim hm)
  have hS (n : ℕ) : MeasurableSet[m] (S n) := measurableSet_spanningSets _ n
  -- The finite measure `μ.withDensity F` of the complements of the spanning sets tends to zero.
  have hlim : Tendsto (fun n ↦ μ.withDensity F (S n)ᶜ) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := μ.withDensity F)
      (fun n ↦ (hm _ (hS n)).compl.nullMeasurableSet)
      (fun _ _ hij ↦ compl_subset_compl.2 (monotone_spanningSets _ hij))
      ⟨0, by rw [withDensity_apply _ (hm _ (hS 0)).compl]
             exact ne_top_of_le_ne_top hF (setLIntegral_le_lintegral _ _)⟩
    rwa [← compl_iUnion, iUnion_spanningSets, compl_univ, measure_empty] at this
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε))).exists
  refine ⟨S n, hS n, ?_, by rwa [withDensity_apply _ (hm _ (hS n)).compl] at hn⟩
  rw [← trim_measurableSet_eq hm (hS n)]
  exact measure_spanningSets_lt_top _ n

/-- If `μ s ≤ ν s` for every set `s` of a sub-σ-algebra `m`, then the integral against `μ` of an
`m`-measurable function is at most its integral against `ν`. -/
theorem lintegral_le_lintegral_of_forall_measure_le (hm : m ≤ m0) {μ ν : Measure α}
    (hμν : ∀ s, MeasurableSet[m] s → μ s ≤ ν s) {f : α → ℝ≥0∞} (hf : Measurable[m] f) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν := by
  rw [← lintegral_trim hm hf, ← lintegral_trim hm hf]
  refine lintegral_mono' (Measure.le_iff.2 fun s hs ↦ ?_) le_rfl
  rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs]
  exact hμν s hs

/-- If the integral of `f` is at most that of `g` over every `m`-measurable set, the same
holds after multiplying both by an `m`-measurable weight. Neither σ-finiteness of `μ` on `m`
nor finiteness of the integrals is needed. -/
theorem lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le (hm : m ≤ m0) {μ : Measure α}
    {f g h : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hh : Measurable[m] h)
    (hfg : ∀ s, MeasurableSet[m] s → ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in s, g x ∂μ) :
    ∫⁻ x, h x * f x ∂μ ≤ ∫⁻ x, h x * g x ∂μ := by
  -- Both sides are integrals of `h` against the measures with densities `f` and `g`.
  have key (k : α → ℝ≥0∞) (hk : AEMeasurable k μ) :
      ∫⁻ x, h x * k x ∂μ = ∫⁻ x, h x ∂μ.withDensity k := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hk (hh.mono hm le_rfl).aemeasurable]
    simp only [Pi.mul_apply, mul_comm]
  rw [key f hf, key g hg]
  refine lintegral_le_lintegral_of_forall_measure_le hm (fun s hs ↦ ?_) hh
  rw [withDensity_apply _ (hm s hs), withDensity_apply _ (hm s hs)]
  exact hfg s hs

/-- If a measure `ν` on a product dominates the masses `∫_A g dμ` on the rectangles `S ×ˢ A` with
`A` in a sub-σ-algebra `m`, the same holds with an `m`-measurable weight `f`: the integral of `f g`
over `A` is at most the integral of `f` against `ν` over `S ×ˢ A`. -/
theorem setLIntegral_mul_le_setLIntegral_prod_of_forall_setLIntegral_le {T : Type*}
    [MeasurableSpace T] (hm : m ≤ m0) {μ : Measure α} {ν : Measure (T × α)} {S : Set T}
    {f g : α → ℝ≥0∞} (hg : AEMeasurable g μ) (hf : Measurable[m] f)
    (hν : ∀ s, MeasurableSet[m] s → ∫⁻ x in s, g x ∂μ ≤ ν (S ×ˢ s)) {A : Set α}
    (hA : MeasurableSet[m] A) :
    ∫⁻ x in A, f x * g x ∂μ ≤ ∫⁻ q in S ×ˢ A, f q.2 ∂ν := by
  have hf' : Measurable f := hf.mono hm le_rfl
  simp_rw [mul_comm (f _)]
  rw [← lintegral_map hf' measurable_snd]
  refine (lintegral_withDensity_eq_lintegral_mul₀ hg.restrict hf'.aemeasurable).symm.trans_le
    (lintegral_le_lintegral_of_forall_measure_le hm (fun s hs ↦ ?_) hf)
  rw [withDensity_apply _ (hm s hs), Measure.restrict_restrict (hm s hs),
    Measure.map_snd_restrict_prod_apply _ _ _ (hm s hs)]
  exact hν _ (hs.inter hA)

/-- If a measure `ν` on a product gives the rectangles `S ×ˢ A`, with `A` in a sub-σ-algebra `m`,
the masses `∫_A g dμ`, the same holds with an `m`-measurable weight `f`: the integral of `f g` over
`A` is the integral of `f` against `ν` over `S ×ˢ A`. -/
theorem setLIntegral_mul_eq_setLIntegral_prod_of_forall_setLIntegral_eq {T : Type*}
    [MeasurableSpace T] (hm : m ≤ m0) {μ : Measure α} {ν : Measure (T × α)} {S : Set T}
    {f g : α → ℝ≥0∞} (hg : AEMeasurable g μ) (hf : Measurable[m] f)
    (hν : ∀ s, MeasurableSet[m] s → ν (S ×ˢ s) = ∫⁻ x in s, g x ∂μ) {A : Set α}
    (hA : MeasurableSet[m] A) :
    ∫⁻ x in A, f x * g x ∂μ = ∫⁻ q in S ×ˢ A, f q.2 ∂ν := by
  have hf' : Measurable f := hf.mono hm le_rfl
  refine (setLIntegral_mul_le_setLIntegral_prod_of_forall_setLIntegral_le hm hg hf
    (fun s hs ↦ (hν s hs).ge) hA).antisymm ?_
  simp_rw [mul_comm (f _)]
  rw [← lintegral_map hf' measurable_snd]
  refine (lintegral_le_lintegral_of_forall_measure_le hm (fun s hs ↦ ?_) hf).trans_eq
    (lintegral_withDensity_eq_lintegral_mul₀ hg.restrict hf'.aemeasurable)
  rw [withDensity_apply _ (hm s hs), Measure.restrict_restrict (hm s hs),
    Measure.map_snd_restrict_prod_apply _ _ _ (hm s hs)]
  exact (hν _ (hs.inter hA)).le

/-- If `X` is an `m`-measurable density of `μ` with respect to `ν` on a sub-σ-algebra `m`, then
the lower integral against `μ` of an `m`-measurable function over an `m`-measurable set is its
lower integral against `ν` weighted by `X`. -/
theorem setLIntegral_eq_setLIntegral_mul_of_forall_setLIntegral_eq (hm : m ≤ m0)
    {μ ν : Measure α} {X : α → ℝ≥0∞} (hXm : Measurable[m] X)
    (hX : ∀ s, MeasurableSet[m] s → μ s = ∫⁻ x in s, X x ∂ν) {f : α → ℝ≥0∞}
    (hf : Measurable[m] f) {s : Set α} (hs : MeasurableSet[m] s) :
    ∫⁻ x in s, f x ∂μ = ∫⁻ x in s, f x * X x ∂ν := by
  have htrim : μ.trim hm = (ν.trim hm).withDensity X := by
    refine @Measure.ext α m _ _ fun t ht ↦ ?_
    rw [trim_measurableSet_eq _ ht, withDensity_apply _ ht, hX t ht, setLIntegral_trim _ hXm ht]
  rw [← setLIntegral_trim hm hf hs, htrim, setLIntegral_withDensity_eq_setLIntegral_mul _ hXm hf hs,
    setLIntegral_trim hm (hXm.mul hf) hs]
  simp_rw [Pi.mul_apply, mul_comm]

end MeasureTheory
