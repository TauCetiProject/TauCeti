/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.IdentDistrib
public import TauCeti.Probability.Exchangeability.Family
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.Probability.Exchangeability.IID
import TauCeti.Probability.IdentDistrib.Basic

/-!
# The sample mean of an exchangeable family

Let `ξ i`, `i ∈ ι`, be a finite exchangeable family of almost everywhere measurable functions with
values in a real normed space `E`, and let `M = (card ι)⁻¹ ∑ i, ξ i` be its sample mean. Suppose
that one coordinate is almost everywhere strongly measurable; then all are, since they have the same
law (`TauCeti.Probability.ExchangeableFamily.identDistrib_coord`).

Swapping two coordinates `i` and `j` preserves the joint law of the family and fixes `M`, so
`(ξ i, M)` and `(ξ j, M)` have the same law
(`TauCeti.Probability.ExchangeableFamily.identDistrib_prod_sampleMean`). Consequently each
coordinate conditions to the mean,

`𝔼(ξ j | σ(M)) = M`,

as soon as `M` is measurable and one coordinate is σ-integrable with respect to `σ(M)`. Here `M` may
be replaced by any measurable function that is almost everywhere equal to it
(`TauCeti.Probability.ExchangeableFamily.isRelativeCondExp_sampleMean`); this applies in
particular to i.i.d. families (`ProbabilityTheory.iIndepFun.isRelativeCondExp_sampleMean`).

The space `E` need not be separable, and then addition need not be measurable for the product
σ-algebra on `ι → E`. Strongly measurable representatives of the coordinates take values in the
closure `S` of the union of their ranges, which is separable, so the sample mean is a measurable
function of the coordinates as elements of `S`; the joint law of the family in `ι → S` is determined
by its law in `ι → E`, since the inclusion is a measurable embedding.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.6, 2.6.36–2.6.39 (independence and the sample mean for σ-integrable
  functions).
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace TauCeti.Probability

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [mE : MeasurableSpace E] [BorelSpace E] [Fintype ι] {ξ : ι → Ω → E}

/-- **Every coordinate of an exchangeable family has the same joint law with the sample mean.**
For a finite exchangeable family of almost everywhere measurable functions with values in a real
normed space, one of which, `ξ i`, is almost everywhere strongly measurable, the pairs `(ξ i, M)`
and `(ξ j, M)` are identically distributed for every `j`, where `M = (card ι)⁻¹ ∑ k, ξ k`. The space
need not be separable, and the measure is arbitrary. -/
theorem ExchangeableFamily.identDistrib_prod_sampleMean (h : ExchangeableFamily μ ξ)
    (hξ : ∀ k, AEMeasurable (ξ k) μ) {i : ι} (hi : AEStronglyMeasurable (ξ i) μ) (j : ι) :
    IdentDistrib (fun ω ↦ (ξ i ω, (Fintype.card ι : ℝ)⁻¹ • ∑ k, ξ k ω))
      (fun ω ↦ (ξ j ω, (Fintype.card ι : ℝ)⁻¹ • ∑ k, ξ k ω)) μ μ := by
  classical
  -- All coordinates have the law of `ξ i`, so they are almost everywhere strongly measurable.
  replace hξ (k : ι) : AEStronglyMeasurable (ξ k) μ :=
    (h.identDistrib_coord (hξ i) (hξ k)).aestronglyMeasurable_snd hi
  -- Replace the coordinates by strongly measurable representatives `η k`.
  obtain ⟨η, hη, hξη⟩ : ∃ η : ι → Ω → E, (∀ k, StronglyMeasurable (η k)) ∧ ∀ k, ξ k =ᵐ[μ] η k :=
    ⟨fun k ↦ (hξ k).mk (ξ k), fun k ↦ (hξ k).stronglyMeasurable_mk, fun k ↦ (hξ k).ae_eq_mk⟩
  replace h := h.congr hξη
  have hae : ∀ᵐ ω ∂μ, ∀ k, ξ k ω = η k ω := ae_all_iff.2 hξη
  -- The closure `S` of the union of their ranges is a separable closed set containing all values.
  set S : Set E := closure (⋃ k, range (η k))
  have hS : IsSeparable S := (isSeparable_iUnion.2 fun k ↦ (hη k).isSeparable_range).closure
  have : SecondCountableTopology S := hS.secondCountableTopology
  let ηS : ι → Ω → S := fun k ω ↦ ⟨η k ω, subset_closure (mem_iUnion.2 ⟨k, mem_range_self ω⟩)⟩
  have hηS (k : ι) : Measurable (ηS k) := (hη k).measurable.subtype_mk
  -- Enumerate `ι` by `e`. The inclusion `(Fin (card ι) → S) → (Fin (card ι) → E)` is a measurable
  -- embedding.
  let e := (Fintype.equivFin ι).symm
  have hV : MeasurableEmbedding (Pi.map fun _ : Fin (Fintype.card ι) ↦ ((↑) : S → E)) :=
    MeasurableEmbedding.piMap (fun _ ↦ .subtypeVal isClosed_closure.measurableSet)
      (toFinite _).countable
  -- Composing with the transposition `σ` of `i` and `j` preserves the law in `Fin (card ι) → S`.
  let σ := Equiv.swap i j
  have hlaw : μ.map (fun ω k ↦ ηS (e k) ω) = μ.map (fun ω k ↦ ηS (σ (e k)) ω) := by
    have hE := h.blockLaw_eq e (σ ∘ e) e.injective (σ.injective.comp e.injective)
    rw [blockLaw_def, blockLaw_def] at hE
    rw [← hV.comap_map (μ.map fun ω k ↦ ηS (e k) ω),
      ← hV.comap_map (μ.map fun ω k ↦ ηS (σ (e k)) ω),
      Measure.map_map hV.measurable (Measurable.of_eval fun k ↦ hηS (e k)),
      Measure.map_map hV.measurable (Measurable.of_eval fun k ↦ hηS (σ (e k)))]
    exact congrArg _ hE
  -- The coordinate `i` together with the mean is a continuous function on `Fin (card ι) → S`.
  let ψ : (Fin (Fintype.card ι) → S) → E × E :=
    fun z ↦ ((z (e.symm i) : E), (Fintype.card ι : ℝ)⁻¹ • ∑ k, (z k : E))
  have hψ : Measurable ψ := by
    have : BorelSpace (Fin (Fintype.card ι) → S) := Pi.borelSpace
    refine (measurable_subtypeVal.comp (measurable_pi_apply _)).prodMk ?_
    exact Continuous.measurable (by fun_prop)
  have hid : IdentDistrib (fun ω k ↦ ηS (e k) ω) (fun ω k ↦ ηS (σ (e k)) ω) μ μ :=
    ⟨(Measurable.of_eval fun k ↦ hηS (e k)).aemeasurable,
      (Measurable.of_eval fun k ↦ hηS (σ (e k))).aemeasurable, hlaw⟩
  refine (hid.comp hψ).congr ?_ ?_ <;> filter_upwards [hae] with ω hω
  · simp only [Function.comp_apply, ψ, ηS, Equiv.apply_symm_apply, hω,
      Equiv.sum_comp e fun k ↦ η k ω]
  · simp only [Function.comp_apply, ψ, ηS, σ, Equiv.apply_symm_apply, Equiv.swap_apply_left, hω,
      Equiv.sum_comp e fun k ↦ η (Equiv.swap i j k) ω,
      Equiv.sum_comp (Equiv.swap i j) fun k ↦ η k ω]

/-- **In an exchangeable family each coordinate conditions to the sample mean.** Let `ξ` be a
finite exchangeable family of almost everywhere measurable functions with values in a real normed
space, and let `M` be a measurable function almost everywhere equal to the sample mean
`(card ι)⁻¹ ∑ k, ξ k`. If one coordinate `ξ i₀` is σ-integrable with respect to `σ(M)`, then every
coordinate `ξ j` is σ-integrable with respect to `σ(M)` and `M` is a relative conditional
expectation of `ξ j` given `σ(M)`. The measure is arbitrary. -/
theorem ExchangeableFamily.isRelativeCondExp_sampleMean {M : Ω → E} {hm : mE.comap M ≤ mΩ}
    (h : ExchangeableFamily μ ξ) (hξ : ∀ i, AEMeasurable (ξ i) μ)
    (hMξ : M =ᵐ[μ] (Fintype.card ι : ℝ)⁻¹ • ∑ i, ξ i) {i₀ : ι}
    (hi₀ : SigmaIntegrable (mE.comap M) (ξ i₀) μ) (j : ι) :
    SigmaIntegrable (mE.comap M) (ξ j) μ ∧ IsRelativeCondExp hm μ (ξ j) M := by
  have hpair (k : ι) : (fun ω ↦ (ξ k ω, (Fintype.card ι : ℝ)⁻¹ • ∑ l, ξ l ω)) =ᵐ[μ]
      fun ω ↦ (ξ k ω, M ω) := by
    filter_upwards [hMξ] with ω hω
    simp only [hω, Pi.smul_apply, Finset.sum_apply]
  have hlaw (k : ι) := h.identDistrib_prod_sampleMean hξ hi₀.aestronglyMeasurable k
  exact hMξ.isRelativeCondExp_sampleMean
    (fun k ↦ (hlaw k).symm.congr (hpair k) (hpair i₀)) hi₀ j

/-- **In an i.i.d. family each coordinate conditions to the sample mean.** Let `ξ` be a finite
family of independent, identically distributed random variables with values in a real normed space,
and let `M` be a measurable function almost everywhere equal to the sample mean
`(card ι)⁻¹ ∑ k, ξ k`. If one coordinate `ξ i₀` is σ-integrable with respect to `σ(M)`, then every
coordinate `ξ j` is σ-integrable with respect to `σ(M)` and `M` is a relative conditional
expectation of `ξ j` given `σ(M)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.isRelativeCondExp_sampleMean {M : Ω → E}
    {hm : mE.comap M ≤ mΩ} (hind : iIndepFun ξ μ) {i₀ : ι}
    (hident : ∀ i, IdentDistrib (ξ i) (ξ i₀) μ μ)
    (hMξ : M =ᵐ[μ] (Fintype.card ι : ℝ)⁻¹ • ∑ i, ξ i)
    (hi₀ : SigmaIntegrable (mE.comap M) (ξ i₀) μ) (j : ι) :
    SigmaIntegrable (mE.comap M) (ξ j) μ ∧ IsRelativeCondExp hm μ (ξ j) M :=
  (MixedIID.of_iIndepFun_identDistrib_at i₀ hind hident).exchangeableFamily
    |>.isRelativeCondExp_sampleMean (fun i ↦ (hident i).aemeasurable_fst) hMξ hi₀ j

end TauCeti.Probability
