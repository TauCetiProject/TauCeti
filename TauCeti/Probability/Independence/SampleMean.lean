/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.IdentDistrib
import TauCeti.Probability.Independence.RelativeCondExp

/-!
# The sample mean and independent information

Let `ξ i`, `i ∈ ι`, be finitely many random variables with values in a real normed space, and let
`M` be a measurable function almost everywhere equal to their mean `(card ι)⁻¹ ∑ i, ξ i`. If the
pairs `(ξ j, M)` all have the same joint law and one coordinate is σ-integrable with respect to
`σ(M)`, then `𝔼(ξ j | σ(M)) = M` for every `j` (`Filter.EventuallyEq.isRelativeCondExp_sampleMean`).

Conditioning in addition on information that is independent of the pair `(ξ j, M)` changes nothing:
if `m₂` is a sub-σ-algebra of the ambient σ-algebra that is independent of this pair, then

`𝔼(ξ j | σ(M) ⊔ m₂) = M`

(`Filter.EventuallyEq.isRelativeCondExp_sampleMean_sup_of_indep`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.6, 2.6.36–2.6.39 (independence and the sample mean for σ-integrable
  functions).
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

/-- **A coordinate conditions to the sample mean, also given independent information.** Let `ξ i`,
`i ∈ ι`, be finitely many functions, let `M` be a measurable function almost everywhere equal to
their mean `(card ι)⁻¹ ∑ i, ξ i`, and suppose that every pair `(ξ i, M)` has the same joint law as
`(ξ i₀, M)`, where `ξ i₀` is σ-integrable with respect to `σ(M)`. If `m₂` is a sub-σ-algebra of the
ambient σ-algebra that is independent of the pair `(ξ j, M)`, then `M` is a relative conditional
expectation of `ξ j` given `σ(M) ⊔ m₂`. -/
theorem _root_.Filter.EventuallyEq.isRelativeCondExp_sampleMean_sup_of_indep {Ω E ι : Type*}
    {m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [mE : MeasurableSpace E] [BorelSpace E] [Fintype ι] {ξ : ι → Ω → E} {M : Ω → E}
    {hm : mE.comap M ≤ mΩ}
    (hMξ : M =ᵐ[μ] (Fintype.card ι : ℝ)⁻¹ • ∑ i, ξ i) {i₀ : ι}
    (hlaw : ∀ i, IdentDistrib (fun ω ↦ (ξ i ω, M ω)) (fun ω ↦ (ξ i₀ ω, M ω)) μ μ)
    (hi₀ : SigmaIntegrable (mE.comap M) (ξ i₀) μ) {j : ι}
    (hind : Indep (.comap (fun ω ↦ (ξ j ω, M ω)) inferInstance) m₂ μ) (h₂ : m₂ ≤ mΩ) :
    IsRelativeCondExp (sup_le hm h₂) μ (ξ j) M := by
  obtain ⟨hσ, h⟩ := hMξ.isRelativeCondExp_sampleMean (hm := hm) hlaw hi₀ j
  rw [Prod.instMeasurableSpace, MeasurableSpace.comap_prodMk] at hind
  exact h.sup_of_indep_comap_sup hσ .rfl hind h₂

end TauCeti
