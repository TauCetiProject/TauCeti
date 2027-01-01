/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Independence.RelativeCondExp

/-!
# Relative conditional expectations and equality of joint laws

Let `Y` be a random variable and `m` a σ-algebra of events determined by `Y`, that is
`m ≤ σ(Y)`. Every `m`-measurable event is `{Y ∈ B}` for a measurable `B`, so if `(f, Y)` and
`(f', Y)` have the same joint law, then `f` and `f'` are integrable on the same `m`-measurable
events, with the same integrals there. Hence they have the same `m`-measurable covers on which
they are integrable (`TauCeti.SigmaIntegrable.of_identDistrib`) and the same relative conditional
expectations (`TauCeti.IsRelativeCondExp.of_identDistrib`). The measure is arbitrary.

The main application is to the sample mean. Let `ξ i`, `i ∈ ι`, be finitely many random variables
with mean `M = (card ι)⁻¹ ∑ ξ i`, and suppose that the pairs `(ξ j, M)` all have the same joint
law. If one coordinate is σ-integrable with respect to `σ(M)`, then so is every coordinate, and

`𝔼(ξ j | σ(M)) = M` for every `j`

(`TauCeti.isRelativeCondExp_sampleMean`). Indeed, every coordinate has the integral of `ξ j` over
each event `{M ∈ B}` on which `ξ j` is integrable, and these integrals sum to the integral of
`(card ι) • M`. No finiteness of the measure is needed, and `σ(M)` need not be σ-finite for it.
The joint-law hypothesis holds for exchangeable families
(`TauCeti.Probability.ExchangeableFamily.identDistrib_prod_sampleMean`).

Conditioning on more information that is independent of the pair `(ξ j, M)` changes nothing: if `m₂`
is such a σ-algebra, then `𝔼(ξ j | σ(M) ⊔ m₂) = M`
(`TauCeti.isRelativeCondExp_sampleMean_sup_of_indep`).

## Main results

* `TauCeti.SigmaIntegrable.of_identDistrib`: σ-integrability with respect to `m ≤ σ(Y)` depends
  only on the joint law with `Y`.
* `TauCeti.IsRelativeCondExp.of_identDistrib`: so do relative conditional expectations with
  respect to `m`.
* `TauCeti.isRelativeCondExp_sampleMean`: if every coordinate has the same joint law with the
  sample mean `M`, then `M` is a relative conditional expectation of every coordinate given
  `σ(M)`.
* `TauCeti.isRelativeCondExp_sampleMean_sup_of_indep`: this remains true for the coordinate `ξ j`
  when a σ-algebra independent of `(ξ j, M)` is adjoined to `σ(M)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.6, 2.6.36–2.6.39 (independence and the sample mean for σ-integrable
  functions).
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Chapter 8
  (conditional expectations).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {Ω β E : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} {mβ : MeasurableSpace β}
  [NormedAddCommGroup E] [mE : MeasurableSpace E] [BorelSpace E] {Y : Ω → β} {f f' g : Ω → E}

/-- **σ-integrability depends only on the joint law with the conditioning variable.** If every
`m`-measurable event is of the form `{Y ∈ B}` (that is, `m ≤ σ(Y)`) and `(f, Y)` and `(f', Y)` have
the same joint law, then `f'` is σ-integrable with respect to `m` whenever `f` is, with the same
`m`-measurable cover. -/
theorem SigmaIntegrable.of_identDistrib (hmY : m ≤ mβ.comap Y)
    (h : IdentDistrib (fun ω ↦ (f ω, Y ω)) (fun ω ↦ (f' ω, Y ω)) μ μ)
    (hf : SigmaIntegrable m f μ) : SigmaIntegrable m f' μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := sigmaIntegrable_def.1 hf
  refine sigmaIntegrable_def.2 ⟨A, hA, hAU, fun n ↦ ?_⟩
  obtain ⟨B, hB, hBA⟩ := hmY _ (hA n)
  have hfAn := hfA n
  rw [← hBA] at hfAn ⊢
  exact (h.integrableOn_preimage_iff hB).1 hfAn

/-- **Relative conditional expectations depend only on the joint law with the conditioning
variable.** If every `m`-measurable event is of the form `{Y ∈ B}` (that is, `m ≤ σ(Y)`) and
`(f, Y)` and `(f', Y)` have the same joint law, then every relative conditional expectation of
`f` with respect to `m` is one of `f'`. -/
theorem IsRelativeCondExp.of_identDistrib [NormedSpace ℝ E] {hm : m ≤ m0} (hmY : m ≤ mβ.comap Y)
    (h : IdentDistrib (fun ω ↦ (f ω, Y ω)) (fun ω ↦ (f' ω, Y ω)) μ μ)
    (hg : IsRelativeCondExp hm μ f g) : IsRelativeCondExp hm μ f' g := by
  refine ⟨hg.exists_finStronglyMeasurable_trim_ae_eq, fun s hs hf's hgs ↦ ?_⟩
  obtain ⟨B, hB, rfl⟩ := hmY s hs
  rw [hg.setIntegral_eq hs ((h.integrableOn_preimage_iff hB).2 hf's) hgs,
    h.setIntegral_preimage_eq hB]

/-- **Each coordinate conditions to the sample mean.** Let `ξ i`, `i ∈ ι`, be finitely many
functions with mean `M = (card ι)⁻¹ ∑ i, ξ i`, and suppose that every pair `(ξ j, M)` has the same
joint law as `(ξ i₀, M)`. If `ξ i₀` is σ-integrable with respect to `σ(M)`, then every
coordinate `ξ j` is σ-integrable with respect to `σ(M)` and `M` is a relative conditional
expectation of `ξ j` given `σ(M)`. The measure is arbitrary. -/
theorem isRelativeCondExp_sampleMean [NormedSpace ℝ E] {ι : Type*} [Fintype ι] {ξ : ι → Ω → E}
    {M : Ω → E} {hm : mE.comap M ≤ m0} (hM : AEStronglyMeasurable M μ)
    (hMξ : M = (Fintype.card ι : ℝ)⁻¹ • ∑ i, ξ i) {i₀ : ι}
    (hlaw : ∀ j, IdentDistrib (fun ω ↦ (ξ j ω, M ω)) (fun ω ↦ (ξ i₀ ω, M ω)) μ μ)
    (hi₀ : SigmaIntegrable (mE.comap M) (ξ i₀) μ) (j : ι) :
    SigmaIntegrable (mE.comap M) (ξ j) μ ∧ IsRelativeCondExp hm μ (ξ j) M := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i₀⟩).ne'
  -- Every coordinate has the same integrability and integrals on the events `{M ∈ B}` as `ξ j`.
  have hlaw' (i : ι) := (hlaw i).trans (hlaw j).symm
  -- On a set on which every coordinate is integrable, so is `M`.
  have hMint {s : Set Ω} (hξs : ∀ i, IntegrableOn (ξ i) s μ) : IntegrableOn M s μ := by
    have := (integrable_finsetSum Finset.univ fun i _ ↦ hξs i).smul (Fintype.card ι : ℝ)⁻¹
    rw [hMξ, IntegrableOn]
    simpa only [Finset.sum_fn] using this
  -- `M` is σ-integrable with respect to `σ(M)`, with the cover of `ξ i₀`.
  have hMσ : SigmaIntegrable (mE.comap M) M μ := by
    obtain ⟨A, hA, hAU, hξA⟩ := sigmaIntegrable_def.1 hi₀
    refine sigmaIntegrable_def.2 ⟨A, hA, hAU, fun n ↦ hMint fun i ↦ ?_⟩
    obtain ⟨B, hB, hBA⟩ := hA n
    rw [← hBA]
    exact ((hlaw i).integrableOn_preimage_iff hB).2 (hBA ▸ hξA n)
  refine ⟨hi₀.of_identDistrib le_rfl (hlaw j).symm,
    (hMσ.isRelativeCondExp_self (hm := hm) hM.comap_self).exists_finStronglyMeasurable_trim_ae_eq,
    fun s hs hξs _ ↦ ?_⟩
  obtain ⟨B, hB, rfl⟩ := hs
  have hξB (i : ι) : IntegrableOn (ξ i) (M ⁻¹' B) μ :=
    ((hlaw' i).integrableOn_preimage_iff hB).2 hξs
  -- The integral of `M` is the average of the integrals of the coordinates, which all agree.
  calc ∫ x in M ⁻¹' B, M x ∂μ
      = ∫ x in M ⁻¹' B, (Fintype.card ι : ℝ)⁻¹ • ∑ i, ξ i x ∂μ := by
        refine setIntegral_congr_fun (hm _ ⟨B, hB, rfl⟩) fun x _ ↦ ?_
        rw [hMξ]
        simp only [Pi.smul_apply, Finset.sum_apply]
    _ = (Fintype.card ι : ℝ)⁻¹ • ∑ i, ∫ x in M ⁻¹' B, ξ i x ∂μ := by
        rw [integral_smul, integral_finsetSum _ fun i _ ↦ hξB i]
    _ = ∫ x in M ⁻¹' B, ξ j x ∂μ := by
        simp_rw [(hlaw' _).setIntegral_preimage_eq hB, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hcard]

/-- **A coordinate conditions to the sample mean, also given independent information.** Let `ξ i`,
`i ∈ ι`, be finitely many functions with mean `M = (card ι)⁻¹ ∑ i, ξ i`, and suppose that every
pair `(ξ i, M)` has the same joint law as `(ξ i₀, M)`, where `ξ i₀` is σ-integrable with respect to
`σ(M)`. If `m₂` is independent of the pair `(ξ j, M)`, then `M` is a relative conditional
expectation of `ξ j` given `σ(M) ⊔ m₂`. -/
theorem isRelativeCondExp_sampleMean_sup_of_indep [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
    {ξ : ι → Ω → E} {M : Ω → E} {hm : mE.comap M ≤ m0} (hM : AEStronglyMeasurable M μ)
    (hMξ : M = (Fintype.card ι : ℝ)⁻¹ • ∑ i, ξ i) {i₀ : ι}
    (hlaw : ∀ i, IdentDistrib (fun ω ↦ (ξ i ω, M ω)) (fun ω ↦ (ξ i₀ ω, M ω)) μ μ)
    (hi₀ : SigmaIntegrable (mE.comap M) (ξ i₀) μ) {j : ι} {m₂ : MeasurableSpace Ω}
    (hind : Indep (.comap (fun ω ↦ (ξ j ω, M ω)) inferInstance) m₂ μ) (h₂ : m₂ ≤ m0) :
    IsRelativeCondExp (sup_le hm h₂) μ (ξ j) M :=
  have ⟨hσ, h⟩ := isRelativeCondExp_sampleMean (hm := hm) hM hMξ hlaw hi₀ j
  h.sup_of_indep_comap_prodMk hσ .rfl hind h₂

end TauCeti
