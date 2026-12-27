/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.ConditionalExpectation
public import TauCeti.Probability.Independence.Integration

/-!
# Deleting products of centered independent coordinates

Let `z` be a family of independent integrable scalar random variables, and consider finite sums
`∑ i, (∏ q ∈ A i, z q) • x i` of products of distinct coordinates with vector coefficients.
Conditioning on the coordinates with index in a set `S` keeps the products with `A i ⊆ S` and
deletes every product with a centered factor whose index is not in `S`
(`ProbabilityTheory.iIndepFun.condExp_finsetProd_smul`). Consequently, if the coordinates with index
outside `S` are centered, then deleting the products with `A i ⊄ S` contracts every extended `Lᵖ`
seminorm for `1 ≤ p ≤ ∞` (`ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_finsetProd_smul_le`). For
sets `A i` with one element these are statements about sums of independent coordinates. In general
the products need not be independent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.1 and its proof, pp. 26–27, for sums of independent coordinates.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω κ 𝕜 E : Type*} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω} {z : κ → Ω → 𝕜}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Conditioning a product of independent integrable coordinates on the coordinates with index in
`S` keeps the product when all its indices lie in `S`, and gives zero when one of the other factors
is centered. -/
theorem condExp_finsetProd_smul (hi : iIndepFun z μ) (hzm : ∀ q, Measurable (z q))
    (hz : ∀ q, Integrable (z q) μ) (S : Set κ) (A : Finset κ) [Decidable (↑A ⊆ S)]
    (h0 : ∀ q ∈ A, q ∉ S → ∫ ω, z q ω ∂μ = 0) (x : E) :
    μ[fun ω ↦ (∏ q ∈ A, z q ω) • x | ⨆ q ∈ S, MeasurableSpace.comap (z q) inferInstance] =ᵐ[μ]
      if ↑A ⊆ S then fun ω ↦ (∏ q ∈ A, z q ω) • x else 0 := by
  classical
  have := hi.isProbabilityMeasure
  have hm (q : κ) : MeasurableSpace.comap (z q) inferInstance ≤ mΩ := (hzm q).comap_le
  have hmeas {T : Set κ} {B : Finset κ} (hB : (B : Set κ) ⊆ T) :
      StronglyMeasurable[⨆ q ∈ T, MeasurableSpace.comap (z q) inferInstance]
        fun ω ↦ (∏ q ∈ B, z q ω) • x := by
    refine StronglyMeasurable.smul_const (Finset.stronglyMeasurable_fun_prod _ fun q hq ↦ ?_) x
    exact (Measurable.of_comap_le (le_iSup₂_of_le q (hB hq) le_rfl)).stronglyMeasurable
  have hint (B : Finset κ) : Integrable (fun ω ↦ (∏ q ∈ B, z q ω) • x) μ :=
    (hi.integrable_finsetProd B fun q _ ↦ hz q).smul_const x
  split_ifs with hAS
  · rw [condExp_of_stronglyMeasurable (iSup₂_le fun q _ ↦ hm q) (hmeas hAS) (hint A)]
  · obtain ⟨q, hqA, hqS⟩ := Set.not_subset.1 hAS
    -- First condition on all coordinates other than the deleted factor `z q`.
    have hle : ⨆ r ∈ S, MeasurableSpace.comap (z r) inferInstance ≤
        ⨆ r ∈ ({q}ᶜ : Set κ), MeasurableSpace.comap (z r) inferInstance :=
      biSup_mono fun r hr ↦ by rintro rfl; exact hqS hr
    have hle' : ⨆ r ∈ ({q}ᶜ : Set κ), MeasurableSpace.comap (z r) inferInstance ≤ mΩ :=
      iSup₂_le fun r _ ↦ hm r
    have hprod : (fun ω ↦ (∏ r ∈ A, z r ω) • x) =
        fun ω ↦ (ContinuousLinearMap.lsmul ℝ 𝕜 : 𝕜 →L[ℝ] E →L[ℝ] E) (z q ω)
          ((∏ r ∈ A.erase q, z r ω) • x) := by
      ext ω
      rw [ContinuousLinearMap.lsmul_apply, smul_smul, Finset.mul_prod_erase A (z · ω) hqA]
    have hzero : μ[fun ω ↦ (∏ r ∈ A, z r ω) • x |
        ⨆ r ∈ ({q}ᶜ : Set κ), MeasurableSpace.comap (z r) inferInstance] =ᵐ[μ] 0 := by
      have hind : Indep (MeasurableSpace.comap (z q) inferInstance)
          (⨆ r ∈ ({q}ᶜ : Set κ), MeasurableSpace.comap (z r) inferInstance) μ := by
        simpa using indep_iSup_of_disjoint hm hi.iIndep (S := {q}) (T := {q}ᶜ)
          disjoint_compl_right
      have hq := condExp_indep_eq (hm q) hle'
        (Measurable.of_comap_le le_rfl).stronglyMeasurable hind
      have hpull := condExp_bilin_of_aestronglyMeasurable_right
        (m := ⨆ r ∈ ({q}ᶜ : Set κ), MeasurableSpace.comap (z r) inferInstance)
        (ContinuousLinearMap.lsmul ℝ 𝕜 : 𝕜 →L[ℝ] E →L[ℝ] E)
        (hmeas (T := {q}ᶜ) (B := A.erase q)
          (by intro r hr; simpa using Finset.ne_of_mem_erase hr)).aestronglyMeasurable
        (by simpa only [hprod] using hint A) (hz q)
      rw [hprod]
      filter_upwards [hpull, hq] with ω h₁ h₂
      rw [h₁, h₂, h0 q hqA hqS]
      simp
    refine (condExp_condExp_of_le hle hle').symm.trans ((condExp_congr_ae hzero).trans ?_)
    rw [condExp_zero]

/-- **Deleting products of centered independent coordinates.** Deleting the products
`(∏ q ∈ A i, z q) • x i` with `A i ⊄ S` from a finite sum cannot increase an extended `Lᵖ` seminorm
for `1 ≤ p ≤ ∞`, if the factors with index outside `S` are centered. -/
theorem eLpNorm_finsetSum_finsetProd_smul_le {ι : Type*} (hi : iIndepFun z μ)
    (hz : ∀ q, Integrable (z q) μ) (S : Set κ) (A : ι → Finset κ) (t : Finset ι)
    [DecidablePred fun i ↦ ↑(A i) ⊆ S]
    (h0 : ∀ i ∈ t, ∀ q ∈ A i, q ∉ S → ∫ ω, z q ω ∂μ = 0) (x : ι → E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i ∈ t with ↑(A i) ⊆ S, (∏ q ∈ A i, z q ω) • x i) p μ ≤
      eLpNorm (fun ω ↦ ∑ i ∈ t, (∏ q ∈ A i, z q ω) • x i) p μ := by
  -- Pass to measurable representatives of the coordinates.
  let y (q : κ) : Ω → 𝕜 := (hz q).aemeasurable.mk (z q)
  have hzy (q : κ) : z q =ᵐ[μ] y q := (hz q).aemeasurable.ae_eq_mk
  have hprod (i : ι) : (fun ω ↦ (∏ q ∈ A i, z q ω) • x i) =ᵐ[μ]
      fun ω ↦ (∏ q ∈ A i, y q ω) • x i := by
    filter_upwards [(A i).eventually_all.2 fun q _ ↦ hzy q] with ω hω
    rw [Finset.prod_congr rfl hω]
  have hsum (u : Finset ι) : (fun ω ↦ ∑ i ∈ u, (∏ q ∈ A i, z q ω) • x i) =ᵐ[μ]
      ∑ i ∈ u, fun ω ↦ (∏ q ∈ A i, y q ω) • x i := by
    simpa only [Finset.sum_fn] using eventuallyEq_sum fun i _ ↦ hprod i
  have hiy : iIndepFun y μ := hi.congr hzy
  have hy (q : κ) : Integrable (y q) μ := (hz q).congr (hzy q)
  have hcond : μ[∑ i ∈ t, fun ω ↦ (∏ q ∈ A i, y q ω) • x i |
      ⨆ q ∈ S, MeasurableSpace.comap (y q) inferInstance] =ᵐ[μ]
      ∑ i ∈ t with ↑(A i) ⊆ S, fun ω ↦ (∏ q ∈ A i, y q ω) • x i := by
    refine (condExp_finsetSum
      (fun i _ ↦ (hiy.integrable_finsetProd (A i) fun q _ ↦ hy q).smul_const (x i)) _).trans ?_
    rw [Finset.sum_filter]
    exact eventuallyEq_sum fun i hit ↦ hiy.condExp_finsetProd_smul
      (fun q ↦ (hz q).aemeasurable.measurable_mk) hy S (A i)
      (fun q hq hqS ↦ (integral_congr_ae (hzy q)).symm.trans (h0 i hit q hq hqS)) (x i)
  rw [eLpNorm_congr_ae (hsum _), eLpNorm_congr_ae (hsum t), ← eLpNorm_congr_ae hcond]
  exact eLpNorm_condExp_le_eLpNorm _ hp

end ProbabilityTheory.iIndepFun
