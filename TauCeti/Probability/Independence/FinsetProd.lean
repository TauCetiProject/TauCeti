/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import TauCeti.Probability.Independence.CondExp
public import TauCeti.Probability.Independence.Integration
import Mathlib.Analysis.Normed.Module.Completion

/-!
# Products of independent coordinates over finite sets of indices

A product of independent random variables in `Lᵖ` over a finite set of indices lies in `Lᵖ`
(`ProbabilityTheory.iIndepFun.memLp_finsetProd`).

Let `z` be a family of independent scalar random variables, and consider finite sums
`∑ i, (∏ q ∈ A i, z q) • x i` of products of distinct integrable coordinates with vector
coefficients. If the coordinates are measurable, then conditioning on those with index in a set `S`
keeps the products with `A i ⊆ S` and deletes every product with at least one centered factor whose
index is not in `S` (`ProbabilityTheory.iIndepFun.condExp_finsetProd_smul`). Consequently, if every
product with `A i ⊄ S` has such a factor, then deleting these products contracts every extended `Lᵖ`
seminorm for `1 ≤ p ≤ ∞` (`ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_finsetProd_smul_le`). For
sets `A i` with one element this gives the scalar deletion inequality in
`TauCeti.Probability.Independence.Centered`. In general the products need not be independent.
The vectors `x i` lie in a Banach space in the first statement, and in an arbitrary normed space
in the second.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.1 and its proof, pp. 26–27, for sums of independent coordinates.
-/

public section

open MeasureTheory UniformSpace
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

/-- A product over a finite set of indices of members of an independent family in `Lᵖ` is in
`Lᵖ`. -/
theorem memLp_finsetProd {Ω κ R : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedCommRing R]
    [MeasurableSpace R] [OpensMeasurableSpace R] {z : κ → Ω → R} (hi : iIndepFun z μ)
    (s : Finset κ) {p : ℝ≥0∞} (hz : ∀ q ∈ s, MemLp (z q) p μ) :
    MemLp (fun ω ↦ ∏ q ∈ s, z q ω) p μ := by
  have := hi.isProbabilityMeasure
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa only [Finset.prod_empty] using memLp_const (1 : R)
  have hm : AEStronglyMeasurable (fun ω ↦ ∏ q ∈ s, z q ω) μ :=
    s.aestronglyMeasurable_fun_prod fun q hq ↦ (hz q hq).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff.2 ⟨hm, measure_lt_top _ _⟩
  rcases eq_or_ne p ∞ with rfl | hp
  · simpa using MemLp.fun_prod (p := fun _ ↦ ∞) hz
  -- The `p`-th powers of the norms are independent and integrable.
  have hint : Integrable (fun ω ↦ ∏ q ∈ s, ‖z q ω‖ ^ p.toReal) μ :=
    (hi.comp (fun _ c ↦ ‖c‖ ^ p.toReal) fun _ ↦ by fun_prop).integrable_finsetProd s fun q hq ↦
      (integrable_norm_rpow_iff (hz q hq).aestronglyMeasurable hp0 hp).2 (hz q hq)
  refine (integrable_norm_rpow_iff hm hp0 hp).1 (hint.mono' (by fun_prop) (.of_forall fun ω ↦ ?_))
  rw [Real.norm_of_nonneg (by positivity), Real.finsetProd_rpow _ _ fun _ _ ↦ norm_nonneg _]
  gcongr
  exact s.norm_prod_le' hs fun q ↦ z q ω

variable {Ω κ 𝕜 E : Type*} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω} {z : κ → Ω → 𝕜}

section CompleteSpace

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Conditioning a product of independent measurable coordinates, with integrable factors, on the
coordinates with index in `S` keeps the product when all its indices lie in `S`, and gives zero when
at least one of the factors with index outside `S` is centered. -/
theorem condExp_finsetProd_smul (hi : iIndepFun z μ) (hzm : ∀ q, Measurable (z q)) (S : Set κ)
    (A : Finset κ) (hz : ∀ q ∈ A, Integrable (z q) μ) [Decidable (↑A ⊆ S)]
    (h0 : ¬↑A ⊆ S → ∃ q ∈ A, q ∉ S ∧ ∫ ω, z q ω ∂μ = 0) (x : E) :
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
  have hint {B : Finset κ} (hB : B ⊆ A) : Integrable (fun ω ↦ (∏ q ∈ B, z q ω) • x) μ :=
    (hi.integrable_finsetProd B fun q hq ↦ hz q (hB hq)).smul_const x
  split_ifs with hAS
  · rw [condExp_of_stronglyMeasurable (iSup₂_le fun q _ ↦ hm q) (hmeas hAS) (hint subset_rfl)]
  · obtain ⟨q, hqA, hqS, hq0⟩ := h0 hAS
    -- The factor `z q` is independent of all other coordinates, and its mean vanishes.
    have hind : Indep (MeasurableSpace.comap (z q) inferInstance)
        (⨆ r ∈ ({q}ᶜ : Set κ), MeasurableSpace.comap (z r) inferInstance) μ := by
      simpa using indep_iSup_of_disjoint hm hi.iIndep (S := {q}) (T := {q}ᶜ) disjoint_compl_right
    have hprod : (fun ω ↦ (∏ r ∈ A, z r ω) • x) =
        fun ω ↦ (ContinuousLinearMap.lsmul ℝ 𝕜 : 𝕜 →L[ℝ] E →L[ℝ] E) (z q ω)
          ((∏ r ∈ A.erase q, z r ω) • x) := by
      ext ω
      rw [ContinuousLinearMap.lsmul_apply, smul_smul, Finset.mul_prod_erase A (z · ω) hqA]
    have h := hind.condExp_bilin_sup_eq bot_le
      (biSup_mono fun r hr ↦ by rintro rfl; exact hqS hr :
        ⨆ r ∈ S, MeasurableSpace.comap (z r) inferInstance ≤ _)
      (hm q) (iSup₂_le fun r _ ↦ hm r) (ContinuousLinearMap.lsmul ℝ 𝕜 : 𝕜 →L[ℝ] E →L[ℝ] E)
      (Measurable.of_comap_le le_rfl).aestronglyMeasurable (hz q hqA)
      (hmeas (B := A.erase q)
        fun r hr ↦ by simpa using Finset.ne_of_mem_erase hr).aestronglyMeasurable
      fun _ ↦ hint (A.erase_subset q)
    rw [bot_sup_eq, ← hprod] at h
    refine h.trans (.of_forall fun ω ↦ ?_)
    simp [condExp_bot, hq0]

/-- The case of a complete target in `eLpNorm_finsetSum_finsetProd_smul_le`, which follows from it
by passing to the completion. -/
private theorem eLpNorm_finsetSum_finsetProd_smul_le_of_completeSpace {ι : Type*}
    (hi : iIndepFun z μ) (S : Set κ) (A : ι → Finset κ) (t : Finset ι)
    (hz : ∀ i ∈ t, ∀ q ∈ A i, Integrable (z q) μ) [DecidablePred fun i ↦ ↑(A i) ⊆ S]
    (h0 : ∀ i ∈ t, ¬↑(A i) ⊆ S → ∃ q ∈ A i, q ∉ S ∧ ∫ ω, z q ω ∂μ = 0) (x : ι → E) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i ∈ t with ↑(A i) ⊆ S, (∏ q ∈ A i, z q ω) • x i) p μ ≤
      eLpNorm (fun ω ↦ ∑ i ∈ t, (∏ q ∈ A i, z q ω) • x i) p μ := by
  classical
  -- Replace the coordinates that do not occur by zero, and the others by measurable
  -- representatives.
  let g (q : κ) (c : 𝕜) : 𝕜 := if ∃ i ∈ t, q ∈ A i then c else 0
  have hgm (q : κ) : Measurable (g q) := by unfold g; split_ifs <;> fun_prop
  have hgz (q : κ) : Integrable (fun ω ↦ g q (z q ω)) μ := by
    unfold g
    split_ifs with h
    · obtain ⟨i, hit, hq⟩ := h
      exact hz i hit q hq
    · exact integrable_zero _ _ _
  let y (q : κ) : Ω → 𝕜 := (hgz q).aemeasurable.mk fun ω ↦ g q (z q ω)
  have hiy : iIndepFun y μ := (hi.comp g hgm).congr fun q ↦ (hgz q).aemeasurable.ae_eq_mk
  have hzy {i : ι} (hit : i ∈ t) {q : κ} (hq : q ∈ A i) : z q =ᵐ[μ] y q := by
    filter_upwards [(hgz q).aemeasurable.ae_eq_mk] with ω hω
    exact (ite_eq_left ⟨i, hit, hq⟩).symm.trans hω
  have hy {i : ι} (hit : i ∈ t) : ∀ q ∈ A i, Integrable (y q) μ :=
    fun q hq ↦ (hz i hit q hq).congr (hzy hit hq)
  have hsum {u : Finset ι} (hu : u ⊆ t) : (fun ω ↦ ∑ i ∈ u, (∏ q ∈ A i, z q ω) • x i) =ᵐ[μ]
      ∑ i ∈ u, fun ω ↦ (∏ q ∈ A i, y q ω) • x i := by
    rw [← Finset.sum_fn]
    refine eventuallyEq_sum fun i hi ↦ ?_
    filter_upwards [(A i).eventually_all.2 fun q hq ↦ hzy (hu hi) hq] with ω hω
    rw [Finset.prod_congr rfl hω]
  have hcond : μ[∑ i ∈ t, fun ω ↦ (∏ q ∈ A i, y q ω) • x i |
      ⨆ q ∈ S, MeasurableSpace.comap (y q) inferInstance] =ᵐ[μ]
      ∑ i ∈ t with ↑(A i) ⊆ S, fun ω ↦ (∏ q ∈ A i, y q ω) • x i := by
    refine (condExp_finsetSum
      (fun i hit ↦ (hiy.integrable_finsetProd (A i) (hy hit)).smul_const (x i)) _).trans ?_
    rw [Finset.sum_filter]
    refine eventuallyEq_sum fun i hit ↦ hiy.condExp_finsetProd_smul
      (fun q ↦ (hgz q).aemeasurable.measurable_mk) S (A i) (hy hit) (fun hS ↦ ?_) (x i)
    obtain ⟨q, hq, hqS, hq0⟩ := h0 i hit hS
    exact ⟨q, hq, hqS, (integral_congr_ae (hzy hit hq)).symm.trans hq0⟩
  rw [eLpNorm_congr_ae (hsum (Finset.filter_subset _ _)), eLpNorm_congr_ae (hsum subset_rfl),
    ← eLpNorm_congr_ae hcond]
  exact eLpNorm_condExp_le_eLpNorm _ hp

end CompleteSpace

/-- **Deleting products with a centered independent factor.** Deleting the products
`(∏ q ∈ A i, z q) • x i` with `A i ⊄ S` from a finite sum cannot increase an extended `Lᵖ` seminorm
for `1 ≤ p ≤ ∞`, if each of them has at least one centered factor with index outside `S`. The normed
space containing the vectors `x i` need not be complete. -/
theorem eLpNorm_finsetSum_finsetProd_smul_le [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ι : Type*}
    (hi : iIndepFun z μ) (S : Set κ) (A : ι → Finset κ) (t : Finset ι)
    (hz : ∀ i ∈ t, ∀ q ∈ A i, Integrable (z q) μ) [DecidablePred fun i ↦ ↑(A i) ⊆ S]
    (h0 : ∀ i ∈ t, ¬↑(A i) ⊆ S → ∃ q ∈ A i, q ∉ S ∧ ∫ ω, z q ω ∂μ = 0) (x : ι → E) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i ∈ t with ↑(A i) ⊆ S, (∏ q ∈ A i, z q ω) • x i) p μ ≤
      eLpNorm (fun ω ↦ ∑ i ∈ t, (∏ q ∈ A i, z q ω) • x i) p μ := by
  let _ : NormedSpace ℝ (Completion E) := .restrictScalars ℝ 𝕜 (Completion E)
  have hcoe {u : Finset ι} (hu : u ⊆ t) :
      eLpNorm (fun ω ↦ ∑ i ∈ u, (∏ q ∈ A i, z q ω) • x i) p μ =
        eLpNorm (fun ω ↦ ∑ i ∈ u, (∏ q ∈ A i, z q ω) • (x i : Completion E)) p μ := by
    have hm {F : Type _} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (y : ι → F) :
        AEStronglyMeasurable (fun ω ↦ ∑ i ∈ u, (∏ q ∈ A i, z q ω) • y i) μ :=
      u.aestronglyMeasurable_fun_sum fun i hi ↦ ((A i).aestronglyMeasurable_fun_prod fun q hq ↦
        (hz i (hu hi) q hq).aestronglyMeasurable).smul_const (y i)
    refine eLpNorm_congr_norm_ae (hm _) (hm _) (.of_forall fun ω ↦ ?_)
    rw [← Completion.norm_coe]
    exact congrArg norm ((map_sum (Completion.toComplₗᵢ (𝕜 := 𝕜)) _ u).trans
      (Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _))
  rw [hcoe (Finset.filter_subset _ _), hcoe subset_rfl]
  exact hi.eLpNorm_finsetSum_finsetProd_smul_le_of_completeSpace S A t hz h0 _ hp

end ProbabilityTheory.iIndepFun
