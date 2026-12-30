/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Basic

/-!
# Constant terms of locally integrable functions

Let `Γ` and `N` be subgroups of a locally compact group `𝒢`, with `Γ ∩ N` discrete and cocompact in
`N`, and let `μ` be a left invariant measure on `𝒢`. The constant term
`f_N(g) = ∫ f (n g) dn`, over `(Γ ∩ N) \ N`, of a function `f` on `𝒢` that is left invariant under
`Γ ∩ N` involves the values of `f` on the coset `N g`, which is usually a null set. When `f` is only
locally integrable, its constant term is therefore controlled almost everywhere, and not at each
point.

The reason that this works is that `f_N(g)` is an average of the values `f (n g)` over `n` in a
fixed *compact* subset `C` of `N`. Integrating over `g` in a compact set `K` and exchanging the
integrals bounds the `L¹` norm of `f_N` on `K` by that of `f` on the compact set `C K`.

## Main results

* `Subgroup.stronglyMeasurable_constantTerm`: constant terms of strongly measurable functions are
  strongly measurable.
* `Subgroup.constantTerm_congr_ae`: functions that agree almost everywhere have constant terms that
  agree almost everywhere.
* `Subgroup.exists_isCompact_setLIntegral_eNorm_constantTerm_le`: the `L¹` bound over compact sets.
* `Subgroup.constantTerm_add_ae`: for locally integrable functions the constant term is additive
  almost everywhere.
* `Subgroup.locallyIntegrable_constantTerm`: the constant term of a locally integrable function is
  locally integrable.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 189–202, §4.4.
-/

public section

open MeasureTheory Measure Set
open scoped ENNReal Pointwise

namespace Subgroup

variable {𝒢 V : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]
  [SecondCountableTopology 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢] [NormedAddCommGroup V]
  [NormedSpace ℝ V] (Γ N : Subgroup 𝒢) [LocallyCompactSpace N] [T2Space N]
  [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)]
  (μ : Measure 𝒢) [μ.IsMulLeftInvariant] [SFinite μ] {f f' : 𝒢 → V}

omit [T2Space N] [LocallyCompactSpace N] in
/-- Integrals over a compact set `K` of averages over left translates by a compact set `C`. -/
private theorem setLIntegral_lintegral_le [MeasurableSpace N] [BorelSpace N] {C : Set N}
    {ρ : Measure N} [IsProbabilityMeasure ρ] (hρ : ∀ᵐ n ∂ρ, n ∈ C) {K : Set 𝒢}
    {F : 𝒢 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g in K, ∫⁻ n, F (n * g) ∂ρ ∂μ ≤ ∫⁻ g in ((↑) '' C : Set 𝒢) * K, F g ∂μ := by
  rw [lintegral_lintegral_swap (by fun_prop)]
  calc ∫⁻ n, ∫⁻ g in K, F (n * g) ∂μ ∂ρ
      ≤ ∫⁻ _, ∫⁻ g in ((↑) '' C : Set 𝒢) * K, F g ∂μ ∂ρ := by
        refine lintegral_mono_ae (hρ.mono fun n hn ↦ ?_)
        have h := (measurePreserving_mul_left μ (n : 𝒢)).setLIntegral_comp_emb
          (measurableEmbedding_mulLeft (n : 𝒢)) F K
        rw [h]
        refine lintegral_mono_set (image_subset_iff.2 fun g hg ↦ ?_)
        exact mul_mem_mul (mem_image_of_mem _ hn) hg
    _ = _ := by simp

/-- The constant term of a strongly measurable function that is left invariant under `Γ ∩ N` is
strongly measurable. -/
theorem stronglyMeasurable_constantTerm (hf : StronglyMeasurable f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) : StronglyMeasurable (Γ.constantTerm N f) := by
  borelize 𝒢 ↥N V
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨C, ρ, -, _, -, hρ⟩ := Γ.exists_isProbabilityMeasure_constantTerm_eq_integral N
  rw [funext (hρ hf.measurable hinv)]
  exact (hf.comp_measurable (g := fun p : 𝒢 × N ↦ (p.2 : 𝒢) * p.1)
    (by fun_prop)).integral_prod_right'

variable {μ} in
/-- Two strongly measurable functions that are left invariant under `Γ ∩ N` and agree almost
everywhere have constant terms along `N` that agree almost everywhere. -/
theorem constantTerm_congr_ae (hf : StronglyMeasurable f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) (hf' : StronglyMeasurable f')
    (hinv' : ∀ γ ∈ Γ ⊓ N, ∀ x, f' (γ * x) = f' x) (h : f =ᵐ[μ] f') :
    Γ.constantTerm N f =ᵐ[μ] Γ.constantTerm N f' := by
  borelize 𝒢 ↥N V
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨C, ρ, -, _, -, hρ⟩ := Γ.exists_isProbabilityMeasure_constantTerm_eq_integral N
  have hq : QuasiMeasurePreserving (fun p : 𝒢 × N ↦ (p.2 : 𝒢) * p.1) (μ.prod ρ) μ :=
    .prod_of_left (by fun_prop) (.of_forall fun n ↦
      (measurePreserving_mul_left μ (n : 𝒢)).quasiMeasurePreserving)
  filter_upwards [ae_ae_of_ae_prod (hq.ae h)] with g hg
  rw [hρ hf.measurable hinv, hρ hf'.measurable hinv']
  exact integral_congr_ae hg

/-- **Constant terms are bounded in `L¹` over compact sets.** For every compact set `K` in `𝒢` there
is a compact set `K'` such that the integral over `K` of the norm of a constant term along `N` is at
most the integral over `K'` of the norm of the function. -/
theorem exists_isCompact_setLIntegral_eNorm_constantTerm_le {K : Set 𝒢} (hK : IsCompact K) :
    ∃ K' : Set 𝒢, IsCompact K' ∧ ∀ {f : 𝒢 → V}, StronglyMeasurable f →
      (∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) →
        ∫⁻ g in K, ‖Γ.constantTerm N f g‖ₑ ∂μ ≤ ∫⁻ g in K', ‖f g‖ₑ ∂μ := by
  borelize 𝒢 ↥N V
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨C, ρ, hC, _, hρC, hρ⟩ := Γ.exists_isProbabilityMeasure_constantTerm_eq_integral N
  refine ⟨_, (hC.image continuous_subtypeVal).mul hK, fun hf hinv ↦ ?_⟩
  refine le_trans (lintegral_mono fun g ↦ ?_)
    (setLIntegral_lintegral_le N μ hρC hf.eNorm)
  rw [hρ hf.measurable hinv]
  exact eNorm_integral_le_lintegral_eNorm _

variable [LocallyCompactSpace 𝒢]

variable {μ} in
/-- The constant term along `N` is additive, almost everywhere, on strongly measurable locally
integrable functions that are left invariant under `Γ ∩ N`. -/
theorem constantTerm_add_ae (hf : StronglyMeasurable f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) (hfi : LocallyIntegrable f μ)
    (hf' : StronglyMeasurable f') (hinv' : ∀ γ ∈ Γ ⊓ N, ∀ x, f' (γ * x) = f' x)
    (hfi' : LocallyIntegrable f' μ) :
    Γ.constantTerm N (f + f') =ᵐ[μ] Γ.constantTerm N f + Γ.constantTerm N f' := by
  borelize 𝒢 ↥N V
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨C, ρ, hC, _, hρC, hρ⟩ := Γ.exists_isProbabilityMeasure_constantTerm_eq_integral N
  -- `f` is integrable along `C g` for almost every `g`
  have key {f : 𝒢 → V} (hf : StronglyMeasurable f) (hfi : LocallyIntegrable f μ) :
      ∀ᵐ g ∂μ, Integrable (fun n : N ↦ f (n * g)) ρ := by
    rw [← Measure.restrict_univ (μ := μ), ← iUnion_compactCovering 𝒢, ae_restrict_iUnion_iff]
    intro k
    have hK := isCompact_compactCovering 𝒢 k
    have hlt := (setLIntegral_lintegral_le N μ hρC (K := compactCovering 𝒢 k) hf.eNorm).trans_lt
      (hfi.integrableOn_isCompact ((hC.image continuous_subtypeVal).mul hK)).hasFiniteIntegral
    filter_upwards [ae_lt_top (by fun_prop) hlt.ne] with g hg
    exact ⟨(hf.comp_measurable (by fun_prop)).aestronglyMeasurable, hg⟩
  filter_upwards [key hf hfi, key hf' hfi'] with g hg hg'
  rw [Pi.add_apply, hρ (hf.add hf').measurable fun γ hγ x ↦ by simp [hinv γ hγ x, hinv' γ hγ x],
    hρ hf.measurable hinv, hρ hf'.measurable hinv']
  exact integral_add hg hg'

variable {μ} in
/-- The constant term along `N` of a strongly measurable locally integrable function that is left
invariant under `Γ ∩ N` is locally integrable. -/
theorem locallyIntegrable_constantTerm (hf : StronglyMeasurable f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) (hfi : LocallyIntegrable f μ) :
    LocallyIntegrable (Γ.constantTerm N f) μ := by
  refine locallyIntegrable_iff.2 fun K hK ↦
    ⟨(Γ.stronglyMeasurable_constantTerm N hf hinv).aestronglyMeasurable, ?_⟩
  obtain ⟨K', hK', h⟩ :=
    Γ.exists_isCompact_setLIntegral_eNorm_constantTerm_le (V := V) N μ hK
  exact (h hf hinv).trans_lt (hfi.integrableOn_isCompact hK').hasFiniteIntegral

end Subgroup
