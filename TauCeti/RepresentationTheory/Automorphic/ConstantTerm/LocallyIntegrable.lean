/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Basic
import TauCeti.MeasureTheory.Group.LIntegral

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
* `Subgroup.constantTerm_integral_smul_comp_mul`: the constant term commutes with right convolution
  by a continuous function with compact support.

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
  [NormedSpace ℝ V] (Γ N : Subgroup 𝒢) [LocallyCompactSpace N] {f f' : 𝒢 → V}

/-- The constant term of a strongly measurable function is strongly measurable. -/
theorem stronglyMeasurable_constantTerm (hf : StronglyMeasurable f) :
    StronglyMeasurable (Γ.constantTerm N f) := by
  borelize ↥N
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  simp only [funext (Γ.constantTerm_def N f), average_eq]
  exact (hf.comp_measurable (g := fun p : 𝒢 × N ↦ (p.2 : 𝒢) * p.1)
    (by fun_prop)).integral_prod_right'.const_smul _

variable (μ : Measure 𝒢) [μ.IsMulLeftInvariant] [SFinite μ]

variable {μ} in
/-- Two functions that agree almost everywhere have constant terms along `N` that agree almost
everywhere. -/
theorem constantTerm_congr_ae (h : f =ᵐ[μ] f') :
    Γ.constantTerm N f =ᵐ[μ] Γ.constantTerm N f' := by
  borelize ↥N
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  have hq : QuasiMeasurePreserving (fun p : 𝒢 × N ↦ (p.2 : 𝒢) * p.1)
      (μ.prod ((Γ.subgroupOf N).cutoffMeasure haar)) μ :=
    .prod_of_left (by fun_prop) (.of_forall fun n ↦
      (measurePreserving_mul_left μ (n : 𝒢)).quasiMeasurePreserving)
  filter_upwards [ae_ae_of_ae_prod (hq.ae h)] with g hg
  rw [constantTerm_def, constantTerm_def]
  exact average_congr hg

omit [NormedSpace ℝ V] [LocallyCompactSpace N] in
variable {N} in
/-- For a probability measure `ρ` on `N` carried by `C`, the integral over `K` of the averages
`g ↦ ∫ ‖f (n g)‖ dρ(n)` is at most the integral of `‖f‖` over `C K`. -/
private theorem setLIntegral_lintegral_eNorm_coe_mul_le
    [MeasurableSpace N] [BorelSpace N] {ρ : Measure N} [IsProbabilityMeasure ρ] {C : Set N}
    (hρ : ∀ᵐ n ∂ρ, n ∈ C) (K : Set 𝒢) (hf : StronglyMeasurable f) :
    ∫⁻ g in K, ∫⁻ n : N, ‖f (n * g)‖ₑ ∂ρ ∂μ ≤ ∫⁻ g in Subtype.val '' C * K, ‖f g‖ₑ ∂μ := by
  simpa using setLIntegral_lintegral_mul_left_le (ρ := ρ) μ continuous_subtypeVal.measurable
    (hρ.mono fun n hn ↦ mem_image_of_mem Subtype.val hn) K hf.eNorm

variable [T2Space N] [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)]

/-- **Constant terms are bounded in `L¹` over compact sets.** For every compact set `K` in `𝒢` there
is a compact set `K'` such that, for every strongly measurable function `f` that is left invariant
under `Γ ∩ N`, the integral over `K` of the norm of its constant term along `N` is at most the
integral over `K'` of the norm of `f`. -/
theorem exists_isCompact_setLIntegral_eNorm_constantTerm_le {K : Set 𝒢} (hK : IsCompact K) :
    ∃ K' : Set 𝒢, IsCompact K' ∧ ∀ {f : 𝒢 → V}, StronglyMeasurable f →
      (∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) →
        ∫⁻ g in K, ‖Γ.constantTerm N f g‖ₑ ∂μ ≤ ∫⁻ g in K', ‖f g‖ₑ ∂μ := by
  borelize 𝒢 ↥N V
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨C, ρ, hC, _, hρC, hρ⟩ := Γ.exists_isProbabilityMeasure_constantTerm_eq_integral N
  refine ⟨_, (hC.image continuous_subtypeVal).mul hK, fun hf hinv ↦ ?_⟩
  refine le_trans (lintegral_mono fun g ↦ ?_)
    (setLIntegral_lintegral_eNorm_coe_mul_le μ hρC K hf)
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
    have hlt := (setLIntegral_lintegral_eNorm_coe_mul_le μ hρC _ hf).trans_lt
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
    ⟨(Γ.stronglyMeasurable_constantTerm N hf).aestronglyMeasurable, ?_⟩
  obtain ⟨K', hK', h⟩ :=
    Γ.exists_isCompact_setLIntegral_eNorm_constantTerm_le (V := V) N μ hK
  exact (h hf hinv).trans_lt (hfi.integrableOn_isCompact hK').hasFiniteIntegral

omit [NormedSpace ℝ V] [LocallyCompactSpace 𝒢] [T2Space N] [LocallyCompactSpace N]
  [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)] in
variable {μ N} in
/-- For a probability measure `ρ` on `N` carried by a compact set, the integrand
`F y • f (n * g * y)` is integrable in `(n, y)`, if `f` is locally integrable and `F` is continuous
with compact support. -/
private theorem integrable_smul_coe_mul_mul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V]
    [MeasurableSpace N] [BorelSpace N] {ρ : Measure N} [IsProbabilityMeasure ρ] {C : Set N}
    (hC : IsCompact C) (hρ : ∀ᵐ n ∂ρ, n ∈ C) {F : 𝒢 → 𝕜} (hF : Continuous F)
    (hFc : HasCompactSupport F) (hf : StronglyMeasurable f) (hfi : LocallyIntegrable f μ) (g : 𝒢) :
    Integrable (fun p : N × 𝒢 ↦ F p.2 • f (p.1 * g * p.2)) (ρ.prod μ) := by
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨B, hB⟩ := hFc.exists_bound_of_continuous hF
  have hK := ((hC.image continuous_subtypeVal).mul (isCompact_singleton (x := g))).mul hFc
  have h : Integrable (fun p : N × 𝒢 ↦ f (p.1 * g * p.2)) (ρ.prod (μ.restrict (tsupport F))) := by
    have hm := (hf.comp_measurable (by fun_prop : Measurable fun p : N × 𝒢 ↦
      (p.1 * g * p.2 : 𝒢))).aestronglyMeasurable (μ := ρ.prod (μ.restrict (tsupport F)))
    refine ⟨hm, (lintegral_prod_symm _ hm.eNorm).trans_lt <|
      (setLIntegral_lintegral_mul_left_le (ρ := ρ) μ (φ := fun n : N ↦ n * g) (by fun_prop)
        (hρ.mono fun n hn ↦ mul_mem_mul (mem_image_of_mem Subtype.val hn) (mem_singleton g))
        (tsupport F) hf.eNorm).trans_lt ?_⟩
    rw [measure_univ, one_mul]
    exact (hfi.integrableOn_isCompact hK).hasFiniteIntegral
  have hr : ρ.prod (μ.restrict (tsupport F)) = (ρ.prod μ).restrict (univ ×ˢ tsupport F) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  refine (integrableOn_iff_integrable_of_support_subset (s := univ ×ˢ tsupport F) fun p hp ↦
    ⟨trivial, subset_tsupport _ (left_ne_zero_of_smul hp)⟩).1 ?_
  rw [IntegrableOn, ← hr]
  exact h.bdd_smul B (hF.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable
    (.of_forall fun p ↦ hB p.2)

omit [LocallyCompactSpace 𝒢] in
variable {μ} in
/-- **The constant term commutes with right convolution.** Let `f` be strongly measurable, locally
integrable and left invariant under `Γ ∩ N`, and let `F` be continuous with compact support. Then
the constant term along `N` of `x ↦ ∫ y, F y • f (x * y) ∂μ` is `x ↦ ∫ y, F y • f_N (x * y) ∂μ`.
This holds at every point, although `f_N` is only determined almost everywhere by the class of
`f`. -/
theorem constantTerm_integral_smul_comp_mul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 V]
    {F : 𝒢 → 𝕜} (hF : Continuous F) (hFc : HasCompactSupport F) (hf : StronglyMeasurable f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) (hfi : LocallyIntegrable f μ) (g : 𝒢) :
    Γ.constantTerm N (fun x ↦ ∫ y, F y • f (x * y) ∂μ) g =
      ∫ y, F y • Γ.constantTerm N f (g * y) ∂μ := by
  borelize 𝒢 ↥N V
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨C, ρ, hC, _, hρC, hρ⟩ := Γ.exists_isProbabilityMeasure_constantTerm_eq_integral N
  have hm : StronglyMeasurable fun x ↦ ∫ y, F y • f (x * y) ∂μ :=
    StronglyMeasurable.integral_prod_right' (f := fun p : 𝒢 × 𝒢 ↦ F p.2 • f (p.1 * p.2))
      ((hF.stronglyMeasurable.comp_measurable measurable_snd).smul
        (hf.comp_measurable (by fun_prop)))
  rw [hρ hm.measurable fun γ hγ x ↦ by simp only [mul_assoc, hinv γ hγ]]
  simp only [hρ hf.measurable hinv]
  rw [integral_integral_swap (integrable_smul_coe_mul_mul hC hρC hF hFc hf hfi g)]
  simp only [integral_smul, mul_assoc]

end Subgroup
