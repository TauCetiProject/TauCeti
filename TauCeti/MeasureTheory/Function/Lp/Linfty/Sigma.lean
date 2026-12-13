/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteLimit
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

/-!
# The support-restricted Bochner space at infinity

`TauCeti.linftySigma` is the submodule of native `L∞` consisting of classes that are almost
everywhere finitely strongly measurable. Its inherited norm is complete when the target is
complete. The submodule is closed even for an incomplete target, and equals the whole native
space for sigma-finite measures.

This distinction is necessary over arbitrary measures: finite-measure simple approximants
cannot detect a purely infinite part of a measure, although native `L∞` can. This space is the
natural infinity endpoint for integral representations of operators on Bochner `L¹`.
The inclusion is the native submodule linear isometry `Submodule.subtypeₗᵢ`.

A class lies in this space exactly when it vanishes almost everywhere off a measurable set on
which the measure is σ-finite (`TauCeti.mem_linftySigma_iff_exists_sigmaFinite`). Restriction
to a set (`MeasureTheory.LpToLpRestrictCLM`) and extension by zero (`TauCeti.extendByZeroLpₗᵢ`)
preserve the space, with the native norm bounds `norm_Lp_toLp_restrict_le` and
`LinearIsometry.norm_map`. Hence the space consists exactly of the extensions by zero of `L∞`
classes of σ-finite restrictions of the measure
(`TauCeti.mem_linftySigma_iff_exists_eq_extendByZeroLpₗᵢ`); this is how statements proved for
σ-finite measures, where the space is all of native `L∞`, are localized to arbitrary measures.
Bounded postcomposition preserves the space (`ContinuousLinearMap.compLp_mem_linftySigma`), so
postcomposition with a continuous linear equivalence carries it onto the space for the new
fibre (`ContinuousLinearEquiv.map_compLpL_linftySigma`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Definition 1.2.15 and Remark 1.2.16 (the finite-support convention).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {α 𝕜 E : Type*} [MeasurableSpace α] [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The submodule of native `L∞` whose classes admit a.e. finite-measure simple approximation. -/
def linftySigma (𝕜 : Type*) [NormedField 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (μ : Measure α) :
    Submodule 𝕜 (Lp E ∞ μ) where
  carrier := {f | AEFinStronglyMeasurable f μ}
  zero_mem' := (aefinStronglyMeasurable_zero μ).congr (Lp.coeFn_zero E ∞ μ).symm
  add_mem' hf hg := (hf.add hg).congr (Lp.coeFn_add _ _).symm
  smul_mem' c _ hf := (hf.const_smul c).congr (Lp.coeFn_smul c _).symm

variable {μ : Measure α}

/-- Membership in the support-restricted infinity space is a.e. finite strong measurability. -/
@[simp]
theorem mem_linftySigma_iff {f : Lp E ∞ μ} :
    f ∈ linftySigma 𝕜 E μ ↔ AEFinStronglyMeasurable f μ := Iff.rfl

/-- Any a.e. representative can be used to test membership in `linftySigma`. -/
theorem mem_linftySigma_iff_of_ae_eq {f : Lp E ∞ μ} {g : α → E} (hfg : f =ᵐ[μ] g) :
    f ∈ linftySigma 𝕜 E μ ↔ AEFinStronglyMeasurable g μ :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- The support-restricted infinity space is closed without completeness of the target. -/
theorem isClosed_linftySigma : IsClosed (linftySigma 𝕜 E μ : Set (Lp E ∞ μ)) := by
  refine IsSeqClosed.isClosed fun {f g} hf hlim ↦ ?_
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  exact aefinStronglyMeasurable_of_tendsto_ae (fun n ↦ hf (ns n)) hae

/-- The inherited infinity norm is complete for a complete target. -/
instance [CompleteSpace E] : CompleteSpace (linftySigma 𝕜 E μ) :=
  isClosed_linftySigma.isComplete.completeSpace_coe

/-- On a sigma-finite space, the support-restricted infinity space is all of native `L∞`. -/
@[simp]
theorem linftySigma_eq_top [SigmaFinite μ] : linftySigma 𝕜 E μ = ⊤ := by
  apply top_unique
  intro f _
  exact ((Lp.stronglyMeasurable f).finStronglyMeasurable μ).aefinStronglyMeasurable

/-- The native isometric inclusion is onto for sigma-finite measures. -/
theorem linftySigma_subtype_surjective [SigmaFinite μ] :
    Function.Surjective (linftySigma 𝕜 E μ).subtypeₗᵢ := by
  intro f
  exact ⟨⟨f, linftySigma_eq_top (𝕜 := 𝕜) (E := E) (μ := μ) ▸ Submodule.mem_top⟩, rfl⟩

/-- If every finite-measure measurable set is null, the support-restricted infinity space is
zero. This includes a singleton of infinite measure. -/
theorem linftySigma_eq_bot_of_forall_measure_eq_zero
    (hμ : ∀ s, MeasurableSet s → μ s < ∞ → μ s = 0) :
    linftySigma 𝕜 E μ = ⊥ := by
  apply bot_unique
  intro f hf
  rw [Submodule.mem_bot]
  apply Lp.ext
  have hz : f =ᵐ[μ] 0 := by
    by_contra hne
    obtain ⟨s, hs, hpos, hfin⟩ := hf.exists_measurableSet_measure_pos_lt_top hne
    exact (ne_of_gt hpos) (hμ s hs hfin)
  exact hz.trans (Lp.coeFn_zero E ∞ μ).symm

/-- **σ-finite support.** An `L∞` class lies in the support-restricted space exactly when it
vanishes almost everywhere off a measurable set on which the measure is σ-finite. -/
theorem mem_linftySigma_iff_exists_sigmaFinite {f : Lp E ∞ μ} :
    f ∈ linftySigma 𝕜 E μ ↔
      ∃ t, MeasurableSet t ∧ SigmaFinite (μ.restrict t) ∧ ∀ᵐ x ∂μ, x ∉ t → f x = 0 := by
  rw [mem_linftySigma_iff,
    aefinStronglyMeasurable_iff_aestronglyMeasurable_and_exists_set_sigmaFinite]
  simp only [Lp.aestronglyMeasurable f, true_and]
  refine exists_congr fun t ↦ and_congr_right fun ht ↦ ?_
  rw [and_comm, EventuallyEq, ae_restrict_iff' ht.compl]
  simp only [mem_compl_iff, Pi.zero_apply]

/-- A cast of the measure preserves the support-restricted infinity space. -/
theorem castLpₗᵢ_mem_linftySigma_iff {ν : Measure α} (h : μ = ν) {f : Lp E ∞ μ} :
    castLpₗᵢ (𝕜 := 𝕜) h f ∈ linftySigma 𝕜 E ν ↔ f ∈ linftySigma 𝕜 E μ := by
  subst h
  simp

/-- **Restriction preserves the support-restricted infinity space.** The norm bound is the native
`norm_Lp_toLp_restrict_le`. -/
theorem LpToLpRestrictCLM_mem_linftySigma {f : Lp E ∞ μ} (hf : f ∈ linftySigma 𝕜 E μ)
    (s : Set α) : LpToLpRestrictCLM α E 𝕜 μ ∞ s f ∈ linftySigma 𝕜 E (μ.restrict s) :=
  (hf.restrict s).congr (LpToLpRestrictCLM_coeFn 𝕜 s f).symm

/-- **Extension by zero preserves the support-restricted infinity space**, and a class extended
by zero lies in it only if the class itself does. The extension is a linear isometry. -/
theorem extendByZeroLpₗᵢ_mem_linftySigma_iff {s t : Set α} (hs : NullMeasurableSet s μ)
    (hst : s ⊆ t) {g : Lp E ∞ (μ.restrict s)} :
    extendByZeroLpₗᵢ 𝕜 μ hs hst g ∈ linftySigma 𝕜 E (μ.restrict t) ↔
      g ∈ linftySigma 𝕜 E (μ.restrict s) := by
  refine ⟨fun hg ↦ (hg.mono_measure (Measure.restrict_mono hst le_rfl)).congr
    (coeFn_extendByZeroLpₗᵢ_restrict 𝕜 hs hst g), fun hg ↦ ?_⟩
  -- A σ-finite support `u` of `g` for `μ.restrict s` gives the σ-finite support
  -- `toMeasurable μ s ∩ u` of the extension for `μ.restrict t`.
  obtain ⟨u, hu, hσ, hgu⟩ := mem_linftySigma_iff_exists_sigmaFinite.1 hg
  refine mem_linftySigma_iff_exists_sigmaFinite.2
    ⟨toMeasurable μ s ∩ u, (measurableSet_toMeasurable μ s).inter hu, ?_, ?_⟩
  · rw [Measure.restrict_restrict hu, inter_comm, ← Measure.restrict_congr_set
      (hs.toMeasurable_ae_eq.inter EventuallyEqSet.rfl)] at hσ
    exact Measure.sigmaFinite_of_le _ (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
  · filter_upwards [coeFn_extendByZeroLpₗᵢ 𝕜 hs hst g,
      ae_restrict_of_ae ((ae_restrict_iff'₀ hs).1 hgu)] with x hx hxu hxv
    rw [hx]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs]
      exact hxu hxs fun hxu' ↦ hxv ⟨subset_toMeasurable μ s hxs, hxu'⟩
    · exact indicator_of_notMem hxs _

/-- **Localization to a σ-finite support.** The support-restricted infinity space consists exactly
of the extensions by zero of `L∞` classes of the restrictions of the measure to measurable sets on
which it is σ-finite. -/
theorem mem_linftySigma_iff_exists_eq_extendByZeroLpₗᵢ {f : Lp E ∞ μ} :
    f ∈ linftySigma 𝕜 E μ ↔ ∃ t, ∃ ht : MeasurableSet t, SigmaFinite (μ.restrict t) ∧
      ∃ g : Lp E ∞ (μ.restrict t), castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ
        (extendByZeroLpₗᵢ 𝕜 μ ht.nullMeasurableSet (subset_univ t) g) = f := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨t, ht, hσ, hft⟩ := mem_linftySigma_iff_exists_sigmaFinite.1 hf
    exact ⟨t, ht, hσ, _,
      castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM_of_ae_compl_eq_zero 𝕜 ht.nullMeasurableSet hft⟩
  · rintro ⟨t, ht, hσ, g, rfl⟩
    rw [castLpₗᵢ_mem_linftySigma_iff, extendByZeroLpₗᵢ_mem_linftySigma_iff, linftySigma_eq_top]
    exact Submodule.mem_top

end TauCeti

/-- Bounded postcomposition preserves the support-restricted infinity space. The norm bound
is the native `ContinuousLinearMap.norm_compLp_le`. -/
theorem ContinuousLinearMap.compLp_mem_linftySigma {α 𝕜 E F : Type*} [MeasurableSpace α]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (L : E →L[𝕜] F) {μ : Measure α}
    {f : Lp E ∞ μ} (hf : f ∈ TauCeti.linftySigma 𝕜 E μ) :
    L.compLp f ∈ TauCeti.linftySigma 𝕜 F μ := by
  obtain ⟨s, hs, hz, hσ⟩ := hf.finStronglyMeasurable_mk.exists_set_sigmaFinite
  have hL : FinStronglyMeasurable (fun x ↦ L (hf.mk f x)) μ :=
    (L.continuous.comp_stronglyMeasurable
      hf.finStronglyMeasurable_mk.stronglyMeasurable).finStronglyMeasurable_of_set_sigmaFinite
        hs (fun x hx ↦ by simp [hz x hx]) hσ
  refine hL.aefinStronglyMeasurable.congr ?_
  exact ((L.coeFn_compLp' f).trans (hf.ae_eq_mk.fun_comp L)).symm

/-- Postcomposition with a continuous linear equivalence preserves and reflects membership in
the support-restricted infinity space. It is a pre-simp lemma (`simp↓`) because the simp lemma
`ContinuousLinearEquiv.compLpL_apply` would otherwise rewrite the application first. -/
@[simp↓]
theorem ContinuousLinearEquiv.compLpL_mem_linftySigma_iff {α 𝕜 E F : Type*}
    [MeasurableSpace α] [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F) {μ : Measure α}
    {f : Lp E ∞ μ} :
    e.compLpL ∞ μ f ∈ TauCeti.linftySigma 𝕜 F μ ↔ f ∈ TauCeti.linftySigma 𝕜 E μ := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have h : (e.compLpL ∞ μ).symm (e.compLpL ∞ μ f) ∈ TauCeti.linftySigma 𝕜 E μ := by
      simpa only [ContinuousLinearEquiv.symm_compLpL, ContinuousLinearEquiv.compLpL_apply,
        ContinuousLinearMap.compLpL_apply] using (e.symm : F →L[𝕜] E).compLp_mem_linftySigma hf
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  · rw [ContinuousLinearEquiv.compLpL_apply, ContinuousLinearMap.compLpL_apply]
    exact (e : E →L[𝕜] F).compLp_mem_linftySigma hf

/-- Postcomposition with a continuous linear equivalence `e : E ≃L[𝕜] F` carries the
support-restricted infinity space for `E` onto the one for `F`. -/
@[simp]
theorem ContinuousLinearEquiv.map_compLpL_linftySigma {α 𝕜 E F : Type*}
    [MeasurableSpace α] [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F) (μ : Measure α) :
    (TauCeti.linftySigma 𝕜 E μ).map
        ((e.compLpL ∞ μ).toLinearEquiv : Lp E ∞ μ →ₗ[𝕜] Lp F ∞ μ) =
      TauCeti.linftySigma 𝕜 F μ :=
  Submodule.ext fun g ↦ by
    rw [Submodule.mem_map_equiv, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
      ← e.compLpL_mem_linftySigma_iff, ContinuousLinearEquiv.apply_symm_apply]
