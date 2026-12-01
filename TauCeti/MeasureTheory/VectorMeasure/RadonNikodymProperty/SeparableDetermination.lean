/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L1Projection
import TauCeti.MeasureTheory.Function.L1Space.VectorMeasure
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.Decomposition.Exhaustion
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Passage to sub-σ-algebras and separable determination of the Radon–Nikodým property

For a sub-σ-algebra `m ≤ m0` on `S`, the Radon–Nikodým property with respect to a measure `μ`
passes to the trimmed measure `μ.trim hm` whenever `μ.trim hm` is σ-finite
(`TauCeti.HasRNPWith.trim`).
When `μ` is finite, a dominated vector measure on `(S, m)` defines a bounded operator on
`L¹(μ.trim hm)`, which lifts to `L¹(μ)` via conditional expectation onto `m`; conditioning a
`μ`-density of the lifted operator back onto `m` yields a `(μ.trim hm)`-density. Localization to
finite-measure `m`-measurable pieces gives the σ-finite case.

For a σ-finite measure `μ`, the Radon–Nikodým property of a real normed space `X` is separably
determined: `X` has the property with respect to `μ` if and only if every closed separable subspace
of `X` does (`TauCeti.hasRNPWith_iff_forall_separable_submodule`), and in particular the intrinsic
Radon–Nikodým property is separably determined (`TauCeti.hasRNP_iff_forall_separable_submodule`).

When `μ` is finite and `X` is complete, any `X`-valued vector measure `ν` of finite variation with
`ν.variation ≪ μ` restricts on each countably generated sub-σ-algebra `m ≤ m0` to take values in
the closed span `Eₘ` of `ν '' C` for a countable generating π-system `C` containing `univ`. By the
property for `Eₘ` passed to `μ.trim hm`, `ν` restricted to `m` has an `m`-measurable integrable
density `G m ∈ L¹(μ; X)`. These densities form an `L¹`-martingale indexed by the countably
generated sub-σ-algebras; if the net failed to be Cauchy in `L¹(μ; X)`, an increasing sequence of
countably generated sub-σ-algebras would violate upward `L¹` convergence of conditional expectations
onto their countably generated supremum. Its `L¹` limit is a `μ`-integrable density for `ν`.

## Main results

* `TauCeti.HasRNPWith.trim`: the Radon–Nikodým property passes to sub-σ-algebras for which the
  trimmed measure is σ-finite.
* `TauCeti.hasRNPWith_iff_forall_separable_submodule`: for a σ-finite measure, the Radon–Nikodým
  property holds if and only if it holds for every closed separable subspace.
* `TauCeti.hasRNP_iff_forall_separable_submodule`: the intrinsic Radon–Nikodým property holds if and
  only if it holds for every closed separable subspace.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Lemma 1.3.17 and Theorem 1.3.18.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter III.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

section Incomplete

private theorem not_hasRNPWith_of_not_completeSpace_of_ne_zero {S X : Type*} [MeasurableSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬ CompleteSpace X) {μ : Measure S}
    [SigmaFinite μ] (hμ : μ ≠ 0) : ¬ HasRNPWith X μ := by
  intro hRNP
  have hnt : Nontrivial X := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hX (Metric.complete_of_cauchySeq_tendsto fun u _ =>
      ⟨u 0, tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => Subsingleton.elim (u n) (u 0)⟩)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have huniv : μ univ ≠ 0 := by simp [hμ]
  obtain ⟨n, hn⟩ : ∃ n, μ (spanningSets μ n) ≠ 0 := by
    by_contra h0
    push Not at h0
    exact huniv (iUnion_spanningSets μ ▸ measure_iUnion_null h0)
  set A := spanningSets μ n
  have hA : MeasurableSet A := measurableSet_spanningSets μ n
  have hAfin : μ A ≠ ∞ := (measure_spanningSets_lt_top μ n).ne
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hAfin
  let L : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight x₀
  let ν : VectorMeasure S X := VectorMeasure.mapRangeL L ((μ.restrict A).withDensityᵥ fun _ => 1)
  have hvar : ν.variation ≤ ‖L‖₊ • μ.restrict A := by
    rw [← Measure.variation_withDensityᵥ_one (𝕜 := ℝ) (ν := μ.restrict A)]
    exact VectorMeasure.variation_mapRangeL_le L _
  have : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le _ hvar
  have hac : ν.variation ≪ μ := by
    refine Measure.absolutelyContinuous_of_le_smul (c := ‖L‖₊) (hvar.trans fun s => ?_)
    simp only [smul_apply, smul_eq_mul, ENNReal.smul_def]
    gcongr
    exact Measure.restrict_le_self
  obtain ⟨f, hf, hm⟩ := hRNP.exists_density ν hac
  have hνA : ν A = μ.real A • x₀ := by
    simp [ν, L, VectorMeasure.mapRangeL_apply, withDensityᵥ_one_apply hA]
  have hfA : ν A = 0 := by
    rw [hm, withDensityᵥ_apply hf hA, integral_of_not_completeSpace hX]
  have hμA_real : μ.real A ≠ 0 := (measureReal_ne_zero_iff hAfin).2 hn
  exact hx₀ ((smul_eq_zero.1 (hνA.symm.trans hfA)).resolve_left hμA_real)

end Incomplete

section Trim

private theorem exists_density_of_clm {S X : Type*} [m0 : MeasurableSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure S} [IsFiniteMeasure μ]
    (h : HasRNPWith X μ) (T : (S →₁[μ] ℝ) →L[ℝ] X) :
    ∃ f : S → X, Integrable f μ ∧
      ∀ {s : Set S} (hs : MeasurableSet s),
        T (indicatorConstLp 1 hs (measure_ne_top μ s) 1) = ∫ x in s, f x ∂μ := by
  obtain ⟨f, hf, hTf⟩ := h.exists_density T.toVectorMeasure
    T.variation_toVectorMeasure_absolutelyContinuous
  refine ⟨f, hf, fun {s} hs => ?_⟩
  rw [← T.toVectorMeasure_apply hs, hTf, withDensityᵥ_apply hf hs]

private theorem integralL1CLM_indicator_one {S X : Type*} [m : MeasurableSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {μ : Measure S} {ν : VectorMeasure S X} {C : ℝ≥0} (hvar : ν.variation ≤ C • μ)
    {s : Set S} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    ν.integralL1CLM ℝ hvar (indicatorConstLp 1 hs hμs 1) = ν s := by
  rw [VectorMeasure.integralL1CLM_indicatorConstLp hvar hs hμs 1, one_smul]

/-- Passage to a sub-σ-algebra for a finite measure and a Banach space. -/
private theorem HasRNPWith.trim_of_isFiniteMeasure {S X : Type*} [m0 : MeasurableSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {μ : Measure S}
    [IsFiniteMeasure μ] (h : HasRNPWith X μ) {m : MeasurableSpace S} (hm : m ≤ m0) :
    @HasRNPWith S m X _ _ (μ.trim hm) := by
  refine (@hasRNPWith_def S m X _ _ (μ.trim hm)).2 fun ν _ hac => ?_
  -- Exhaust `(S, m)` by measurable sets `U n` on which `ν.variation ≤ n • μ.trim hm`.
  obtain ⟨U, -, hU, hcover, -, -, hle⟩ :=
    @Measure.exists_monotone_restrict_le_smul_restrict S m (μ.trim hm) ν.variation _ _ hac
  have hg (n : ℕ) : ∃ g : S → X, Integrable g (μ.trim hm) ∧
      @VectorMeasure.restrict S m X _ _ ν (U n) = (μ.trim hm).withDensityᵥ g := by
    let νn : @VectorMeasure S m X _ _ := @VectorMeasure.restrict S m X _ _ ν (U n)
    have hvar : νn.variation ≤ ((n : ℝ≥0) • μ.trim hm) := by
      rw [VectorMeasure.variation_restrict (hU n)]
      refine (hle n).trans fun s => ?_
      simp only [smul_apply, smul_eq_mul, ENNReal.smul_def, ENNReal.coe_natCast]
      gcongr
      exact Measure.restrict_le_self
    -- Lift `ν|_{U n}` from `L¹(μ.trim hm)` to `L¹(μ)` via conditional expectation onto `m`.
    let Tm : Lp ℝ 1 (μ.trim hm) →L[ℝ] X := by
      letI := m
      exact νn.integralL1CLM ℝ hvar
    let lpM : Submodule ℝ (S →₁[μ] ℝ) := by
      letI := m0
      exact lpMeas ℝ ℝ m 1 μ
    let Q : (S →₁[μ] ℝ) →L[ℝ] lpM := by
      letI := m0
      exact (condExpL1CLM ℝ hm μ).codRestrict lpM fun f =>
        mem_lpMeas_iff_aestronglyMeasurable.2 (aestronglyMeasurable_condExpL1CLM f)
    let E : lpM →L[ℝ] Lp ℝ 1 (μ.trim hm) := by
      letI := m0
      exact (lpMeasToLpTrimLie ℝ ℝ 1 μ hm).toLinearIsometry.toContinuousLinearMap
    let T : (S →₁[μ] ℝ) →L[ℝ] X := Tm.comp (E.comp Q)
    obtain ⟨f, hf, hTf⟩ := exists_density_of_clm (m0 := m0) h T
    refine ⟨μ[f | m], integrable_condExp.trim hm stronglyMeasurable_condExp, ?_⟩
    refine @VectorMeasure.ext S m X _ _ _ _ fun s hs => ?_
    have hμs : μ s ≠ ∞ := measure_ne_top μ s
    have hμs_trim : μ.trim hm s ≠ ∞ := measure_ne_top (μ.trim hm) s
    have hind_m :
        E (Q (indicatorConstLp (μ := μ) 1 (hm s hs) hμs 1)) =
          indicatorConstLp (μ := μ.trim hm) 1 hs hμs_trim (1 : ℝ) := by
      dsimp only [E]
      rw [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      apply (lpMeasToLpTrimLie ℝ ℝ 1 μ hm).symm.injective
      rw [LinearIsometryEquiv.symm_apply_apply]
      ext1
      change (Q (indicatorConstLp (μ := μ) 1 (hm s hs) hμs 1) : S →₁[μ] ℝ) =
        ((lpMeasToLpTrimLie ℝ ℝ 1 μ hm).symm
          (indicatorConstLp (μ := μ.trim hm) 1 hs hμs_trim (1 : ℝ)) : S →₁[μ] ℝ)
      rw [ContinuousLinearMap.coe_codRestrict_apply,
        lpMeasToLpTrimLie_symm_indicator hs hμs_trim 1,
        condExpL1CLM_of_aestronglyMeasurable']
      exact (StronglyMeasurable.indicator stronglyMeasurable_const hs).aestronglyMeasurable.congr
        indicatorConstLp_coeFn.symm
    calc νn s
        = Tm (indicatorConstLp (μ := μ.trim hm) 1 hs hμs_trim (1 : ℝ)) :=
          (integralL1CLM_indicator_one (m := m) hvar hs hμs_trim).symm
      _ = T (indicatorConstLp (μ := μ) 1 (hm s hs) hμs 1) := by
          simp [T, hind_m]
      _ = ∫ x in s, f x ∂μ := hTf (hm s hs)
      _ = ∫ x in s, μ[f | m] x ∂μ := (setIntegral_condExp hm hf hs).symm
      _ = ∫ x in s, μ[f | m] x ∂(μ.trim hm) :=
          setIntegral_trim hm stronglyMeasurable_condExp hs
      _ = ((μ.trim hm).withDensityᵥ (μ[f | m])) s :=
          (withDensityᵥ_apply (integrable_condExp.trim hm stronglyMeasurable_condExp) hs).symm
  choose g hgi hgm using hg
  refine VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict
    (ν := μ.trim hm) (m := ν) (f := g) hU hcover fun n => ?_
  refine @VectorMeasure.ext S m X _ _ _ _ fun t ht => ?_
  rw [@VectorMeasure.restrict_apply S m X _ _ ν (U n) (hU n) t ht,
    withDensityᵥ_apply (hgi n).integrableOn ht,
    @Measure.restrict_restrict S m _ _ _ ht,
    ← withDensityᵥ_apply (hgi n) (ht.inter (hU n)), ← hgm n,
    @VectorMeasure.restrict_apply S m X _ _ ν (U n) (hU n) (t ∩ U n) (ht.inter (hU n)),
    Set.inter_assoc, Set.inter_self]

/-- **Passage of the Radon–Nikodým property to sub-σ-algebras.** If `X` has the Radon–Nikodým
property with respect to `μ` and `m ≤ m0` is a sub-σ-algebra such that `μ.trim hm` is σ-finite,
then `X` has the Radon–Nikodým property with respect to `μ.trim hm`. -/
theorem HasRNPWith.trim {S X : Type*} [m0 : MeasurableSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure S} (h : HasRNPWith X μ)
    {m : MeasurableSpace S} (hm : m ≤ m0) [SigmaFinite (μ.trim hm)] :
    @HasRNPWith S m X _ _ (μ.trim hm) := by
  by_cases hX : CompleteSpace X
  swap
  · rcases eq_or_ne μ 0 with rfl | hμ
    · rw [zero_trim hm]
      exact @hasRNPWith_zero S m X _ _
    · have : SigmaFinite μ := SigmaFinite.of_trim hm
      exact absurd h (@not_hasRNPWith_of_not_completeSpace_of_ne_zero S X m0 _ _ hX μ _ hμ)
  let T := @spanningSets S m (μ.trim hm)
  have hT (n : ℕ) : MeasurableSet[m] (T n) :=
    @measurableSet_spanningSets S m (μ.trim hm) _ n
  have hcover : ⋃ n, T n = univ := @iUnion_spanningSets S m (μ.trim hm) _
  refine (@hasRNPWith_iff_forall_restrict S m X _ _ (μ.trim hm) T hT hcover).2 fun n => ?_
  rw [restrict_trim hm μ (hT n)]
  exact HasRNPWith.trim_of_isFiniteMeasure (m0 := m0)
    (@HasRNPWith.restrict S m0 X _ _ μ h (T n) (hm _ (hT n))) hm

end Trim

section SeparableDetermination

/-- A countably generated sub-σ-algebra of `m0`. -/
private structure CGSubSigma {S : Type*} (m0 : MeasurableSpace S) where
  σ : MeasurableSpace S
  le : σ ≤ m0
  cg : @MeasurableSpace.CountablyGenerated S σ

private instance {S : Type*} (m0 : MeasurableSpace S) : PartialOrder (CGSubSigma m0) :=
  PartialOrder.lift CGSubSigma.σ (fun a b h => by cases a; cases b; congr)

private instance {S : Type*} (m0 : MeasurableSpace S) : SemilatticeSup (CGSubSigma m0) where
  sup a b := ⟨a.σ ⊔ b.σ, sup_le a.le b.le, MeasurableSpace.CountablyGenerated.sup a.cg b.cg⟩
  le_sup_left _ _ := le_sup_left (α := MeasurableSpace S)
  le_sup_right _ _ := le_sup_right (α := MeasurableSpace S)
  sup_le a b c hab hcb := sup_le (α := MeasurableSpace S) (a := a.σ) (b := b.σ) (c := c.σ) hab hcb

private instance {S : Type*} (m0 : MeasurableSpace S) : IsDirectedOrder (CGSubSigma m0) :=
  ⟨fun a b => ⟨a ⊔ b, le_sup_left, le_sup_right⟩⟩

private instance {S : Type*} (m0 : MeasurableSpace S) : Nonempty (CGSubSigma m0) :=
  ⟨⟨⊥, bot_le, @MeasurableSpace.CountablyGenerated.mk S ⊥
    ⟨{∅}, countable_singleton _, MeasurableSpace.generateFrom_singleton_empty.symm⟩⟩⟩

/-- For a countably generated sub-σ-algebra `m ≤ m0`, every value `ν A` for `m`-measurable `A`
lies in the closed linear span of `ν '' C`, where `C` is a countable generating π-system
containing `univ`. -/
private theorem mem_closedSpan_piSystem_of_measurableSet {S X : Type*} [m0 : MeasurableSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (ν : VectorMeasure S X)
    {m : MeasurableSpace S} (hm : m ≤ m0) {C : Set (Set S)} (hCpi : IsPiSystem C)
    (hCuniv : univ ∈ C) (hCgen : m = MeasurableSpace.generateFrom C) {A : Set S}
    (hA : MeasurableSet[m] A) :
    ν A ∈ (Submodule.span ℝ (ν '' C)).topologicalClosure := by
  let E : Submodule ℝ X := (Submodule.span ℝ (ν '' C)).topologicalClosure
  have hEclosed : IsClosed (E : Set X) := Submodule.isClosed_topologicalClosure _
  have huniv : ν univ ∈ E :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_image_of_mem ν hCuniv))
  refine @MeasurableSpace.induction_on_inter S m (fun s _ => ν s ∈ E) C hCgen hCpi
    ?_ ?_ ?_ ?_ A hA
  · simp
  · intro t ht
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_image_of_mem ν ht))
  · intro t htm htE
    have hcomp : ν tᶜ = ν univ - ν t := by
      have := ν.of_union disjoint_compl_right (hm _ htm) (hm _ htm.compl)
      rw [union_compl_self] at this
      exact eq_sub_of_add_eq' this.symm
    rw [hcomp]
    exact E.sub_mem huniv htE
  · intro f hfdisj hfm hfE
    have hsum : HasSum (fun n => ν (f n)) (ν (⋃ n, f n)) :=
      ν.hasSum_of_disjoint_iUnion (fun n => hm _ (hfm n)) hfdisj
    refine hEclosed.mem_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall fun s => ?_)
    exact E.sum_mem fun n _ => hfE n

open Classical in
/-- Restriction of a vector measure to a countably generated sub-σ-algebra `m`, valued in the
closed separable subspace `Eₘ` spanned by the images of a countable generating π-system. -/
private noncomputable def restrictToCGSubmodule {S X : Type*} [m0 : MeasurableSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (ν : VectorMeasure S X)
    (m : CGSubSigma m0) (E : Submodule ℝ X) (hmem : ∀ A, MeasurableSet[m.σ] A → ν A ∈ E) :
    @VectorMeasure S m.σ E _ _ :=
  letI := m.σ
  { measureOf' A := if hA : MeasurableSet[m.σ] A then ⟨ν A, hmem A hA⟩ else 0
    empty' := by simp
    not_measurable' _ hA := by simp [hA]
    m_iUnion' f hfm hfdisj := by
      have hfdisj' : Pairwise (Function.onFun Disjoint f) := hfdisj
      have hU : MeasurableSet[m.σ] (⋃ n, f n) := MeasurableSet.iUnion hfm
      have hsum : HasSum (fun n => ν (f n)) (ν (⋃ n, f n)) :=
        ν.hasSum_of_disjoint_iUnion (fun n => m.le _ (hfm n)) hfdisj'
      rw [HasSum, Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
      simpa [HasSum, Function.comp_def, hU, hfm] using hsum }

private theorem setIntegral_subtypeL_trim_eq {S X : Type*} [m : MeasurableSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {μ : Measure S}
    {E : Submodule ℝ X} [CompleteSpace E] {νm : VectorMeasure S E} {f : S → E}
    (hf : Integrable f μ) (hνm : νm = μ.withDensityᵥ f) {A : Set S} (hA : MeasurableSet A) :
    ∫ s in A, (f s : X) ∂μ = (νm A : X) := by
  rw [show (fun s => (f s : X)) = fun s => E.subtypeL (f s) from rfl,
    E.subtypeL.integral_comp_comm hf.integrableOn, ← withDensityᵥ_apply hf hA, ← hνm]
  rfl

/-- On a finite measure space, a `X`-valued vector measure `ν` dominated by `μ` admits an
`m`-measurable integrable density on every countably generated sub-σ-algebra `m` whenever every
closed separable subspace of `X` has the Radon–Nikodým property with respect to `μ`. -/
private theorem exists_cg_density {S X : Type*} [m0 : MeasurableSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {μ : Measure S}
    [IsFiniteMeasure μ]
    (hsub : ∀ E : Submodule ℝ X, IsClosed (E : Set X) → SeparableSpace E → HasRNPWith E μ)
    (ν : VectorMeasure S X) [IsFiniteMeasure ν.variation] (hac : ν.variation ≪ μ)
    (m : CGSubSigma m0) :
    ∃ G : S →₁[μ] X, AEStronglyMeasurable[m.σ] G μ ∧
      ∀ A, MeasurableSet[m.σ] A → ∫ s in A, G s ∂μ = ν A := by
  classical
  obtain ⟨C, hCc, hCpi, hCuniv, hCgen⟩ :=
    @MeasurableSpace.exists_countable_isPiSystem_generateFrom S m.σ m.cg
  let E : Submodule ℝ X := (Submodule.span ℝ (ν '' C)).topologicalClosure
  have hEclosed : IsClosed (E : Set X) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace E := hEclosed.completeSpace_coe
  have hEsep : SeparableSpace E := (hCc.image ν).isSeparable.span.closure.separableSpace
  have hmem (A : Set S) (hA : MeasurableSet[m.σ] A) : ν A ∈ E :=
    mem_closedSpan_piSystem_of_measurableSet ν m.le hCpi hCuniv hCgen hA
  let νm : @VectorMeasure S m.σ E _ _ := restrictToCGSubmodule ν m E hmem
  have hvar : νm.variation ≤ ν.variation.trim m.le := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun s hs => ?_
    rw [trim_measurableSet_eq m.le hs]
    change ‖(if h : MeasurableSet[m.σ] s then ⟨ν s, hmem s h⟩ else (0 : E) : E)‖ₑ ≤ ν.variation s
    simp only [hs, ↓reduceDIte, eNorm_eq_nnNorm]
    exact (eNorm_eq_nnNorm (ν s)).symm.trans_le (ν.eNorm_measure_le_variation s)
  have : @IsFiniteMeasure S m.σ νm.variation := isFiniteMeasure_of_le _ hvar
  have hac_m : νm.variation ≪ μ.trim m.le :=
    (Measure.absolutelyContinuous_of_le hvar).trans (hac.trim m.le)
  have hRNP_m : @HasRNPWith S m.σ E _ _ (μ.trim m.le) :=
    (hsub E hEclosed hEsep).trim m.le
  obtain ⟨f, hf, hνm⟩ := @HasRNPWith.exists_density S m.σ E _ _ _ hRNP_m νm _ hac_m
  let g : S → X := fun s => (f s : X)
  have hg_trim : Integrable g (μ.trim m.le) :=
    (E.subtypeL : E →L[ℝ] X).integrable_comp hf
  have hg : Integrable g μ := integrable_of_integrable_trim m.le hg_trim
  have hgm : AEStronglyMeasurable[m.σ] g μ := hg_trim.aestronglyMeasurable.of_trim m.le
  refine ⟨hg.toL1 g, hgm.congr hg.coeFn_toL1.symm, fun A hA => ?_⟩
  rw [setIntegral_congr_ae (m.le A hA) (hg.coeFn_toL1.mono fun x hx _ => hx)]
  calc ∫ s in A, g s ∂μ
      = ∫ s in A, g s ∂(μ.trim m.le) := by
        have hgm' := hg_trim.aestronglyMeasurable
        rw [setIntegral_congr_ae (m.le A hA)
            ((ae_eq_of_ae_eq_trim hgm'.ae_eq_mk).mono fun x hx _ => hx),
          setIntegral_trim m.le hgm'.stronglyMeasurable_mk hA,
          ← setIntegral_congr_ae (μ := μ.trim m.le) hA
            (hgm'.ae_eq_mk.mono fun x hx _ => hx)]
    _ = (νm A : X) := setIntegral_subtypeL_trim_eq (m := m.σ) hf hνm hA
    _ = ν A := by simp [νm, restrictToCGSubmodule, hA]

/-- **Separable determination** on a finite measure space for a complete space. -/
private theorem hasRNPWith_of_forall_separable_of_isFiniteMeasure {S X : Type*}
    [m0 : MeasurableSpace S] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {μ : Measure S} [IsFiniteMeasure μ]
    (hsub : ∀ E : Submodule ℝ X, IsClosed (E : Set X) → SeparableSpace E → HasRNPWith E μ) :
    HasRNPWith X μ := by
  refine hasRNPWith_def.2 fun ν _ hac => ?_
  choose G hGm hGint using exists_cg_density hsub ν hac
  -- Compatibility: for `m₁ ≤ m₂`, conditioning `G m₂` onto `m₁` gives `G m₁`.
  have hproj {m₁ m₂ : CGSubSigma m0} (hle : m₁ ≤ m₂) :
      condExpL1Proj X m₁.le μ (G m₂) = G m₁ := by
    refine condExpL1Proj_eq_iff.2 ⟨hGm m₁, fun A hA _ => ?_⟩
    rw [hGint m₁ A hA, hGint m₂ A (hle _ hA)]
  -- The net `m ↦ G m` in `L¹(μ; X)` is Cauchy.
  have hcauchy : Cauchy (map G (atTop : Filter (CGSubSigma m0))) := by
    by_contra hnc
    rw [Metric.cauchy_iff] at hnc
    push Not at hnc
    obtain ⟨ε, hε, hstep⟩ := hnc inferInstance
    have hjump (m : CGSubSigma m0) : ∃ m', m ≤ m' ∧ ε / 2 ≤ dist (G m') (G m) := by
      have hmem : G '' Ici m ∈ map G atTop := by
        rw [mem_map, mem_atTop_sets]
        exact ⟨m, fun m' hm' => ⟨m', hm', rfl⟩⟩
      obtain ⟨_, ⟨m₁, hm₁, rfl⟩, _, ⟨m₂, hm₂, rfl⟩, hdist⟩ := hstep _ hmem
      by_cases h1 : ε / 2 ≤ dist (G m₁) (G m)
      · exact ⟨m₁, hm₁, h1⟩
      · refine ⟨m₂, hm₂, ?_⟩
        push Not at h1
        linarith [dist_triangle_right (G m₁) (G m₂) (G m)]
    choose next hnext_le hnext_dist using hjump
    let M : ℕ → CGSubSigma m0 := fun n => Nat.rec (Classical.arbitrary _) (fun _ m => next m) n
    have hMmono : Monotone M := monotone_nat_of_le_succ fun n => hnext_le (M n)
    let m_inf : CGSubSigma m0 :=
      ⟨⨆ n, (M n).σ, iSup_le fun n => (M n).le,
        MeasurableSpace.CountablyGenerated.iSup fun n => (M n).cg⟩
    have htend : Tendsto (fun n => G (M n)) atTop
        (𝓝 (condExpL1Proj X m_inf.le μ (G m_inf))) := by
      have hconv := tendsto_condExpL1Proj_of_monotone (μ := μ) (fun _ _ hmn => hMmono hmn)
        (fun n => (M n).le) (G m_inf)
      exact hconv.congr fun n => hproj (le_iSup (fun k => (M k).σ) n)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 htend.cauchySeq (ε / 2) (half_pos hε)
    have hbad := hN N le_rfl (N + 1) (Nat.le_succ N)
    rw [dist_comm] at hbad
    exact absurd (hnext_dist (M N)) (not_le.2 hbad)
  -- The limit `g_lim` in `L¹(μ; X)` provides the integrable density of `ν`.
  obtain ⟨g_lim, hg_lim⟩ := CompleteSpace.complete hcauchy
  refine ⟨g_lim, L1.integrable_coeFn g_lim, VectorMeasure.ext fun A hA => ?_⟩
  rw [withDensityᵥ_apply (L1.integrable_coeFn g_lim) hA]
  let mA : CGSubSigma m0 :=
    ⟨MeasurableSpace.generateFrom {A}, MeasurableSpace.generateFrom_le (by simpa),
      @MeasurableSpace.CountablyGenerated.mk S (MeasurableSpace.generateFrom {A})
        ⟨{A}, countable_singleton _, rfl⟩⟩
  have hevent : ∀ᶠ m in (atTop : Filter (CGSubSigma m0)), ∫ s in A, G m s ∂μ = ν A :=
    (eventually_ge_atTop mA).mono fun m hm =>
      hGint m A (hm _ (MeasurableSpace.measurableSet_generateFrom rfl))
  have htend_int : Tendsto (fun m => ∫ s in A, G m s ∂μ) (atTop : Filter (CGSubSigma m0))
      (𝓝 (∫ s in A, g_lim s ∂μ)) :=
    ((continuous_setIntegral A).tendsto g_lim).comp hg_lim
  exact (tendsto_nhds_unique htend_int
    (tendsto_const_nhds.congr' (hevent.mono fun _ h => h.symm))).symm

/-- **Separable determination of the Radon–Nikodým property.** For a σ-finite measure `μ`, a real
normed space `X` has the Radon–Nikodým property with respect to `μ` if and only if every closed
separable subspace of `X` has the Radon–Nikodým property with respect to `μ`. -/
theorem hasRNPWith_iff_forall_separable_submodule {S X : Type*} [MeasurableSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure S} [SigmaFinite μ] :
    HasRNPWith X μ ↔
      ∀ E : Submodule ℝ X, IsClosed (E : Set X) → SeparableSpace E → HasRNPWith E μ := by
  refine ⟨fun h E hE _ => h.submodule E hE, fun hsub => ?_⟩
  by_cases hX : CompleteSpace X
  swap
  · rcases eq_or_ne μ 0 with rfl | hμ
    · exact hasRNPWith_zero
    · -- Construct an incomplete closed separable subspace from a non-convergent Cauchy sequence.
      have ⟨u, hu_cauchy, hu_nolim⟩ : ∃ u : ℕ → X, CauchySeq u ∧ ∀ x, ¬ Tendsto u atTop (𝓝 x) := by
        by_contra hcon
        push Not at hcon
        exact hX (Metric.complete_of_cauchySeq_tendsto hcon)
      let E : Submodule ℝ X := (Submodule.span ℝ (Set.range u)).topologicalClosure
      have hEclosed : IsClosed (E : Set X) := Submodule.isClosed_topologicalClosure _
      have hEsep : SeparableSpace E := (countable_range u).isSeparable.span.closure.separableSpace
      have huE : ∀ n, u n ∈ E := fun n =>
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
      have hEnc : ¬ CompleteSpace E := fun _ => by
        have hcauchyE : CauchySeq (fun n => (⟨u n, huE n⟩ : E)) :=
          Metric.cauchySeq_iff.2 (by simpa [Subtype.dist_eq] using Metric.cauchySeq_iff.1 hu_cauchy)
        obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchyE
        exact hu_nolim y (continuous_subtypeVal.continuousAt.tendsto.comp hy)
      exact absurd (hsub E hEclosed hEsep) (not_hasRNPWith_of_not_completeSpace_of_ne_zero hEnc hμ)
  refine (hasRNPWith_iff_forall_restrict (measurableSet_spanningSets μ)
    (iUnion_spanningSets μ)).2 fun n => ?_
  have : IsFiniteMeasure (μ.restrict (spanningSets μ n)) :=
    isFiniteMeasure_restrict.2 (measure_spanningSets_lt_top μ n).ne
  exact hasRNPWith_of_forall_separable_of_isFiniteMeasure fun E hE hEs =>
    (hsub E hE hEs).restrict (measurableSet_spanningSets μ n)

/-- **Separable determination of the intrinsic Radon–Nikodým property.** A real normed space has
the Radon–Nikodým property if and only if every closed separable subspace has the Radon–Nikodým
property. -/
theorem hasRNP_iff_forall_separable_submodule {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasRNP X ↔ ∀ E : Submodule ℝ X, IsClosed (E : Set X) → SeparableSpace E → HasRNP E := by
  simp only [hasRNP_def]
  exact hasRNPWith_iff_forall_separable_submodule

end SeparableDetermination

end TauCeti
