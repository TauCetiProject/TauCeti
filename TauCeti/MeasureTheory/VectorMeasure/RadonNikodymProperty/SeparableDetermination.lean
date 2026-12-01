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
import TauCeti.MeasureTheory.VectorMeasure.Measurability
import TauCeti.MeasureTheory.VectorMeasure.Operations
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic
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

/-- The conditional expectation `L¹(μ) →L[ℝ] L¹(μ.trim hm)` obtained by composing Mathlib's
`condExpL1CLM` with `lpMeasToLpTrimLie`. -/
private noncomputable def condExpL1TrimCLM {S : Type*} {m : MeasurableSpace S}
    [m0 : MeasurableSpace S] (hm : m ≤ m0) (μ : Measure S) [IsFiniteMeasure μ] :
    (S →₁[μ] ℝ) →L[ℝ] Lp ℝ 1 (μ.trim hm) :=
  (lpMeasToLpTrimLie ℝ ℝ 1 μ hm).toLinearIsometry.toContinuousLinearMap.comp <|
    (condExpL1CLM ℝ hm μ).codRestrict (lpMeas ℝ ℝ m 1 μ) fun f =>
      mem_lpMeas_iff_aestronglyMeasurable.2 (aestronglyMeasurable_condExpL1CLM f)

/-- On a finite measure space, `condExpL1TrimCLM hm μ` sends the `L¹(μ)` indicator of an
`m`-measurable set to the `L¹(μ.trim hm)` indicator of the same set. -/
private theorem condExpL1TrimCLM_indicatorConstLp {S : Type*} {m : MeasurableSpace S}
    [m0 : MeasurableSpace S] (hm : m ≤ m0) {μ : Measure S} [IsFiniteMeasure μ] {s : Set S}
    (hs : MeasurableSet[m] s) :
    condExpL1TrimCLM hm μ (indicatorConstLp (μ := μ) 1 (hm s hs) (measure_ne_top μ s) 1) =
      indicatorConstLp (μ := μ.trim hm) 1 hs (measure_ne_top (μ.trim hm) s) 1 := by
  rw [condExpL1TrimCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  apply (lpMeasToLpTrimLie ℝ ℝ 1 μ hm).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine Subtype.ext ?_
  rw [ContinuousLinearMap.coe_codRestrict_apply,
    lpMeasToLpTrimLie_symm_indicator hs (measure_ne_top (μ.trim hm) s) 1,
    condExpL1CLM_of_aestronglyMeasurable']
  exact (StronglyMeasurable.indicator stronglyMeasurable_const hs).aestronglyMeasurable.congr
    indicatorConstLp_coeFn.symm

/-- Passage to a sub-σ-algebra for a finite measure, a Banach space, and a vector measure whose
variation is bounded by a multiple of the trimmed measure. -/
private theorem HasRNPWith.trim_of_variation_le {S X : Type*} {m : MeasurableSpace S}
    [m0 : MeasurableSpace S] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {μ : Measure S} [IsFiniteMeasure μ] (h : HasRNPWith X μ) (hm : m ≤ m0)
    (ν : @VectorMeasure S m X _ _) {C : ℝ≥0}
    (hvar : @VectorMeasure.variation S m X _ _ _ ν ≤ C • μ.trim hm) :
    ∃ g : S → X, Integrable g (μ.trim hm) ∧ ν = (μ.trim hm).withDensityᵥ g := by
  let Tm : Lp ℝ 1 (μ.trim hm) →L[ℝ] X := by
    letI := m
    exact ν.integralL1CLM ℝ hvar
  obtain ⟨f, hf, hTf⟩ := exists_density_of_clm h (Tm.comp (condExpL1TrimCLM hm μ))
  refine ⟨μ[f | m], integrable_condExp.trim hm stronglyMeasurable_condExp, ?_⟩
  refine @VectorMeasure.ext S m X _ _ _ _ fun s hs => ?_
  have hμs_trim : μ.trim hm s ≠ ∞ := measure_ne_top (μ.trim hm) s
  have hTm_ind : Tm (indicatorConstLp (μ := μ.trim hm) 1 hs hμs_trim 1) = ν s := by
    let := m
    exact (VectorMeasure.integralL1CLM_indicatorConstLp (μ := μ.trim hm) (m := ν) hvar hs
      hμs_trim 1).trans (one_smul ℝ _)
  calc ν s
      = Tm (indicatorConstLp (μ := μ.trim hm) 1 hs hμs_trim 1) := hTm_ind.symm
    _ = (Tm.comp (condExpL1TrimCLM hm μ))
          (indicatorConstLp (μ := μ) 1 (hm s hs) (measure_ne_top μ s) 1) := by
        rw [ContinuousLinearMap.comp_apply, condExpL1TrimCLM_indicatorConstLp hm hs]
    _ = ∫ x in s, f x ∂μ := hTf (hm s hs)
    _ = ∫ x in s, μ[f | m] x ∂μ := (setIntegral_condExp hm hf hs).symm
    _ = ∫ x in s, μ[f | m] x ∂(μ.trim hm) :=
        setIntegral_trim hm stronglyMeasurable_condExp hs
    _ = ((μ.trim hm).withDensityᵥ (μ[f | m])) s :=
        (withDensityᵥ_apply (integrable_condExp.trim hm stronglyMeasurable_condExp) hs).symm

/-- Passage to a sub-σ-algebra for a finite measure and a Banach space. -/
private theorem HasRNPWith.trim_of_isFiniteMeasure {S X : Type*} {m : MeasurableSpace S}
    [m0 : MeasurableSpace S] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {μ : Measure S} [IsFiniteMeasure μ] (h : HasRNPWith X μ) (hm : m ≤ m0) :
    @HasRNPWith S m X _ _ (μ.trim hm) := by
  refine (@hasRNPWith_def S m X _ _ (μ.trim hm)).2 fun ν _ hac => ?_
  obtain ⟨U, -, hU, hcover, -, -, hle⟩ :=
    @Measure.exists_monotone_restrict_le_smul_restrict S m (μ.trim hm) ν.variation _ _ hac
  have hg (n : ℕ) : ∃ g : S → X, Integrable g (μ.trim hm) ∧
      @VectorMeasure.restrict S m X _ _ ν (U n) = (μ.trim hm).withDensityᵥ g := by
    have hvar : (@VectorMeasure.restrict S m X _ _ ν (U n)).variation ≤
        ((n : ℝ≥0) • μ.trim hm) := by
      rw [VectorMeasure.variation_restrict (hU n)]
      refine (hle n).trans fun s => ?_
      simp only [smul_apply, smul_eq_mul, ENNReal.smul_def, ENNReal.coe_natCast]
      gcongr
      exact Measure.restrict_le_self
    exact h.trim_of_variation_le hm _ hvar
  choose g hgi hgm using hg
  let := m
  refine VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict
    (ν := μ.trim hm) (m := ν) (f := g) hU hcover fun n => ?_
  refine VectorMeasure.ext fun t ht => ?_
  rw [VectorMeasure.restrict_apply ν (hU n) ht, withDensityᵥ_apply (hgi n).integrableOn ht,
    Measure.restrict_restrict ht, ← withDensityᵥ_apply (hgi n) (ht.inter (hU n)), ← hgm n,
    VectorMeasure.restrict_apply ν (hU n) (ht.inter (hU n)), Set.inter_assoc, Set.inter_self]

/-- **Passage of the Radon–Nikodým property to sub-σ-algebras.** If `X` has the Radon–Nikodým
property with respect to `μ` and `m ≤ m0` is a sub-σ-algebra such that `μ.trim hm` is σ-finite,
then `X` has the Radon–Nikodým property with respect to `μ.trim hm`. -/
theorem HasRNPWith.trim {S X : Type*} {m : MeasurableSpace S} [m0 : MeasurableSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure S} (h : HasRNPWith X μ)
    (hm : m ≤ m0) [SigmaFinite (μ.trim hm)] :
    @HasRNPWith S m X _ _ (μ.trim hm) := by
  by_cases hX : CompleteSpace X
  swap
  · rcases eq_or_ne μ 0 with rfl | hμ
    · rw [zero_trim hm]
      exact @hasRNPWith_zero S m X _ _
    · have : SigmaFinite μ := SigmaFinite.of_trim hm
      exact absurd (h.completeSpace hμ) hX
  let T := @spanningSets S m (μ.trim hm)
  have hT (n : ℕ) : MeasurableSet[m] (T n) :=
    @measurableSet_spanningSets S m (μ.trim hm) _ n
  have hcover : ⋃ n, T n = univ := @iUnion_spanningSets S m (μ.trim hm) _
  refine (@hasRNPWith_iff_forall_restrict S m X _ _ (μ.trim hm) T hT hcover).2 fun n => ?_
  rw [restrict_trim hm μ (hT n)]
  exact HasRNPWith.trim_of_isFiniteMeasure
    (@HasRNPWith.restrict S m0 X _ _ μ h (T n) (hm _ (hT n))) hm

end Trim

section SeparableDetermination

/-- Countably generated sub-σ-algebras of `m0`. -/
private abbrev CGSubSigma {S : Type*} (m0 : MeasurableSpace S) :=
  {m : MeasurableSpace S // m ≤ m0 ∧ @MeasurableSpace.CountablyGenerated S m}

private noncomputable instance {S : Type*} (m0 : MeasurableSpace S) :
    SemilatticeSup (CGSubSigma m0) :=
  Subtype.semilatticeSup fun _ _ ha hb =>
    ⟨sup_le ha.1 hb.1, MeasurableSpace.CountablyGenerated.sup ha.2 hb.2⟩

private instance {S : Type*} (m0 : MeasurableSpace S) : Nonempty (CGSubSigma m0) :=
  ⟨⟨⊥, bot_le, @MeasurableSpace.CountablyGenerated.mk S ⊥
    ⟨{∅}, countable_singleton _, MeasurableSpace.generateFrom_singleton_empty.symm⟩⟩⟩

/-- If a dominated vector measure `ν` on a finite measure space takes values in a closed submodule
`E` on an `m`-measurable set, and `E` has the Radon–Nikodým property with respect to `μ`, then `ν`
admits an `m`-measurable `L¹(μ; X)` density agreeing with `ν` on `m`. -/
private theorem exists_density_of_mem_submodule {S X : Type*} {m : MeasurableSpace S}
    [m0 : MeasurableSpace S] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {μ : Measure S} [IsFiniteMeasure μ] (hm : m ≤ m0) {E : Submodule ℝ X}
    (hEclosed : IsClosed (E : Set X)) (hE : HasRNPWith E μ)
    (ν : VectorMeasure S X) [IsFiniteMeasure ν.variation] (hac : ν.variation ≪ μ)
    (hmem : ∀ A, MeasurableSet[m] A → ν A ∈ E) :
    ∃ G : S →₁[μ] X, AEStronglyMeasurable[m] G μ ∧
      ∀ A, MeasurableSet[m] A → ∫ s in A, G s ∂μ = ν A := by
  have : CompleteSpace E := hEclosed.completeSpace_coe
  have hmem_t (A : Set S) (hA : MeasurableSet[m] A) : (ν.trim hm) A ∈ E := by
    rw [VectorMeasure.trim_measurableSet_eq hm hA]
    exact hmem A hA
  let νt := ν.trim hm
  have hvar_t : @VectorMeasure.variation S m X _ _ _ νt ≤ ν.variation.trim hm :=
    VectorMeasure.variation_trim_le ν hm
  let νm : @VectorMeasure S m E _ _ := by
    letI := m
    exact νt.codRestrict E hmem_t
  have hvar : @VectorMeasure.variation S m E _ _ _ νm ≤ ν.variation.trim hm := by
    refine le_trans ?_ hvar_t
    let := m
    exact VectorMeasure.variation_codRestrict_le νt E hmem_t
  have : @IsFiniteMeasure S m (@VectorMeasure.variation S m E _ _ _ νm) :=
    @isFiniteMeasure_of_le S m _ _ _ hvar
  have hac_m : @VectorMeasure.variation S m E _ _ _ νm ≪ μ.trim hm :=
    (Measure.absolutelyContinuous_of_le hvar).trans (hac.trim hm)
  obtain ⟨f, hf, hνm⟩ := @HasRNPWith.exists_density S m E _ _ _ (hE.trim hm) νm _ hac_m
  let g : S → X := fun s => E.subtypeL (f s)
  have hg_trim : Integrable g (μ.trim hm) := E.subtypeL.integrable_comp hf
  have hg : Integrable g μ := integrable_of_integrable_trim hm hg_trim
  have hgm : AEStronglyMeasurable[m] g μ := hg_trim.aestronglyMeasurable.of_trim hm
  refine ⟨hg.toL1 g, hgm.congr hg.coeFn_toL1.symm, fun A hA => ?_⟩
  rw [setIntegral_congr_ae (hm A hA) (hg.coeFn_toL1.mono fun x hx _ => hx)]
  have htrim_eq : ∫ s in A, g s ∂μ = ∫ s in A, g s ∂(μ.trim hm) := by
    rw [restrict_trim hm μ hA]
    refine integral_trim_ae hm ?_
    rw [← restrict_trim hm μ hA]
    exact hg_trim.aestronglyMeasurable.restrict
  have hsub_int : ∫ s in A, g s ∂(μ.trim hm) = E.subtypeL ((μ.trim hm).withDensityᵥ f A) := by
    let := m
    exact E.subtypeL.setIntegral_withDensityᵥ hf hA
  have hcod : (νm A : X) = νt A := by
    let := m
    exact VectorMeasure.coe_codRestrict_apply νt E hmem_t A
  calc ∫ s in A, g s ∂μ
      = ∫ s in A, g s ∂(μ.trim hm) := htrim_eq
    _ = E.subtypeL ((μ.trim hm).withDensityᵥ f A) := hsub_int
    _ = (νm A : X) := by rw [← hνm, Submodule.subtypeL_apply]
    _ = ν A := by rw [hcod, VectorMeasure.trim_measurableSet_eq hm hA]

/-- For a Banach space `X` on a finite measure space, an `X`-valued vector measure `ν` of finite
variation with `ν.variation ≪ μ` admits an `m`-measurable integrable density on every countably
generated sub-σ-algebra `m` whenever every closed separable subspace of `X` has the Radon–Nikodým
property with respect to `μ`. -/
private theorem exists_cg_density {S X : Type*} [m0 : MeasurableSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {μ : Measure S}
    [IsFiniteMeasure μ]
    (hsub : ∀ E : Submodule ℝ X, IsClosed (E : Set X) → SeparableSpace E → HasRNPWith E μ)
    (ν : VectorMeasure S X) [IsFiniteMeasure ν.variation] (hac : ν.variation ≪ μ)
    (m : CGSubSigma m0) :
    ∃ G : S →₁[μ] X, AEStronglyMeasurable[m.val] G μ ∧
      ∀ A, MeasurableSet[m.val] A → ∫ s in A, G s ∂μ = ν A := by
  classical
  have hm : m.val ≤ m0 := m.property.left
  have hcg : @MeasurableSpace.CountablyGenerated S m.val := m.property.right
  obtain ⟨C, hCc, hCpi, hCuniv, hCgen⟩ :=
    @MeasurableSpace.exists_countable_isPiSystem_generateFrom S m.val hcg
  let E : Submodule ℝ X := (Submodule.span ℝ (ν '' C)).topologicalClosure
  have hEclosed : IsClosed (E : Set X) := Submodule.isClosed_topologicalClosure _
  have hEsep : SeparableSpace E := (hCc.image ν).isSeparable.span.closure.separableSpace
  exact exists_density_of_mem_submodule hm hEclosed (hsub E hEclosed hEsep) ν hac fun A hA =>
    VectorMeasure.mem_closedSpan_piSystem_of_measurableSet ν hm hCpi hCuniv hCgen hA

/-- A net indexed by a nonempty directed preorder with values in a pseudometric space is Cauchy if
its composition with every monotone sequence is Cauchy. -/
private theorem cauchy_map_atTop_of_forall_monotone {ι X : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] [PseudoMetricSpace X] (G : ι → X)
    (hmono : ∀ M : ℕ → ι, Monotone M → CauchySeq (G ∘ M)) :
    Cauchy (map G atTop) := by
  by_contra hnc
  rw [Metric.cauchy_iff] at hnc
  push Not at hnc
  obtain ⟨ε, hε, hstep⟩ := hnc inferInstance
  have hjump (m : ι) : ∃ m', m ≤ m' ∧ ε / 2 ≤ dist (G m') (G m) := by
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
  let M : ℕ → ι := fun n => Nat.rec (Classical.arbitrary _) (fun _ m => next m) n
  have hMmono : Monotone M := monotone_nat_of_le_succ fun n => hnext_le (M n)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hmono M hMmono) (ε / 2) (half_pos hε)
  have hbad := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_comm] at hbad
  exact absurd (hnext_dist (M N)) (not_le.2 hbad)

/-- **Separable determination** on a finite measure space for a complete space. -/
private theorem hasRNPWith_of_forall_separable_of_isFiniteMeasure {S X : Type*}
    [m0 : MeasurableSpace S] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {μ : Measure S} [IsFiniteMeasure μ]
    (hsub : ∀ E : Submodule ℝ X, IsClosed (E : Set X) → SeparableSpace E → HasRNPWith E μ) :
    HasRNPWith X μ := by
  refine hasRNPWith_def.2 fun ν _ hac => ?_
  choose G hGm hGint using exists_cg_density hsub ν hac
  have hproj {m₁ m₂ : CGSubSigma m0} (hle : m₁ ≤ m₂) :
      condExpL1Proj X m₁.property.left μ (G m₂) = G m₁ := by
    refine condExpL1Proj_eq_iff.2 ⟨hGm m₁, fun A hA _ => ?_⟩
    rw [hGint m₁ A hA, hGint m₂ A (hle _ hA)]
  have hcauchy : Cauchy (map G (atTop : Filter (CGSubSigma m0))) := by
    refine cauchy_map_atTop_of_forall_monotone G fun M hMmono => ?_
    let m_inf : CGSubSigma m0 :=
      ⟨⨆ n, (M n).val, iSup_le fun n => (M n).property.left,
        MeasurableSpace.CountablyGenerated.iSup fun n => (M n).property.right⟩
    have htend : Tendsto (fun n => G (M n)) atTop
        (𝓝 (condExpL1Proj X m_inf.property.left μ (G m_inf))) := by
      have hconv := tendsto_condExpL1Proj_of_monotone (μ := μ) (fun _ _ hmn => hMmono hmn)
        (fun n => (M n).property.left) (G m_inf)
      exact hconv.congr fun n => hproj (le_iSup (fun k => (M k).val) n)
    exact htend.cauchySeq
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
      exact absurd ((hsub E hEclosed hEsep).completeSpace hμ) hEnc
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
