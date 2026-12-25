/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.BundleDistribution
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ChartCutoff
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution

/-!
# Interior estimates for distributional sections of bundles

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres `V`, `W`, and let `P : Γ(E) → Γ(F)` be a
classical pseudodifferential operator of order `m`, acting on distributional sections through its
density transpose (`ContinuousLinearMap.extendBundleDistributionCLM`). This file proves interior
estimates for `P u` and, when `P` is elliptic, for `u`, where `u` is any distributional section of
`E`.

A distributional section `u` of `E` is read through **section chart cutoffs**
(`TauCeti.SectionChartCutoff`): a chart of `M`, a frame of the dual-density bundle of `E` over its
source and a test function `ψ` on the chart target. For `v : V →L[ℝ] ℝ` the reading is the tempered
distribution `ψ u_v` on `ℝⁿ` (`TauCeti.BundleChartCutoff.localization`), where `u_v` is the
component of `u` along `v`. Let `φ` be the cutoff of a section chart cutoff `C₀`. There is a compact
set `K ⊆ M`, depending only on `P` and `C₀`, such that for all finite families of cutoffs `ψᵢ` for
`F` and `ψ'ᵢ` for `E`, each family having a member that does not vanish at each given point of `K`,
all bases `(bⱼ)` and `(b'ⱼ)` of the dual model fibres and all real `s` and `r`, an elliptic `P`
satisfies

`‖φ u_v‖_{H^{s+m,p}} ≤ c (maxᵢⱼ ‖ψᵢ (P u)_{bⱼ}‖_{H^{s,p}} + maxᵢⱼ ‖ψ'ᵢ u_{b'ⱼ}‖_{H^{r,p}})`

for `1 < p < ∞` and every distributional section `u` for which the right-hand side is finite, with
`c` independent of `u`; in particular `φ u_v ∈ H^{s+m,p}`. The same holds on the Besov scale for
`1 ≤ p, q ≤ ∞`, and with the Hölder norms `C^{k,α}` of `P u` and `C^{k+m,α}` of `u`, `0 < α < 1`,
which is the interior Schauder estimate. The lower-order term is in `H^{r,p}`, `B^r_{p,q}` or
`𝒞^r = B^r_{∞,∞}` for any real `r`, so that `u` need not be a function. Nothing is assumed about `u`
or `P u` away from the cutoffs.

The estimates for smooth sections `u` are
`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesovSpaceCLM_le_add` and its
companions.

## The argument

The density transpose of a properly supported operator sends tests supported in a compact set to
tests supported in a compact set `K`, so the reading `φ (P u)_v` only involves the values of `u` on
tests supported in `K`. The qualitative local mapping theorems, for instance
`TauCeti.BundleTest.IsLocallyMemSobolevAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM`,
then give the estimate for `φ (P u)_v` by the closed graph theorem
(`TauCeti.BundleChartCutoff.exists_forall_norm_le_of_isLocallyAt`). For an elliptic `P` with
parametrix `Q`, write `u = Q (P u) - (Q ∘ P - 1) u` and apply this to `Q`, of order `-m`, and to
`Q ∘ P - 1`, of order `-∞`. The Hölder estimate is the Besov estimate for `p = q = ∞`.

## Main declarations

* `TauCeti.SectionChartCutoff`: the bundle chart cutoffs reading distributional sections.
* `TauCeti.exists_isCompact_forall_norm_besselPotentialSpace_le` and
  `TauCeti.exists_isCompact_forall_norm_besovSpace_le`: interior mapping estimates for `P u`.
* `TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_besselPotentialSpace_le_add` and
  `TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_besovSpace_le_add`: interior
  elliptic estimates in `H^{s,p}` and `B^s_{p,q}`.
* `TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_ckHolderSpace_le_add`: the
  interior Schauder estimate.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (3.32)–(3.34) and (4.6)–(4.11), and Lecture II, (3.1)–(3.8).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles and their action on
  distributional sections).
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped ContDiff Manifold ENNReal NNReal CompactConvergenceCLM Distributions SchwartzMap
  BesselPotentialSpace

namespace TauCeti

open BundleTest

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

variable (n M V E) in
/-- A **section chart cutoff** for the bundle `E`: a chart of `M`, a frame of the dual-density
bundle `Hom(E, |Λ|)` over its source, and a complex test function on the chart target. It reads
distributional sections of `E` as tempered distributions on `ℝⁿ`
(`TauCeti.BundleChartCutoff.localization`). -/
abbrev SectionChartCutoff :=
  BundleChartCutoff 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x : M ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)

/-- The readings of `P u` through `C₀` only involve the values of `u` on tests supported in a fixed
compact set. -/
private theorem exists_isCompact_localization_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (C₀ : SectionChartCutoff n M W F) :
    ∃ K : Set M, IsCompact K ∧ ∀ (v : W →L[ℝ] ℝ) (f : 𝓢(CoordinateSpace n, ℂ)),
      ∃ g g' : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E, closure {x | g x ≠ 0} ⊆ K ∧
        closure {x | g' x ≠ 0} ⊆ K ∧ ∀ u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E,
          C₀.localization v ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) f =
            (u g : ℂ) + Complex.I * (u g' : ℂ) := by
  obtain ⟨K, hK, hPK⟩ :=
    exists_isCompact_forall_tsupport_densityTranspose_sectionPseudodifferentialCLM_subset hP
      C₀.isCompact_support
  refine ⟨K, hK, fun v f ↦ ?_⟩
  obtain ⟨g, g', hg, hg', h⟩ := C₀.exists_localization_apply v f
  exact ⟨_, _, hPK g hg, hPK g' hg', fun u ↦ by
    rw [h, ContinuousLinearMap.extendBundleDistributionCLM_apply,
      ContinuousLinearMap.extendBundleDistributionCLM_apply]⟩

/-- The interior mapping estimate for `P u` between any two Banach spaces `X`, `Y` of tempered
distributions such that the readings of `P u` lie in `Y` when `u` is locally of class `X`. -/
private theorem exists_isCompact_forall_estimate
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (C₀ : SectionChartCutoff n M W F) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
      (C : ι → SectionChartCutoff n M V E) (b : Module.Basis κ ℝ (V →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).nonvanishingSet →
      ∀ {R : (Ω : TopologicalSpace.Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n →
          Prop}, Distribution.IsInvariantLocalRegularity R →
      ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (jX : X →L[ℝ] 𝓢'(CoordinateSpace n, ℂ)) {jY : Y →L[ℝ] 𝓢'(CoordinateSpace n, ℂ)},
        Function.Injective jY →
        (∀ a (Ω : TopologicalSpace.Opens (CoordinateSpace n)) (χ : 𝓓(Ω, ℂ)), ∀ y ∈ Ω,
          R Ω (Distribution.mapCLM (Complex.ofRealCLM ∘L Complex.reCLM)
            (TemperedDistribution.toDistribution Ω
              (TemperedDistribution.smulLeftCLM ℂ (χ : CoordinateSpace n → ℂ) (jX a)))) y) →
      ∀ v : W →L[ℝ] ℝ,
        (∀ u, (∀ x, IsLocallyAt R u x) → C₀.localization v
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ∈ range jY) →
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
          (a : ι × κ → X), (∀ k, jX (a k) = (C k.1).localization (b k.2) u) →
            ∃ y, jY y = C₀.localization v
              ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ∧
                ‖y‖ ≤ c * ‖a‖ := by
  obtain ⟨K, hK, hloc⟩ := exists_isCompact_localization_eq hP C₀
  exact ⟨K, hK, fun C b hKC _ hR _ _ _ _ _ _ _ _ jX _ hjY hjX v hY ↦
    BundleChartCutoff.exists_forall_norm_le_of_isLocallyAt C b hK hKC
      (N := (C₀.localization v) ∘ₗ
        (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap)
      (hloc v) hR jX hjY hjX hY⟩

omit [NeZero n] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] in
/-- The action on distributional sections does not depend on the order assigned to `P`. -/
private theorem extendBundleDistributionCLM_eq_of_mem {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P ∈ sectionClassicalPseudodifferentialOperators m') :
    (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM =
      (sectionPseudodifferentialCLM P hP').extendBundleDistributionCLM := by
  congr 1
  exact ContinuousLinearMap.ext fun t ↦ BundleTest.ext fun x ↦ by
    simp [sectionPseudodifferentialCLM_apply]

/-- The interior elliptic estimate between Banach spaces of tempered distributions: `X` for `P u`,
`X'` for the lower-order term and `Y` for `u`. It needs that operators of order `-m` map functionals
locally of class `X`, and operators of some negative order those locally of class `X'`, to
functionals with readings in `Y`. -/
private theorem exists_isCompact_forall_elliptic_estimate
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (C₀ : SectionChartCutoff n M V E) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
      [Fintype κ'] (C : ι → SectionChartCutoff n M W F) (b : Module.Basis κ ℝ (W →L[ℝ] ℝ))
      (C' : ι' → SectionChartCutoff n M V E) (b' : Module.Basis κ' ℝ (V →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).nonvanishingSet → K ⊆ ⋃ i, (C' i).nonvanishingSet →
      ∀ {R R' : (Ω : TopologicalSpace.Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) →
          CoordinateSpace n → Prop}, Distribution.IsInvariantLocalRegularity R →
        Distribution.IsInvariantLocalRegularity R' →
      ∀ {X X' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (jX : X →L[ℝ] 𝓢'(CoordinateSpace n, ℂ)) (jX' : X' →L[ℝ] 𝓢'(CoordinateSpace n, ℂ))
        {jY : Y →L[ℝ] 𝓢'(CoordinateSpace n, ℂ)}, Function.Injective jY →
        (∀ a (Ω : TopologicalSpace.Opens (CoordinateSpace n)) (χ : 𝓓(Ω, ℂ)), ∀ y ∈ Ω,
          R Ω (Distribution.mapCLM (Complex.ofRealCLM ∘L Complex.reCLM)
            (TemperedDistribution.toDistribution Ω
              (TemperedDistribution.smulLeftCLM ℂ (χ : CoordinateSpace n → ℂ) (jX a)))) y) →
        (∀ a (Ω : TopologicalSpace.Opens (CoordinateSpace n)) (χ : 𝓓(Ω, ℂ)), ∀ y ∈ Ω,
          R' Ω (Distribution.mapCLM (Complex.ofRealCLM ∘L Complex.reCLM)
            (TemperedDistribution.toDistribution Ω
              (TemperedDistribution.smulLeftCLM ℂ (χ : CoordinateSpace n → ℂ) (jX' a)))) y) →
      ∀ v : V →L[ℝ] ℝ,
        (∀ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
          (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (-m)) w,
          (∀ x, IsLocallyAt R w x) → C₀.localization v
            ((sectionPseudodifferentialCLM Q hQ).extendBundleDistributionCLM w) ∈ range jY) →
        (∃ N : ℕ, ∀ (S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
          (hS : S ∈ sectionClassicalPseudodifferentialOperators (-N)) u,
          (∀ x, IsLocallyAt R' u x) → C₀.localization v
            ((sectionPseudodifferentialCLM S hS).extendBundleDistributionCLM u) ∈ range jY) →
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
          (a : ι × κ → X) (a' : ι' × κ' → X'),
          (∀ k, jX (a k) = (C k.1).localization (b k.2)
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) →
          (∀ k, jX' (a' k) = (C' k.1).localization (b' k.2) u) →
            ∃ y, jY y = C₀.localization v u ∧ ‖y‖ ≤ c * (‖a‖ + ‖a'‖) := by
  obtain ⟨Q, hQ, hQN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have hS := (hQN 0).2
  obtain ⟨K, hK, hKQ⟩ := exists_isCompact_forall_estimate hQ C₀
  obtain ⟨K', hK', hKS⟩ := exists_isCompact_forall_estimate hS C₀
  refine ⟨K ∪ K', hK.union hK', fun C b C' b' hKC hKC' R R' hR hR' X X' Y _ _ _ _ _ _ _ _ _ jX jX'
    jY hjY hjX hjX' v hY ⟨N, hY'⟩ ↦ ?_⟩
  obtain ⟨c, hc, h⟩ := hKQ C b (subset_union_left.trans hKC) hR jX hjY hjX v (hY Q hQ)
  obtain ⟨c', _, h'⟩ := hKS C' b' (subset_union_right.trans hKC') hR' jX' hjY hjX' v
    fun u hu ↦ extendBundleDistributionCLM_eq_of_mem hS (hQN N).2 ▸ hY' _ _ u hu
  refine ⟨max c c', le_max_of_le_left hc, fun u a a' ha ha' ↦ ?_⟩
  -- `u = Q (P u) - (Q ∘ P - 1) u`.
  obtain ⟨y, hy, hyc⟩ := h _ a ha
  obtain ⟨y', hy', hyc'⟩ := h' u a' ha'
  refine ⟨y - y', ?_, ?_⟩
  · rw [map_sub, hy, hy', ← map_sub,
      ← extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp_sub hP hQ hS u,
      sub_sub_cancel]
  · calc ‖y - y'‖ ≤ ‖y‖ + ‖y'‖ := norm_sub_le _ _
      _ ≤ max c c' * ‖a‖ + max c c' * ‖a'‖ := add_le_add
          (hyc.trans (by gcongr; exact le_max_left _ _))
          (hyc'.trans (by gcongr; exact le_max_right _ _))
      _ = max c c' * (‖a‖ + ‖a'‖) := by ring

/-! ### Interior estimates in `H^{s,p}` -/

section Sobolev

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Interior `H^{s,p}` estimate for `P u`.** Let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m`, and `φ` the cutoff of a section chart cutoff `C₀` for `F`.
There is a compact set `K ⊆ M` with the following property. Let `ψᵢ` be the cutoffs of finitely many
section chart cutoffs for `E`, one of which does not vanish at each given point of `K`, and let
`(bⱼ)` be a basis of `V →L[ℝ] ℝ`. For `1 < p < ∞`, real `s` and `v : W →L[ℝ] ℝ` there is a constant
`c` such that every distributional section `u` of `E` with `ψᵢ u_{bⱼ} ∈ H^{s,p}` has
`φ (P u)_v ∈ H^{s-m,p}` and

`‖φ (P u)_v‖_{H^{s-m,p}} ≤ c maxᵢⱼ ‖ψᵢ u_{bⱼ}‖_{H^{s,p}}`. -/
theorem exists_isCompact_forall_norm_besselPotentialSpace_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (C₀ : SectionChartCutoff n M W F) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
      (C : ι → SectionChartCutoff n M V E) (b : Module.Basis κ ℝ (V →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).nonvanishingSet → 1 < p → p ≠ (∞ : ℝ≥0∞) → ∀ (s : ℝ) (v : W →L[ℝ] ℝ),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
          (a : ι × κ → H^{s, p}(CoordinateSpace n, ℂ)),
          (∀ k, (a k).toDistr = (C k.1).localization (b k.2) u) →
            ∃ y : H^{s - m, p}(CoordinateSpace n, ℂ), y.toDistr = C₀.localization v
              ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ∧
                ‖y‖ ≤ c * ‖a‖ := by
  obtain ⟨K, hK, h⟩ := exists_isCompact_forall_estimate hP C₀
  refine ⟨K, hK, fun C b hKC hp hp_top s v ↦ ?_⟩
  simpa using h C b hKC
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top)
    ((BesselPotentialSpace.toDistrCLM _ ℂ s p).restrictScalars ℝ)
    (jY := (BesselPotentialSpace.toDistrCLM _ ℂ (s - m) p).restrictScalars ℝ)
    BesselPotentialSpace.toDistrCLM_injective
    (fun a Ω χ y hy ↦ by
      simpa using ((a.memSobolev_toDistr.smulLeftCLM_testFunction hp hp_top χ)
        |>.isLocallyMemSobolevAt_re_toDistribution hp hp_top hy)) v fun u hu ↦
      ⟨(C₀.memSobolev_localization hp hp_top (fun x _ ↦ (isLocallyMemSobolevAt_def.2 (hu x)
        ).extendBundleDistributionCLM_sectionPseudodifferentialCLM hP hp hp_top)
          v).toBesselPotentialSpace, by simp⟩

/-- **Interior elliptic estimate for distributional sections in `H^{s,p}`.** Let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, and `φ` the
cutoff of a section chart cutoff `C₀` for `E`. There is a compact set `K ⊆ M` with the following
property. Let `ψᵢ` and `ψ'ᵢ` be the cutoffs of finite families of section chart cutoffs for `F` and
for `E`, each with a member that does not vanish at each given point of `K`, and let `(bⱼ)` and
`(b'ⱼ)` be bases of `W →L[ℝ] ℝ` and `V →L[ℝ] ℝ`. For `1 < p < ∞`, real `s` and `r` and
`v : V →L[ℝ] ℝ` there is a constant `c` such that every distributional section `u` of `E` with
`ψᵢ (P u)_{bⱼ} ∈ H^{s,p}` and `ψ'ᵢ u_{b'ⱼ} ∈ H^{r,p}` has `φ u_v ∈ H^{s+m,p}` and

`‖φ u_v‖_{H^{s+m,p}} ≤ c (maxᵢⱼ ‖ψᵢ (P u)_{bⱼ}‖_{H^{s,p}} + maxᵢⱼ ‖ψ'ᵢ u_{b'ⱼ}‖_{H^{r,p}})`. -/
theorem IsSectionClassicalElliptic.exists_isCompact_forall_norm_besselPotentialSpace_le_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (C₀ : SectionChartCutoff n M V E) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
      [Fintype κ'] (C : ι → SectionChartCutoff n M W F) (b : Module.Basis κ ℝ (W →L[ℝ] ℝ))
      (C' : ι' → SectionChartCutoff n M V E) (b' : Module.Basis κ' ℝ (V →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).nonvanishingSet → K ⊆ ⋃ i, (C' i).nonvanishingSet →
      1 < p → p ≠ (∞ : ℝ≥0∞) → ∀ (s r : ℝ) (v : V →L[ℝ] ℝ),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
          (a : ι × κ → H^{s, p}(CoordinateSpace n, ℂ))
          (a' : ι' × κ' → H^{r, p}(CoordinateSpace n, ℂ)),
          (∀ k, (a k).toDistr = (C k.1).localization (b k.2)
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) →
          (∀ k, (a' k).toDistr = (C' k.1).localization (b' k.2) u) →
            ∃ y : H^{s + m, p}(CoordinateSpace n, ℂ),
              y.toDistr = C₀.localization v u ∧ ‖y‖ ≤ c * (‖a‖ + ‖a'‖) := by
  obtain ⟨K, hK, h⟩ := exists_isCompact_forall_elliptic_estimate hP hPe C₀
  refine ⟨K, hK, fun C b C' b' hKC hKC' hp hp_top s r v ↦ ?_⟩
  have hj (t : ℝ) (a : H^{t, p}(CoordinateSpace n, ℂ))
      (Ω : TopologicalSpace.Opens (CoordinateSpace n)) (χ : 𝓓(Ω, ℂ)) (y) (hy : y ∈ Ω) :=
    (a.memSobolev_toDistr.smulLeftCLM_testFunction hp hp_top χ)
      |>.isLocallyMemSobolevAt_re_toDistribution hp hp_top hy
  obtain ⟨N, hN⟩ := exists_nat_ge (s + m - r)
  simpa using h C b C' b' hKC hKC'
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top)
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt r hp hp_top)
    ((BesselPotentialSpace.toDistrCLM _ ℂ s p).restrictScalars ℝ)
    ((BesselPotentialSpace.toDistrCLM _ ℂ r p).restrictScalars ℝ)
    (jY := (BesselPotentialSpace.toDistrCLM _ ℂ (s + m) p).restrictScalars ℝ)
    BesselPotentialSpace.toDistrCLM_injective (by simpa using hj s) (by simpa using hj r) v
    (fun Q hQ w hw ↦ ⟨(C₀.memSobolev_localization (s := s + m) hp hp_top (fun x _ ↦ by
      simpa using (isLocallyMemSobolevAt_def.2 (hw x)
        ).extendBundleDistributionCLM_sectionPseudodifferentialCLM hQ hp hp_top)
          v).toBesselPotentialSpace, by simp⟩)
    ⟨N, fun S hS u hu ↦ ⟨(C₀.memSobolev_localization (s := s + m) hp hp_top (fun x _ ↦
      ((isLocallyMemSobolevAt_def.2 (hu x)
        ).extendBundleDistributionCLM_sectionPseudodifferentialCLM hS hp hp_top).of_le
          (by linarith)) v).toBesselPotentialSpace, by simp⟩⟩

end Sobolev

/-! ### Interior estimates on the Besov scale -/

section Besov

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Interior Besov estimate for `P u`.** For `1 ≤ p, q ≤ ∞` the estimate
`TauCeti.exists_isCompact_forall_norm_besselPotentialSpace_le` holds on the Besov scale: every
distributional section `u` of `E` with `ψᵢ u_{bⱼ} ∈ B^s_{p,q}` has `φ (P u)_v ∈ B^{s-m}_{p,q}` and

`‖φ (P u)_v‖_{B^{s-m}_{p,q}} ≤ c maxᵢⱼ ‖ψᵢ u_{bⱼ}‖_{B^s_{p,q}}`.

For `p = q = ∞` this is the estimate `𝒞^s → 𝒞^{s-m}` between Hölder–Zygmund spaces. -/
theorem exists_isCompact_forall_norm_besovSpace_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (C₀ : SectionChartCutoff n M W F) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
      (C : ι → SectionChartCutoff n M V E) (b : Module.Basis κ ℝ (V →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).nonvanishingSet →
      ∀ (β : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (v : W →L[ℝ] ℝ),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
          (a : ι × κ → BesovSpace ℂ β s p q),
          (∀ k, (a k).toDistr = (C k.1).localization (b k.2) u) →
            ∃ y : BesovSpace ℂ β (s - m) p q, y.toDistr = C₀.localization v
              ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ∧
                ‖y‖ ≤ c * ‖a‖ := by
  obtain ⟨K, hK, h⟩ := exists_isCompact_forall_estimate hP C₀
  refine ⟨K, hK, fun C b hKC β s v ↦ ?_⟩
  simpa using h C b hKC
    (Distribution.isInvariantLocalRegularity_isLocallyMemBesovAt β p q s)
    ((BesovSpace.toDistrCLM ℂ β s p q).restrictScalars ℝ)
    (jY := (BesovSpace.toDistrCLM ℂ β (s - m) p q).restrictScalars ℝ)
    BesovSpace.toDistrCLM_injective
    (fun a Ω χ y hy ↦ by
      simpa using (a.memBesov_toDistr.smulLeftCLM_testFunction χ
        |>.isLocallyMemBesovAt_toDistribution hy).re) v fun u hu ↦
      ⟨(C₀.memBesov_localization (fun x _ ↦ (isLocallyMemBesovAt_def.2 (hu x)
        ).extendBundleDistributionCLM_sectionPseudodifferentialCLM hP) v).toBesovSpace, by simp⟩

/-- **Interior elliptic estimate for distributional sections on the Besov scale.** For
`1 ≤ p, q ≤ ∞` the estimate
`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_besselPotentialSpace_le_add` holds
on the Besov scale: every distributional section `u` of `E` with `ψᵢ (P u)_{bⱼ} ∈ B^s_{p,q}` and
`ψ'ᵢ u_{b'ⱼ} ∈ B^r_{p,q}` has `φ u_v ∈ B^{s+m}_{p,q}` and

`‖φ u_v‖_{B^{s+m}_{p,q}} ≤ c (maxᵢⱼ ‖ψᵢ (P u)_{bⱼ}‖_{B^s_{p,q}} + maxᵢⱼ ‖ψ'ᵢ u_{b'ⱼ}‖_{B^r_{p,q}})`.
-/
theorem IsSectionClassicalElliptic.exists_isCompact_forall_norm_besovSpace_le_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (C₀ : SectionChartCutoff n M V E) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
      [Fintype κ'] (C : ι → SectionChartCutoff n M W F) (b : Module.Basis κ ℝ (W →L[ℝ] ℝ))
      (C' : ι' → SectionChartCutoff n M V E) (b' : Module.Basis κ' ℝ (V →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).nonvanishingSet → K ⊆ ⋃ i, (C' i).nonvanishingSet →
      ∀ (β : ContDiffBump (0 : CoordinateSpace n)) (s r : ℝ) (v : V →L[ℝ] ℝ),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
          (a : ι × κ → BesovSpace ℂ β s p q) (a' : ι' × κ' → BesovSpace ℂ β r p q),
          (∀ k, (a k).toDistr = (C k.1).localization (b k.2)
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) →
          (∀ k, (a' k).toDistr = (C' k.1).localization (b' k.2) u) →
            ∃ y : BesovSpace ℂ β (s + m) p q,
              y.toDistr = C₀.localization v u ∧ ‖y‖ ≤ c * (‖a‖ + ‖a'‖) := by
  obtain ⟨K, hK, h⟩ := exists_isCompact_forall_elliptic_estimate hP hPe C₀
  refine ⟨K, hK, fun C b C' b' hKC hKC' β s r v ↦ ?_⟩
  have hj (t : ℝ) (a : BesovSpace ℂ β t p q)
      (Ω : TopologicalSpace.Opens (CoordinateSpace n)) (χ : 𝓓(Ω, ℂ)) (y) (hy : y ∈ Ω) :=
    (a.memBesov_toDistr.smulLeftCLM_testFunction χ |>.isLocallyMemBesovAt_toDistribution hy).re
  obtain ⟨N, hN⟩ := exists_nat_ge (s + m - r)
  simpa using h C b C' b' hKC hKC'
    (Distribution.isInvariantLocalRegularity_isLocallyMemBesovAt β p q s)
    (Distribution.isInvariantLocalRegularity_isLocallyMemBesovAt β p q r)
    ((BesovSpace.toDistrCLM ℂ β s p q).restrictScalars ℝ)
    ((BesovSpace.toDistrCLM ℂ β r p q).restrictScalars ℝ)
    (jY := (BesovSpace.toDistrCLM ℂ β (s + m) p q).restrictScalars ℝ)
    BesovSpace.toDistrCLM_injective (by simpa using hj s) (by simpa using hj r) v
    (fun Q hQ w hw ↦ ⟨(C₀.memBesov_localization (s := s + m) (fun x _ ↦ by
      simpa using (isLocallyMemBesovAt_def.2 (hw x)
        ).extendBundleDistributionCLM_sectionPseudodifferentialCLM hQ) v).toBesovSpace, by simp⟩)
    ⟨N, fun S hS u hu ↦ ⟨(C₀.memBesov_localization (s := s + m) (fun x _ ↦
      ((isLocallyMemBesovAt_def.2 (hu x)
        ).extendBundleDistributionCLM_sectionPseudodifferentialCLM hS).mono
          (by linarith) le_rfl) v).toBesovSpace, by simp⟩⟩

end Besov

/-! ### The interior Schauder estimate -/

/-- **Interior Schauder estimate for distributional sections.** Let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m`, and `φ` the cutoff of a section chart
cutoff `C₀` for `E`. There is a compact set `K ⊆ M` such that, for cutoffs `ψᵢ` for `F` and `ψ'ᵢ`
for `E` and bases `(bⱼ)` and `(b'ⱼ)` as in
`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_besselPotentialSpace_le_add`, the
following holds. Let `k` and `l = k + m` be natural numbers, `0 < α < 1`, `r` real and
`v : V →L[ℝ] ℝ`. There is a constant `c` such that, for every distributional section `u` of `E`
for which `ψᵢ (P u)_{bⱼ}` is a function `fᵢⱼ ∈ C^{k,α}` and `ψ'ᵢ u_{b'ⱼ} ∈ 𝒞^r = B^r_{∞,∞}`, the
distribution `φ u_v` is a function `g ∈ C^{l,α}` with

`‖g‖_{C^{l,α}} ≤ c (maxᵢⱼ ‖fᵢⱼ‖_{C^{k,α}} + maxᵢⱼ ‖ψ'ᵢ u_{b'ⱼ}‖_{𝒞^r})`. -/
theorem IsSectionClassicalElliptic.exists_isCompact_forall_norm_ckHolderSpace_le_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (C₀ : SectionChartCutoff n M V E) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
      [Fintype κ'] (C : ι → SectionChartCutoff n M W F) (b : Module.Basis κ ℝ (W →L[ℝ] ℝ))
      (C' : ι' → SectionChartCutoff n M V E) (b' : Module.Basis κ' ℝ (V →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).nonvanishingSet → K ⊆ ⋃ i, (C' i).nonvanishingSet →
      ∀ (β : ContDiffBump (0 : CoordinateSpace n)) {k l : ℕ} {α : ℝ≥0}, (k : ℝ) + m = l →
        0 < α → α < 1 → ∀ (r : ℝ) (v : V →L[ℝ] ℝ),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
          (f : ι × κ → CkHolderSpace k α (CoordinateSpace n) ℂ)
          (a' : ι' × κ' → BesovSpace ℂ β r ∞ ∞),
          (∀ j, (BoundedContinuousFunction.toLpTop volume ℂ (f j).toBoundedContinuousFunction :
              𝓢'(CoordinateSpace n, ℂ)) = (C j.1).localization (b j.2)
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) →
          (∀ j, (a' j).toDistr = (C' j.1).localization (b' j.2) u) →
            ∃ g : CkHolderSpace l α (CoordinateSpace n) ℂ,
              (BoundedContinuousFunction.toLpTop volume ℂ g.toBoundedContinuousFunction :
                𝓢'(CoordinateSpace n, ℂ)) = C₀.localization v u ∧
              ‖g‖ ≤ c * (‖f‖ + ‖a'‖) := by
  obtain ⟨K, hK, h⟩ := hPe.exists_isCompact_forall_norm_besovSpace_le_add (p := ∞) (q := ∞) hP C₀
  refine ⟨K, hK, fun C b C' b' hKC hKC' β k l α hkl hα0 hα1 r v ↦ ?_⟩
  obtain ⟨c, hc, hest⟩ := h C b C' b' hKC hKC' β (k + α) r v
  rw [show (k : ℝ) + α + m = l + α by rw [← hkl]; ring] at hest
  set J := BesovSpace.ofCkHolderSpace ℂ β k α
  set J' := BesovSpace.toCkHolderSpace ℂ β l hα0 hα1
  refine ⟨‖J'‖ * (c * max ‖J‖ 1), by positivity, fun u f a' hf ha' ↦ ?_⟩
  obtain ⟨y, hy, hyc⟩ := hest u (fun j ↦ J (f j)) a'
    (fun j ↦ (BesovSpace.toDistr_ofCkHolderSpace β k (f j)).trans (hf j)) ha'
  refine ⟨J' y, (BesovSpace.toLpTop_toCkHolderSpace β l hα0 hα1 y).trans hy,
    (J'.le_opNorm y).trans ?_⟩
  have hJ : ‖fun j ↦ J (f j)‖ ≤ max ‖J‖ 1 * ‖f‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ (J.le_opNorm _).trans
      (mul_le_mul (le_max_left _ _) (norm_le_pi_norm f j) (norm_nonneg _) (by positivity))
  have ha : ‖a'‖ ≤ max ‖J‖ 1 * ‖a'‖ := le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
  calc ‖J'‖ * ‖y‖ ≤ ‖J'‖ * (c * (max ‖J‖ 1 * ‖f‖ + max ‖J‖ 1 * ‖a'‖)) := by
        gcongr
        exact hyc.trans (by gcongr)
    _ = ‖J'‖ * (c * max ‖J‖ 1) * (‖f‖ + ‖a'‖) := by ring

end TauCeti
