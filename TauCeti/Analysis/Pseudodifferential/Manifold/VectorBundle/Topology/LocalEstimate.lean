/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ChartCutoff
import TauCeti.Analysis.LocallyConvex.Polynormable
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Distribution
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Localization
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Complete
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Interior estimates with constants controlled by seminorms of the operator

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, not necessarily compact, and let `E`, `F`
be smooth complex vector bundles over `M` with finite-dimensional model fibres `V`, `W`. The
classical pseudodifferential operators `P : Γ(E) → Γ(F)` of order `m` are topologized by the
coefficient and remainder seminorms of their local symbols
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`). This file proves that
the constants in the interior mapping estimates for `P` are continuous seminorms of `P`.

As in `TauCeti.exists_isCompact_forall_norm_besovSpace_sectionPseudodifferentialCLM_le`,
distributional sections are read through section chart cutoffs (`TauCeti.SectionChartCutoff`). Let
`φ` be the cutoff of a section chart cutoff `C₀` for `F`, let `K ⊆ M` be compact, let `ψᵢ` be the
cutoffs of finitely many section chart cutoffs for `E`, one of which does not vanish at each given
point of `K`, and let `(bⱼ)` be a basis of the dual of `V`. For real `s`, `1 ≤ p, q ≤ ∞` and
`v : W →L[ℝ] ℝ` there is a continuous seminorm `ρ` on the operators of order `m` with

`‖φ (P u)_v‖_{B^{s-m}_{p,q}} ≤ ρ(P) maxᵢⱼ ‖ψᵢ u_{bⱼ}‖_{B^s_{p,q}}`

for all distributional sections `u` for which the right-hand side is finite and all `P` such that
`P u` vanishes on the support of `C₀` whenever `u` vanishes near `K`. For `p = q = ∞` this is the
estimate `𝒞^s → 𝒞^{s-m}` between Hölder–Zygmund spaces, for every real `s` and `m`. The same holds
for `H^{s,p}`, `1 < p < ∞`, and for the Hölder spaces `C^{k,α}`, `0 < α < 1`.

Every `P` satisfies the condition on supports for some compact `K`, by proper support
(`TauCeti.IsSectionProperlySupported`), but `K` cannot be chosen locally uniformly in `P` when `M`
is not compact: the topology does not control the supports of the kernels, and the readings `ψᵢ u`
do not control `u` away from `K`. For fixed `K` the condition defines a linear subspace of the
operators, so the estimate applies to differences `P - Q`: on this subspace the localized operator
`u ↦ φ (P u)_v` depends continuously on `P` in the operator norm.

## The argument

Let `f = 1` near the support of `C₀` and `g = 1` near `K` be smooth functions of compact support,
that of `g` being contained in the union of the sets `{ψᵢ ≠ 0}`. The readings of `P u` and of
`f P g u` through `C₀` agree. The operator `f P g` is the image `S (L P)` of a finite tuple `L P` of
classical symbols under continuous linear maps `L` and `S`
(`TauCeti.sectionClassicalPseudodifferentialOperators.exists_forall_apply_eq_smul_comp_smul`).
Tuples of classical symbols form a Fréchet space, so by the closed graph theorem
(`TauCeti.BundleChartCutoff.exists_continuousLinearMap_of_isLocallyAt`) the localized operator
attached to `S a` depends continuously on `a` in the operator norm, and its norm at `a = L P` is
dominated by a continuous seminorm of `P`.

## Main results

* `TauCeti.exists_seminorm_forall_norm_besselPotentialSpace_sectionPseudodifferentialCLM_le`: the
  estimate `H^{s,p} → H^{s-m,p}` for `1 < p < ∞`.
* `TauCeti.exists_seminorm_forall_norm_besovSpace_sectionPseudodifferentialCLM_le`: the estimate
  `B^s_{p,q} → B^{s-m}_{p,q}` for `1 ≤ p, q ≤ ∞`, including `𝒞^s → 𝒞^{s-m}`.
* `TauCeti.exists_seminorm_forall_norm_ckHolderSpace_sectionPseudodifferentialCLM_le`: the estimate
  `C^{k,α} → C^{l,α}` for `k = l + m` and `0 < α < 1`.
* `TauCeti.exists_isCompact_forall_norm_besselPotentialSpace_sectionPseudodifferentialCLM_le` and
  `TauCeti.exists_isCompact_forall_norm_besovSpace_sectionPseudodifferentialCLM_le`: the estimates
  for a single operator `P`, with `K` given by the proper support of `P`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (3.32)–(3.34) and (4.6)–(4.11).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1.
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped ContDiff Manifold ENNReal NNReal CompactConvergenceCLM Distributions SchwartzMap
  BesselPotentialSpace Topology

namespace TauCeti

open BundleTest sectionClassicalPseudodifferentialOperators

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
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] {m : ℝ}

/-! ### Readings of localized operators -/

/-- Let `f = 1` on `L` and `g = 1` near `K`, and suppose that `P u` vanishes on `L` whenever `u`
vanishes near `K`. Then `P` and `f P g` have the same density transposes on the dual-density tests
supported in `L`. -/
private theorem densityTranspose_smul_comp_smul_apply_eq
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {K L : Set M}
    (hPK : ∀ u, (∀ᶠ x in 𝓝ˢ K, u x = 0) → ∀ x ∈ L, P u x = 0)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hf : ∀ x ∈ L, f x = 1)
    (hg : ∀ᶠ x in 𝓝ˢ K, g x = 1)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQP : Q = ContMDiffMap.ofReal f • (P ∘ₗ (ContMDiffMap.ofReal g • LinearMap.id)))
    {φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F} (hφ : closure {x | φ x ≠ 0} ⊆ L) :
    (sectionPseudodifferentialCLM Q hQ).densityTranspose φ =
      (sectionPseudodifferentialCLM P hP).densityTranspose φ := by
  refine ofSectionApplyCLM_injective (ContinuousLinearMap.ext fun t ↦ ?_)
  rw [ofSectionApplyCLM_apply, ofSectionApplyCLM_apply,
    BundleDistribution.ofSection_apply (t.contMDiff.continuous.locallyIntegrableSection _),
    BundleDistribution.ofSection_apply (t.contMDiff.continuous.locallyIntegrableSection _),
    integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply,
    integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply]
  congr 1
  funext x
  by_cases hx : φ x = 0
  · simp [hx]
  have hxL := hφ (subset_closure hx)
  rw [sectionPseudodifferentialCLM_apply, sectionPseudodifferentialCLM_apply, hQP]
  set u := ((ofCompactlySupported _ V E).symm t).val
  have h := hPK (u - ContMDiffMap.ofReal g • u) (hg.mono fun y hy ↦ by
    simp [hy]) x hxL
  rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h
  simp [hf x hxL, h]

/-- The readings of `(T a) u` through `C₀`, for a family of operators `T a` depending additively and
continuously on `a` in an F-space and vanishing on the sections vanishing near the compact set `K`,
are given by bounded operators between Banach spaces of tempered distributions, applied to the
readings of `u` near `K` and depending continuously on `a` in the operator norm. -/
private theorem exists_continuousLinearMap_forall_localization_eq
    {A : Type*} [AddCommGroup A] [Module ℝ A] [UniformSpace A] [IsUniformAddGroup A]
    [CompleteSpace A] [(𝓝 (0 : A)).IsCountablyGenerated] [T0Space A] [ContinuousSMul ℝ A]
    {T : A →+ sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m} (hT : Continuous T) {K : Set M} (hK : IsCompact K)
    (hTK : ∀ a u, (∀ᶠ x in 𝓝ˢ K, u x = 0) → (T a).val u = 0)
    (C₀ : SectionChartCutoff n M W F) {ι κ : Type*} [Finite ι] [Finite κ]
    (C : ι → SectionChartCutoff n M V E) (b : Module.Basis κ ℝ (V →L[ℝ] ℝ))
    (hKC : K ⊆ ⋃ i, (C i).support)
    {R : (Ω : TopologicalSpace.Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n → Prop}
    (hR : Distribution.IsInvariantLocalRegularity R)
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (jX : X →L[ℝ] 𝓢'(CoordinateSpace n, ℂ)) {jY : Y →L[ℝ] 𝓢'(CoordinateSpace n, ℂ)}
    (hjY : Function.Injective jY)
    (hjX : ∀ a (Ω : TopologicalSpace.Opens (CoordinateSpace n)) (χ : 𝓓(Ω, ℂ)), ∀ y ∈ Ω,
      R Ω (Distribution.mapCLM (Complex.ofRealCLM ∘L Complex.reCLM)
        (TemperedDistribution.toDistribution Ω
          (TemperedDistribution.smulLeftCLM ℂ (χ : CoordinateSpace n → ℂ) (jX a)))) y)
    (v : W →L[ℝ] ℝ)
    (hY : ∀ a u, (∀ x, IsLocallyAt R u x) → C₀.localization v
      ((sectionPseudodifferentialCLM (T a).val (T a).property).extendBundleDistributionCLM u) ∈
        range jY) :
    ∃ Λ : A →L[ℝ] (ι × κ → X) →L[ℝ] Y, ∀ (a : A)
      (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) (x : ι × κ → X),
        (∀ k, jX (x k) = (C k.1).localization (b k.2) u) → jY (Λ a x) = C₀.localization v
          ((sectionPseudodifferentialCLM (T a).val (T a).property).extendBundleDistributionCLM u)
      := by
  have hadd (a a' : A) := extendBundleDistributionCLM_sectionPseudodifferentialCLM_add
    (T a).property (T a').property (T a + T a').property
  let N : A →+ BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ] 𝓢'(CoordinateSpace n, ℂ) :=
    AddMonoidHom.mk' (fun a ↦ C₀.localization v ∘ₗ (sectionPseudodifferentialCLM (T a).val
      (T a).property).extendBundleDistributionCLM.toLinearMap) fun a a' ↦ LinearMap.ext fun u ↦ by
        simp only [map_add]
        exact (congrArg (C₀.localization v) (DFunLike.congr_fun (hadd a a') u)).trans
          (map_add _ _ _)
  have hN (a u) : N a u = C₀.localization v
    ((sectionPseudodifferentialCLM (T a).val (T a).property).extendBundleDistributionCLM u) := rfl
  refine BundleChartCutoff.exists_continuousLinearMap_of_isLocallyAt C b hK hKC (N := N)
    (fun a f ↦ ?_) (fun u f ↦ ?_) hR jX hjY hjX hY
  · -- The readings only involve the values of `u` on two tests `(T a)ᵗ g`, supported in `K`.
    obtain ⟨g, g', -, -, h⟩ := C₀.exists_localization_apply v f
    exact ⟨_, _,
      tsupport_densityTranspose_sectionPseudodifferentialCLM_subset _ hK.isClosed (hTK a) g,
      tsupport_densityTranspose_sectionPseudodifferentialCLM_subset _ hK.isClosed (hTK a) g',
      fun u ↦ by
        rw [hN, h, ContinuousLinearMap.extendBundleDistributionCLM_apply,
          ContinuousLinearMap.extendBundleDistributionCLM_apply]⟩
  · obtain ⟨g, g', -, -, h⟩ := C₀.exists_localization_apply v f
    simp only [hN, h, ContinuousLinearMap.extendBundleDistributionCLM_apply]
    have hc :=
      continuous_densityTranspose_sectionPseudodifferentialCLM_apply_of_forall_tsupport_subset hT
        hK hTK
    exact (Complex.continuous_ofReal.comp (u.continuous.comp (hc g))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (u.continuous.comp (hc g'))))

/-- The controlled interior mapping estimate between any two Banach spaces `X`, `Y` of tempered
distributions such that the readings of `P u` lie in `Y`, for all operators `P` of order `m`, when
`u` is locally of class `X`. -/
private theorem exists_seminorm_forall_estimate {K : Set M} (hK : IsCompact K)
    (C₀ : SectionChartCutoff n M W F) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → SectionChartCutoff n M V E) (b : Module.Basis κ ℝ (V →L[ℝ] ℝ))
    (hKC : K ⊆ ⋃ i, (C i).support)
    {R : (Ω : TopologicalSpace.Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n → Prop}
    (hR : Distribution.IsInvariantLocalRegularity R)
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (jX : X →L[ℝ] 𝓢'(CoordinateSpace n, ℂ)) {jY : Y →L[ℝ] 𝓢'(CoordinateSpace n, ℂ)}
    (hjY : Function.Injective jY)
    (hjX : ∀ a (Ω : TopologicalSpace.Opens (CoordinateSpace n)) (χ : 𝓓(Ω, ℂ)), ∀ y ∈ Ω,
      R Ω (Distribution.mapCLM (Complex.ofRealCLM ∘L Complex.reCLM)
        (TemperedDistribution.toDistribution Ω
          (TemperedDistribution.smulLeftCLM ℂ (χ : CoordinateSpace n → ℂ) (jX a)))) y)
    (v : W →L[ℝ] ℝ)
    (hY : ∀ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hP : P ∈ sectionClassicalPseudodifferentialOperators m) u, (∀ x, IsLocallyAt R u x) →
        C₀.localization v
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ∈ range jY) :
    ∃ ρ : Seminorm ℂ (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m), Continuous ρ ∧
      ∀ P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m, (∀ u, (∀ᶠ x in 𝓝ˢ K, u x = 0) → ∀ x ∈ C₀.tsupport, P.val u x = 0) →
        ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) (a : ι × κ → X),
          (∀ k, jX (a k) = (C k.1).localization (b k.2) u) →
            ∃ y, jY y = C₀.localization v
              ((sectionPseudodifferentialCLM P.val P.property).extendBundleDistributionCLM u) ∧
                ‖y‖ ≤ ρ P * ‖a‖ := by
  -- Cutoffs `f = 1` near the support of `C₀`, and `g = 1` near `K`, supported where some `ψᵢ ≠ 0`.
  obtain ⟨f, hfc, hf⟩ := C₀.isCompact_tsupport.exists_contMDiffMap_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  obtain ⟨g, hg, hg1, hgc, hgC, -⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset
    𝓘(ℝ, CoordinateSpace n) (isOpen_iUnion fun i ↦ (C i).isOpen_support) hKC
  let g' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ := ⟨g, hg⟩
  obtain ⟨α, _, L, S, hSL, -, hSg⟩ :=
    exists_forall_apply_eq_smul_comp_smul
      (V := V) (E := E) (W := W) (F := F) (m := m)
      (f := ContMDiffMap.ofReal f) (g := ContMDiffMap.ofReal g')
      (ContMDiffMap.hasCompactSupport_ofReal.2 hfc) (ContMDiffMap.hasCompactSupport_ofReal.2 hgc)
  have : ContinuousSMul ℝ (α → ClassicalSymbol n ℂ ℂ m) := IsScalarTower.continuousSMul ℂ
  obtain ⟨Λ, hΛ⟩ := exists_continuousLinearMap_forall_localization_eq (T := S.toAddMonoidHom)
    S.continuous hgc.isCompact (fun a u hu ↦ hSg a u fun x hx ↦ hu.self_of_nhdsSet x
      (ContMDiffMap.tsupport_ofReal g' ▸ hx)) C₀ C b hgC hR jX hjY hjX v
    fun a ↦ hY _ (S a).property
  -- The controlling seminorm dominates the norm of `Λ (L P)`.
  obtain ⟨ρ, hρ, hle⟩ := (Λ.comp (L.restrictScalars ℝ)).exists_seminorm_forall_norm_le ℂ
  refine ⟨ρ, hρ, fun P hPK u a ha ↦ ⟨Λ (L P) a, ?_, ((Λ (L P)).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right (hle P) (norm_nonneg a))⟩⟩
  rw [hΛ (L P) u a ha]
  -- The readings of `f P g u` and of `P u` through `C₀` agree.
  have key {ψ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F}
      (hψ : closure {x | ψ x ≠ 0} ⊆ C₀.tsupport) :=
    densityTranspose_smul_comp_smul_apply_eq P.property hPK
      (fun x hx ↦ hf.self_of_nhdsSet x hx) hg1 (S.toAddMonoidHom (L P)).property (hSL P) hψ
  ext φ
  obtain ⟨ψ, ψ', hψ, hψ', h⟩ := C₀.exists_localization_apply v φ
  rw [h, h]
  simp only [ContinuousLinearMap.extendBundleDistributionCLM_apply]
  rw [key hψ, key hψ']

/-! ### The estimates in `H^{s,p}`, Besov and Hölder spaces -/

/-- **Interior `H^{s,p}` estimate with constant a seminorm of the operator.** Let `φ` be the cutoff
of a section chart cutoff `C₀` for `F`, let `K ⊆ M` be compact, let `ψᵢ` be the cutoffs of finitely
many section chart cutoffs for `E`, one of which does not vanish at each given point of `K`, and let
`(bⱼ)` be a basis of `V →L[ℝ] ℝ`. For `1 < p < ∞`, real `s` and `v : W →L[ℝ] ℝ` there is a
continuous seminorm `ρ` on the classical pseudodifferential operators `Γ(E) → Γ(F)` of order `m`
with the following property. If `P u` vanishes on the support of `C₀` whenever the smooth section
`u` vanishes near `K`, then every distributional section `u` of `E` with `ψᵢ u_{bⱼ} ∈ H^{s,p}` has
`φ (P u)_v ∈ H^{s-m,p}` and

`‖φ (P u)_v‖_{H^{s-m,p}} ≤ ρ(P) maxᵢⱼ ‖ψᵢ u_{bⱼ}‖_{H^{s,p}}`. -/
theorem exists_seminorm_forall_norm_besselPotentialSpace_sectionPseudodifferentialCLM_le
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {K : Set M}
    (hK : IsCompact K) (C₀ : SectionChartCutoff n M W F) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → SectionChartCutoff n M V E) (b : Module.Basis κ ℝ (V →L[ℝ] ℝ))
    (hKC : K ⊆ ⋃ i, (C i).support) (s : ℝ) (v : W →L[ℝ] ℝ) :
    ∃ ρ : Seminorm ℂ (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m), Continuous ρ ∧
      ∀ P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m, (∀ u, (∀ᶠ x in 𝓝ˢ K, u x = 0) → ∀ x ∈ C₀.tsupport, P.val u x = 0) →
        ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
          (a : ι × κ → H^{s, p}(CoordinateSpace n, ℂ)),
          (∀ k, (a k).toDistr = (C k.1).localization (b k.2) u) →
            ∃ y : H^{s - m, p}(CoordinateSpace n, ℂ), y.toDistr = C₀.localization v
              ((sectionPseudodifferentialCLM P.val P.property).extendBundleDistributionCLM u) ∧
                ‖y‖ ≤ ρ P * ‖a‖ := by
  simpa using exists_seminorm_forall_estimate (m := m) hK C₀ C b hKC
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top)
    ((BesselPotentialSpace.toDistrCLM _ ℂ s p).restrictScalars ℝ)
    (jY := (BesselPotentialSpace.toDistrCLM _ ℂ (s - m) p).restrictScalars ℝ)
    BesselPotentialSpace.toDistrCLM_injective
    (fun a Ω χ y hy ↦ by
      simpa using ((a.memSobolev_toDistr.smulLeftCLM_testFunction hp hp_top χ)
        |>.isLocallyMemSobolevAt_re_toDistribution hp hp_top hy)) v fun P hP u hu ↦
      ⟨(C₀.memSobolev_localization hp hp_top (fun x _ ↦ (isLocallyMemSobolevAt_def.2 (hu x)
        ).extendBundleDistributionCLM_sectionPseudodifferentialCLM hP hp hp_top)
          v).toBesselPotentialSpace, by simp⟩

/-- **Interior `H^{s,p}` estimate for `P u`.** Let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m`, and `φ` the cutoff of a section chart cutoff `C₀` for `F`.
There is a compact set `K ⊆ M` with the following property. Let `ψᵢ` be the cutoffs of finitely many
section chart cutoffs for `E`, one of which does not vanish at each given point of `K`, and let
`(bⱼ)` be a basis of `V →L[ℝ] ℝ`. For `1 < p < ∞`, real `s` and `v : W →L[ℝ] ℝ` there is a constant
`c` such that every distributional section `u` of `E` with `ψᵢ u_{bⱼ} ∈ H^{s,p}` has
`φ (P u)_v ∈ H^{s-m,p}` and

`‖φ (P u)_v‖_{H^{s-m,p}} ≤ c maxᵢⱼ ‖ψᵢ u_{bⱼ}‖_{H^{s,p}}`.

For a constant that is a continuous seminorm of `P`, for a given compact set `K`, see
`TauCeti.exists_seminorm_forall_norm_besselPotentialSpace_sectionPseudodifferentialCLM_le`. -/
theorem exists_isCompact_forall_norm_besselPotentialSpace_sectionPseudodifferentialCLM_le
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (C₀ : SectionChartCutoff n M W F) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
      (C : ι → SectionChartCutoff n M V E) (b : Module.Basis κ ℝ (V →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).support → 1 < p → p ≠ (∞ : ℝ≥0∞) → ∀ (s : ℝ) (v : W →L[ℝ] ℝ),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
          (a : ι × κ → H^{s, p}(CoordinateSpace n, ℂ)),
          (∀ k, (a k).toDistr = (C k.1).localization (b k.2) u) →
            ∃ y : H^{s - m, p}(CoordinateSpace n, ℂ), y.toDistr = C₀.localization v
              ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ∧
                ‖y‖ ≤ c * ‖a‖ := by
  obtain ⟨K, hK, -, hPK⟩ :=
    isSectionProperlySupported_iff.1 (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1
      C₀.tsupport C₀.isCompact_tsupport
  refine ⟨K, hK, fun C b hKC hp hp_top s v ↦ ?_⟩
  obtain ⟨ρ, -, h⟩ :=
    exists_seminorm_forall_norm_besselPotentialSpace_sectionPseudodifferentialCLM_le
      (m := m) hp hp_top hK C₀ C b hKC s v
  exact ⟨ρ ⟨P, hP⟩, apply_nonneg ρ _, h ⟨P, hP⟩ hPK⟩

/-- **Interior Besov estimate with constant a seminorm of the operator.** For `1 ≤ p, q ≤ ∞` the
estimate `TauCeti.exists_seminorm_forall_norm_besselPotentialSpace_sectionPseudodifferentialCLM_le`
holds on the Besov scale: for a continuous seminorm `ρ` on the operators of order `m`, for all `P`
such that `P u` vanishes on the support of `C₀` whenever `u` vanishes near `K`, every distributional
section `u` of `E` with `ψᵢ u_{bⱼ} ∈ B^s_{p,q}` has `φ (P u)_v ∈ B^{s-m}_{p,q}` and

`‖φ (P u)_v‖_{B^{s-m}_{p,q}} ≤ ρ(P) maxᵢⱼ ‖ψᵢ u_{bⱼ}‖_{B^s_{p,q}}`.

For `p = q = ∞` this is the estimate `𝒞^s → 𝒞^{s-m}` between Hölder–Zygmund spaces. -/
theorem exists_seminorm_forall_norm_besovSpace_sectionPseudodifferentialCLM_le
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {K : Set M}
    (hK : IsCompact K) (C₀ : SectionChartCutoff n M W F) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → SectionChartCutoff n M V E) (b : Module.Basis κ ℝ (V →L[ℝ] ℝ))
    (hKC : K ⊆ ⋃ i, (C i).support)
    (β : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (v : W →L[ℝ] ℝ) :
    ∃ ρ : Seminorm ℂ (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m), Continuous ρ ∧
      ∀ P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m, (∀ u, (∀ᶠ x in 𝓝ˢ K, u x = 0) → ∀ x ∈ C₀.tsupport, P.val u x = 0) →
        ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
          (a : ι × κ → BesovSpace ℂ β s p q),
          (∀ k, (a k).toDistr = (C k.1).localization (b k.2) u) →
            ∃ y : BesovSpace ℂ β (s - m) p q, y.toDistr = C₀.localization v
              ((sectionPseudodifferentialCLM P.val P.property).extendBundleDistributionCLM u) ∧
                ‖y‖ ≤ ρ P * ‖a‖ := by
  simpa using exists_seminorm_forall_estimate (m := m) hK C₀ C b hKC
    (Distribution.isInvariantLocalRegularity_isLocallyMemBesovAt β p q s)
    ((BesovSpace.toDistrCLM ℂ β s p q).restrictScalars ℝ)
    (jY := (BesovSpace.toDistrCLM ℂ β (s - m) p q).restrictScalars ℝ)
    BesovSpace.toDistrCLM_injective
    (fun a Ω χ y hy ↦ by
      simpa using (a.memBesov_toDistr.smulLeftCLM_testFunction χ
        |>.isLocallyMemBesovAt_toDistribution hy).re) v fun P hP u hu ↦
      ⟨(C₀.memBesov_localization (fun x _ ↦ (isLocallyMemBesovAt_def.2 (hu x)
        ).extendBundleDistributionCLM_sectionPseudodifferentialCLM hP) v).toBesovSpace, by simp⟩

/-- **Interior Besov estimate for `P u`.** For `1 ≤ p, q ≤ ∞` the estimate
`TauCeti.exists_isCompact_forall_norm_besselPotentialSpace_sectionPseudodifferentialCLM_le` holds
on the Besov scale: every distributional section `u` of `E` with `ψᵢ u_{bⱼ} ∈ B^s_{p,q}` has
`φ (P u)_v ∈ B^{s-m}_{p,q}` and

`‖φ (P u)_v‖_{B^{s-m}_{p,q}} ≤ c maxᵢⱼ ‖ψᵢ u_{bⱼ}‖_{B^s_{p,q}}`.

For `p = q = ∞` this is the estimate `𝒞^s → 𝒞^{s-m}` between Hölder–Zygmund spaces. -/
theorem exists_isCompact_forall_norm_besovSpace_sectionPseudodifferentialCLM_le
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (C₀ : SectionChartCutoff n M W F) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
      (C : ι → SectionChartCutoff n M V E) (b : Module.Basis κ ℝ (V →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).support →
      ∀ (β : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (v : W →L[ℝ] ℝ),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
          (a : ι × κ → BesovSpace ℂ β s p q),
          (∀ k, (a k).toDistr = (C k.1).localization (b k.2) u) →
            ∃ y : BesovSpace ℂ β (s - m) p q, y.toDistr = C₀.localization v
              ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ∧
                ‖y‖ ≤ c * ‖a‖ := by
  obtain ⟨K, hK, -, hPK⟩ :=
    isSectionProperlySupported_iff.1 (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1
      C₀.tsupport C₀.isCompact_tsupport
  refine ⟨K, hK, fun C b hKC β s v ↦ ?_⟩
  obtain ⟨ρ, -, h⟩ := exists_seminorm_forall_norm_besovSpace_sectionPseudodifferentialCLM_le
    (m := m) (p := p) (q := q) hK C₀ C b hKC β s v
  exact ⟨ρ ⟨P, hP⟩, apply_nonneg ρ _, h ⟨P, hP⟩ hPK⟩

/-- **Interior Hölder estimate with constant a seminorm of the operator.** Let `K`, `C₀`, `ψᵢ`,
`(bⱼ)` and `v` be as in
`TauCeti.exists_seminorm_forall_norm_besselPotentialSpace_sectionPseudodifferentialCLM_le`, let `l`
and `k = l + m` be natural numbers and `0 < α < 1`. There is a continuous seminorm `ρ` on the
operators of order `m` such that, for all `P` such that `P u` vanishes on the support of `C₀`
whenever `u` vanishes near `K`, and every distributional section `u` of `E` for which `ψᵢ u_{bⱼ}` is
a function `fᵢⱼ ∈ C^{k,α}`, the distribution `φ (P u)_v` is a function `g ∈ C^{l,α}` with

`‖g‖_{C^{l,α}} ≤ ρ(P) maxᵢⱼ ‖fᵢⱼ‖_{C^{k,α}}`. -/
theorem exists_seminorm_forall_norm_ckHolderSpace_sectionPseudodifferentialCLM_le {K : Set M}
    (hK : IsCompact K) (C₀ : SectionChartCutoff n M W F) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → SectionChartCutoff n M V E) (b : Module.Basis κ ℝ (V →L[ℝ] ℝ))
    (hKC : K ⊆ ⋃ i, (C i).support)
    {k l : ℕ} {α : ℝ≥0} (hkl : (l : ℝ) + m = k) (hα0 : 0 < α) (hα1 : α < 1) (v : W →L[ℝ] ℝ) :
    ∃ ρ : Seminorm ℂ (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m), Continuous ρ ∧
      ∀ P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m, (∀ u, (∀ᶠ x in 𝓝ˢ K, u x = 0) → ∀ x ∈ C₀.tsupport, P.val u x = 0) →
        ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
          (f : ι × κ → CkHolderSpace k α (CoordinateSpace n) ℂ),
          (∀ j, (BoundedContinuousFunction.toLpTop volume ℂ (f j).toBoundedContinuousFunction :
            𝓢'(CoordinateSpace n, ℂ)) = (C j.1).localization (b j.2) u) →
            ∃ g : CkHolderSpace l α (CoordinateSpace n) ℂ,
              (BoundedContinuousFunction.toLpTop volume ℂ g.toBoundedContinuousFunction :
                𝓢'(CoordinateSpace n, ℂ)) = C₀.localization v
                ((sectionPseudodifferentialCLM P.val P.property).extendBundleDistributionCLM u) ∧
              ‖g‖ ≤ ρ P * ‖f‖ := by
  let β : ContDiffBump (0 : CoordinateSpace n) := default
  obtain ⟨ρ, hρ, h⟩ := exists_seminorm_forall_norm_besovSpace_sectionPseudodifferentialCLM_le
    (m := m) (p := ∞) (q := ∞) hK C₀ C b hKC β (k + α) v
  rw [show (k : ℝ) + α - m = l + α by rw [← hkl]; ring] at h
  set J := BesovSpace.ofCkHolderSpace ℂ β k α
  set J' := BesovSpace.toCkHolderSpace ℂ β l hα0 hα1
  refine ⟨(‖J'‖₊ * ‖J‖₊) • ρ, hρ.const_smul (‖J'‖₊ * ‖J‖₊), fun P hPK u f hf ↦ ?_⟩
  obtain ⟨y, hy, hyc⟩ := h P hPK u (fun j ↦ J (f j)) fun j ↦
    (BesovSpace.toDistr_ofCkHolderSpace β k (f j)).trans (hf j)
  refine ⟨J' y, (BesovSpace.toLpTop_toCkHolderSpace β l hα0 hα1 y).trans hy, ?_⟩
  have hJ : ‖fun j ↦ J (f j)‖ ≤ ‖J‖ * ‖f‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ J.le_opNorm_of_le (norm_le_pi_norm f j)
  calc ‖J' y‖ ≤ ‖J'‖ * (ρ P * (‖J‖ * ‖f‖)) := J'.le_opNorm_of_le (hyc.trans (by gcongr))
    _ = ((‖J'‖₊ * ‖J‖₊) • ρ) P * ‖f‖ := by
      rw [_root_.smul_apply, NNReal.smul_def, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, smul_eq_mul]
      ring

end TauCeti
