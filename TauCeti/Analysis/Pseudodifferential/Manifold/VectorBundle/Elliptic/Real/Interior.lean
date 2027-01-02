/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Conjugation.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Interior.Distribution
public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
import TauCeti.Geometry.Manifold.VectorBundle.Section.BundleChartCutoff.Complexification

/-!
# Interior estimates for real elliptic operators

Let `V` and `W` be smooth real vector bundles of finite rank, with model fibres `F` and `G`, over a
`σ`-compact manifold `M` of positive dimension modelled on `ℝⁿ`, and let `D : Γ(V) → Γ(W)` be a real
operator of order `m`. This file proves interior estimates for the distributional sections `u` of
`V` in terms of `D u` in two cases:

* the complexification `D_ℂ` is an elliptic classical pseudodifferential operator; then `D` acts on
  distributional sections by `TauCeti.BundleTest.realSectionPseudodifferentialCLM`, and need not be
  a differential operator;
* `D` is an elliptic differential operator, such as an operator of Laplace type; then it acts on
  distributional sections by `TauCeti.BundleDistribution.differentialOperatorCLM`, and the
  statement does not involve the complexified bundles.

Distributional sections are read through section chart cutoffs (`TauCeti.SectionChartCutoff`). Let
`φ` be the cutoff of a section chart cutoff `C₀` for `V` and let `1 < p < ∞`. There is a compact set
`K ⊆ M`, depending only on `D`, `C₀` and `p`, such that, for all finite families of cutoffs `ψᵢ` for
`W` and `ψ'ᵢ` for `V`, each with a member that does not vanish at each given point of `K`, all bases
`(bⱼ)` and `(b'ⱼ)` of the dual model fibres, all `v : F →L[ℝ] ℝ` and all real `s` and `r`,

`‖φ u_v‖_{H^{s+m,p}} ≤ c (maxᵢⱼ ‖ψᵢ (D u)_{bⱼ}‖_{H^{s,p}} + maxᵢⱼ ‖ψ'ᵢ u_{b'ⱼ}‖_{H^{r,p}})`

for every distributional section `u` for which the right-hand side is finite, with `c` independent
of `u`; in particular `φ u_v ∈ H^{s+m,p}`. The same holds on the Besov scale for `1 ≤ p, q ≤ ∞`, and
with the Hölder norms `C^{k,α}` of `D u` and `C^{k+m,α}` of `u`, `0 < α < 1`. Nothing is assumed
about `u` or `D u` away from the cutoffs, and `M` need not be compact.

## The argument

The estimates for complex bundles are those of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Interior.Distribution`. They
apply to `D_ℂ` and the distributional section `1 ⊗ u` of `ℂ ⊗ V`, and `D_ℂ (1 ⊗ u) = 1 ⊗ D u`. The
complexification of a section chart cutoff
(`TauCeti.SectionChartCutoff.exists_complexification`) reads `1 ⊗ u` along a functional on the
complexified model fibre as the original one reads `u` along its restriction to the real model
fibre. A basis `(bⱼ)` of the dual of the real model fibre gives the basis `(bⱼ ∘ Re, bⱼ ∘ Im)` of
the real dual of its complexification, with restrictions `bⱼ` and `0`. So the two sides of the
estimate for `1 ⊗ u` are those of the estimate for `u`.

## Main results

* `exists_isCompact_forall_norm_besselPotentialSpace_real_le_add`,
  `exists_isCompact_forall_norm_besovSpace_real_le_add`,
  `exists_isCompact_forall_norm_ckHolderSpace_real_le_add`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: the interior estimates in `H^{s,p}`, in `B^s_{p,q}` and in
  `C^{k,α}` for a real operator with elliptic classical pseudodifferential complexification.
* `exists_isCompact_forall_norm_besselPotentialSpace_le_add`,
  `exists_isCompact_forall_norm_besovSpace_le_add`,
  `exists_isCompact_forall_norm_ckHolderSpace_le_add`, in the namespace
  `TauCeti.IsSectionElliptic`: the same estimates for a real elliptic differential operator.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (3.32)–(3.34) and (4.6)–(4.11), and Lecture II, (3.1)–(3.8).
* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter III,
  §16 (real operators as the operators commuting with conjugation).
-/

public section

noncomputable section

open Bundle ContMDiffSection Set MeasureTheory
open scoped ContDiff Manifold TensorProduct ENNReal NNReal CompactConvergenceCLM Distributions
  SchwartzMap BesselPotentialSpace

namespace TauCeti

open BundleTest

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}

/-! ### Readings of the complexification -/

omit [FiniteDimensional ℝ F] in
/-- Let `b` be a basis of the real dual of `F`. The functionals `b j ∘ Re` and `b j ∘ Im` form a
basis of the real dual of the complexification of `F`. Their restrictions to `F` are `b j`
and `0`. -/
private theorem exists_basis_complexification {κ : Type*} (b : Module.Basis κ ℝ (F →L[ℝ] ℝ)) :
    ∃ b' : Module.Basis (κ ⊕ κ) ℝ (Complexification F →L[ℝ] ℝ),
      (∀ j, b' (.inl j) ∘L (Complexification.ofRealLI F).toContinuousLinearMap = b j) ∧
        ∀ j, b' (.inr j) ∘L (Complexification.ofRealLI F).toContinuousLinearMap = 0 := by
  refine ⟨(b.prod b).map ((ContinuousLinearMap.coprodEquivL ℝ).trans
    ((Complexification.equivProd F).symm.arrowCongr (.refl ℝ ℝ))).toLinearEquiv,
    fun j ↦ ?_, fun j ↦ ?_⟩ <;> ext x <;> simp

/-- **Readings of real distributional sections through complexified cutoffs.** Finitely many section
chart cutoffs `Cᵢ` for `V` and a basis `(bⱼ)` of the dual model fibre have complexifications, such
that the readings of `1 ⊗ u` are those of `u` and zero. So if `u` has the readings `j (a k)` for a
tuple `a` in a normed group `X`, then `1 ⊗ u` has the readings `j (a' k)` for a tuple `a'` of no
larger norm. -/
private theorem exists_complexification_readings
    [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → SectionChartCutoff n M F V) (b : Module.Basis κ ℝ (F →L[ℝ] ℝ)) :
    ∃ (C' : ι → SectionChartCutoff n M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)
      (b' : Module.Basis (κ ⊕ κ) ℝ (Complexification F →L[ℝ] ℝ)),
      (∀ i, (C' i).support = (C i).support) ∧
      ∀ {X : Type*} [SeminormedAddCommGroup X] (j : X → 𝓢'(CoordinateSpace n, ℂ)), j 0 = 0 →
        ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) (a : ι × κ → X),
          (∀ k, j (a k) = (C k.1).localization (b k.2) u) →
          ∃ a' : ι × (κ ⊕ κ) → X,
            (∀ k, j (a' k) = (C' k.1).localization (b' k.2) (BundleDistribution.oneTmulCLM u)) ∧
              ‖a'‖ ≤ ‖a‖ := by
  choose C' hC' _ hloc using fun i ↦ (C i).exists_complexification
  obtain ⟨b', hre, him⟩ := exists_basis_complexification b
  refine ⟨C', b', hC', fun j hj u a ha ↦ ⟨fun k ↦ k.2.elim (fun l ↦ a (k.1, l)) 0, ?_, ?_⟩⟩
  · rintro ⟨i, l | l⟩
    · rw [hloc, hre]
      exact ha (i, l)
    · rw [hloc, him, BundleChartCutoff.localization_zero]
      exact hj
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 ?_
    rintro ⟨i, l | l⟩
    · exact norm_le_pi_norm a (i, l)
    · simp

/-! ### Real pseudodifferential operators -/

section Pseudodifferential

variable [NeZero n] [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)] {m : ℝ}

/-- **Transfer of an interior estimate from the complexification.** Let `X`, `X'` and `Y` be normed
groups of tempered distributions, and let `Z₀` be the complexification of the section chart cutoff
`C₀`. An estimate of the readings of `w` through `Z₀` by the readings of `D_ℂ w` in `X` and of `w`
in `X'`, for the distributional sections `w` of `ℂ ⊗ V`, gives one of the readings of `u` through
`C₀` by those of `D u` and `u`, for the distributional sections `u` of `V`. -/
private theorem exists_forall_norm_le_add_of_complexification
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    {C₀ : SectionChartCutoff n M F V}
    {Z₀ : SectionChartCutoff n M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x}
    (hZ₀ : ∀ (v : Complexification F →L[ℝ] ℝ) u,
      Z₀.localization v (BundleDistribution.oneTmulCLM u) =
        C₀.localization (v ∘L (Complexification.ofRealLI F).toContinuousLinearMap) u)
    {K : Set M} {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (C : ι → SectionChartCutoff n M G W) (b : Module.Basis κ ℝ (G →L[ℝ] ℝ))
    (C' : ι' → SectionChartCutoff n M F V) (b' : Module.Basis κ' ℝ (F →L[ℝ] ℝ))
    (hKC : K ⊆ ⋃ i, (C i).support) (hKC' : K ⊆ ⋃ i, (C' i).support) (v : F →L[ℝ] ℝ)
    {X X' Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup X']
    [SeminormedAddCommGroup Y] (j : X → 𝓢'(CoordinateSpace n, ℂ))
    (j' : X' → 𝓢'(CoordinateSpace n, ℂ)) {jY : Y → 𝓢'(CoordinateSpace n, ℂ)}
    (hj : j 0 = 0) (hj' : j' 0 = 0)
    (h : ∀ (Z : ι → SectionChartCutoff n M (Complexification G) fun x ↦ ℂ ⊗[ℝ] W x)
      (β : Module.Basis (κ ⊕ κ) ℝ (Complexification G →L[ℝ] ℝ))
      (Z' : ι' → SectionChartCutoff n M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)
      (β' : Module.Basis (κ' ⊕ κ') ℝ (Complexification F →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (Z i).support → K ⊆ ⋃ i, (Z' i).support →
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M (Complexification F)
            fun x ↦ ℂ ⊗[ℝ] V x) (a : ι × (κ ⊕ κ) → X) (a' : ι' × (κ' ⊕ κ') → X'),
          (∀ k, j (a k) = (Z k.1).localization (β k.2)
            ((sectionPseudodifferentialCLM _ hD).extendBundleDistributionCLM w)) →
          (∀ k, j' (a' k) = (Z' k.1).localization (β' k.2) w) →
            ∃ y, jY y = Z₀.localization (v ∘L Complexification.reCLM F) w ∧
              ‖y‖ ≤ c * (‖a‖ + ‖a'‖)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V)
      (a : ι × κ → X) (a' : ι' × κ' → X'),
      (∀ k, j (a k) = (C k.1).localization (b k.2)
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM u)) →
      (∀ k, j' (a' k) = (C' k.1).localization (b' k.2) u) →
        ∃ y, jY y = C₀.localization v u ∧ ‖y‖ ≤ c * (‖a‖ + ‖a'‖) := by
  obtain ⟨Z, β, hZ, hread⟩ := exists_complexification_readings C b
  obtain ⟨Z', β', hZ', hread'⟩ := exists_complexification_readings C' b'
  obtain ⟨c, hc, hest⟩ := h Z β Z' β' (by simpa only [hZ] using hKC)
    (by simpa only [hZ'] using hKC')
  refine ⟨c, hc, fun u a a' ha ha' ↦ ?_⟩
  obtain ⟨α, hα, hαn⟩ := hread j hj _ a ha
  obtain ⟨α', hα', hαn'⟩ := hread' j' hj' u a' ha'
  obtain ⟨y, hy, hyc⟩ := hest (BundleDistribution.oneTmulCLM u) α α'
    (by simpa only [extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM] using hα) hα'
  refine ⟨y, hy.trans ?_, hyc.trans (by gcongr)⟩
  rw [hZ₀, ContinuousLinearMap.comp_assoc, Complexification.reCLM_comp_ofRealLI,
    ContinuousLinearMap.comp_id]

namespace IsSectionClassicalElliptic

/-- **Interior estimate in `H^{s,p}` for real elliptic operators.** Let `D : Γ(V) → Γ(W)` be a real
operator whose complexification is an elliptic classical pseudodifferential operator of order `m`,
`φ` the cutoff of a section chart cutoff `C₀` for `V`, and `1 < p < ∞`. There is a compact set
`K ⊆ M` with the following property. Let `ψᵢ` and `ψ'ᵢ` be the cutoffs of finite families of section
chart cutoffs for `W` and for `V`, each with a member that does not vanish at each given point of
`K`, and let `(bⱼ)` and `(b'ⱼ)` be bases of `G →L[ℝ] ℝ` and `F →L[ℝ] ℝ`. For real `s` and `r` and
`v : F →L[ℝ] ℝ` there is a constant `c` such that every distributional section `u` of `V` with
`ψᵢ (D u)_{bⱼ} ∈ H^{s,p}` and `ψ'ᵢ u_{b'ⱼ} ∈ H^{r,p}` has `φ u_v ∈ H^{s+m,p}` and

`‖φ u_v‖_{H^{s+m,p}} ≤ c (maxᵢⱼ ‖ψᵢ (D u)_{bⱼ}‖_{H^{s,p}} + maxᵢⱼ ‖ψ'ᵢ u_{b'ⱼ}‖_{H^{r,p}})`. -/
theorem exists_isCompact_forall_norm_besselPotentialSpace_real_le_add
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) (C₀ : SectionChartCutoff n M F V) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
      [Fintype κ'] (C : ι → SectionChartCutoff n M G W) (b : Module.Basis κ ℝ (G →L[ℝ] ℝ))
      (C' : ι' → SectionChartCutoff n M F V) (b' : Module.Basis κ' ℝ (F →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).support → K ⊆ ⋃ i, (C' i).support →
      1 < p → p ≠ (∞ : ℝ≥0∞) → ∀ (s r : ℝ) (v : F →L[ℝ] ℝ),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V)
          (a : ι × κ → H^{s, p}(CoordinateSpace n, ℂ))
          (a' : ι' × κ' → H^{r, p}(CoordinateSpace n, ℂ)),
          (∀ k, (a k).toDistr = (C k.1).localization (b k.2)
            ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM u)) →
          (∀ k, (a' k).toDistr = (C' k.1).localization (b' k.2) u) →
            ∃ y : H^{s + m, p}(CoordinateSpace n, ℂ),
              y.toDistr = C₀.localization v u ∧ ‖y‖ ≤ c * (‖a‖ + ‖a'‖) := by
  obtain ⟨Z₀, -, -, hZ₀⟩ := C₀.exists_complexification
  obtain ⟨K, hK, h⟩ := hDe.exists_isCompact_forall_norm_besselPotentialSpace_le_add (p := p) hD Z₀
  exact ⟨K, hK, fun C b C' b' hKC hKC' hp hp_top s r v ↦
    exists_forall_norm_le_add_of_complexification hD hZ₀ C b C' b' hKC hKC' v
      BesselPotentialSpace.toDistr BesselPotentialSpace.toDistr (by simp) (by simp)
      fun Z β Z' β' hZ hZ' ↦ h Z β Z' β' hZ hZ' hp hp_top s r _⟩

/-- **Interior estimate on the Besov scale for real elliptic operators.** For `1 ≤ p, q ≤ ∞` the
estimate
`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_besselPotentialSpace_real_le_add`
holds on the Besov scale: every distributional section `u` of `V` with `ψᵢ (D u)_{bⱼ} ∈ B^s_{p,q}`
and `ψ'ᵢ u_{b'ⱼ} ∈ B^r_{p,q}` has `φ u_v ∈ B^{s+m}_{p,q}` and

`‖φ u_v‖_{B^{s+m}_{p,q}} ≤ c (maxᵢⱼ ‖ψᵢ (D u)_{bⱼ}‖_{B^s_{p,q}} + maxᵢⱼ ‖ψ'ᵢ u_{b'ⱼ}‖_{B^r_{p,q}})`.
-/
theorem exists_isCompact_forall_norm_besovSpace_real_le_add
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) (C₀ : SectionChartCutoff n M F V) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
      [Fintype κ'] (C : ι → SectionChartCutoff n M G W) (b : Module.Basis κ ℝ (G →L[ℝ] ℝ))
      (C' : ι' → SectionChartCutoff n M F V) (b' : Module.Basis κ' ℝ (F →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).support → K ⊆ ⋃ i, (C' i).support →
      ∀ (β : ContDiffBump (0 : CoordinateSpace n)) (s r : ℝ) (v : F →L[ℝ] ℝ),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V)
          (a : ι × κ → BesovSpace ℂ β s p q) (a' : ι' × κ' → BesovSpace ℂ β r p q),
          (∀ k, (a k).toDistr = (C k.1).localization (b k.2)
            ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM u)) →
          (∀ k, (a' k).toDistr = (C' k.1).localization (b' k.2) u) →
            ∃ y : BesovSpace ℂ β (s + m) p q,
              y.toDistr = C₀.localization v u ∧ ‖y‖ ≤ c * (‖a‖ + ‖a'‖) := by
  obtain ⟨Z₀, -, -, hZ₀⟩ := C₀.exists_complexification
  obtain ⟨K, hK, h⟩ :=
    hDe.exists_isCompact_forall_norm_besovSpace_le_add (p := p) (q := q) hD Z₀
  exact ⟨K, hK, fun C b C' b' hKC hKC' β s r v ↦
    exists_forall_norm_le_add_of_complexification hD hZ₀ C b C' b' hKC hKC' v
      BesovSpace.toDistr BesovSpace.toDistr (by simp) (by simp)
      fun Z γ Z' γ' hZ hZ' ↦ h Z γ Z' γ' hZ hZ' β s r _⟩

/-- **Interior Schauder estimate for real elliptic operators.** Let `D`, `φ`, `ψᵢ`, `ψ'ᵢ`, `(bⱼ)`
and `(b'ⱼ)` be as in
`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_besselPotentialSpace_real_le_add`.
Let `k` and `l = k + m` be natural numbers, `0 < α < 1`, `r` real and `v : F →L[ℝ] ℝ`. There is a
constant `c` such that, for every distributional section `u` of `V` for which `ψᵢ (D u)_{bⱼ}` is a
function `fᵢⱼ ∈ C^{k,α}` and `ψ'ᵢ u_{b'ⱼ} ∈ 𝒞^r = B^r_{∞,∞}`, the distribution `φ u_v` is a function
`g ∈ C^{l,α}` with

`‖g‖_{C^{l,α}} ≤ c (maxᵢⱼ ‖fᵢⱼ‖_{C^{k,α}} + maxᵢⱼ ‖ψ'ᵢ u_{b'ⱼ}‖_{𝒞^r})`. -/
theorem exists_isCompact_forall_norm_ckHolderSpace_real_le_add
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) (C₀ : SectionChartCutoff n M F V) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
      [Fintype κ'] (C : ι → SectionChartCutoff n M G W) (b : Module.Basis κ ℝ (G →L[ℝ] ℝ))
      (C' : ι' → SectionChartCutoff n M F V) (b' : Module.Basis κ' ℝ (F →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).support → K ⊆ ⋃ i, (C' i).support →
      ∀ (β : ContDiffBump (0 : CoordinateSpace n)) {k l : ℕ} {α : ℝ≥0}, (k : ℝ) + m = l →
        0 < α → α < 1 → ∀ (r : ℝ) (v : F →L[ℝ] ℝ),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V)
          (f : ι × κ → CkHolderSpace k α (CoordinateSpace n) ℂ)
          (a' : ι' × κ' → BesovSpace ℂ β r ∞ ∞),
          (∀ j, (BoundedContinuousFunction.toLpTop volume ℂ (f j).toBoundedContinuousFunction :
              𝓢'(CoordinateSpace n, ℂ)) = (C j.1).localization (b j.2)
            ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM u)) →
          (∀ j, (a' j).toDistr = (C' j.1).localization (b' j.2) u) →
            ∃ g : CkHolderSpace l α (CoordinateSpace n) ℂ,
              (BoundedContinuousFunction.toLpTop volume ℂ g.toBoundedContinuousFunction :
                𝓢'(CoordinateSpace n, ℂ)) = C₀.localization v u ∧
              ‖g‖ ≤ c * (‖f‖ + ‖a'‖) := by
  obtain ⟨Z₀, -, -, hZ₀⟩ := C₀.exists_complexification
  obtain ⟨K, hK, h⟩ := hDe.exists_isCompact_forall_norm_ckHolderSpace_le_add hD Z₀
  exact ⟨K, hK, fun C b C' b' hKC hKC' β k l α hkl hα0 hα1 r v ↦
    exists_forall_norm_le_add_of_complexification hD hZ₀ C b C' b' hKC hKC' v
      (fun f : CkHolderSpace k α (CoordinateSpace n) ℂ ↦
        (BoundedContinuousFunction.toLpTop volume ℂ f.toBoundedContinuousFunction :
          𝓢'(CoordinateSpace n, ℂ))) BesovSpace.toDistr
      (by rw [← BesovSpace.toDistr_ofCkHolderSpace β k, map_zero, BesovSpace.toDistr_zero])
      (by simp)
      fun Z γ Z' γ' hZ hZ' ↦ h Z γ Z' γ' hZ hZ' β hkl hα0 hα1 r _⟩

end IsSectionClassicalElliptic

end Pseudodifferential

/-! ### Real differential operators -/

section DifferentialOperator

variable [NeZero n] {d : ℕ}

namespace IsSectionElliptic

open scoped TauCeti.Complexification

/-- **Interior estimate in `H^{s,p}` for real elliptic differential operators.** Let
`D : Γ(V) → Γ(W)` be an elliptic differential operator of order `d` between real bundles, `φ` the
cutoff of a section chart cutoff `C₀` for `V`, and `1 < p < ∞`. There is a compact set `K ⊆ M` such
that, for cutoffs `ψᵢ` for `W` and `ψ'ᵢ` for `V`, each family having a member that does not vanish
at each given point of `K`, and for bases `(bⱼ)` and `(b'ⱼ)` of the dual model fibres, real `s` and
`r` and `v : F →L[ℝ] ℝ`, every distributional section `u` of `V` with `ψᵢ (D u)_{bⱼ} ∈ H^{s,p}` and
`ψ'ᵢ u_{b'ⱼ} ∈ H^{r,p}` has `φ u_v ∈ H^{s+d,p}` and

`‖φ u_v‖_{H^{s+d,p}} ≤ c (maxᵢⱼ ‖ψᵢ (D u)_{bⱼ}‖_{H^{s,p}} + maxᵢⱼ ‖ψ'ᵢ u_{b'ⱼ}‖_{H^{r,p}})`,

with `c` independent of `u`. -/
theorem exists_isCompact_forall_norm_besselPotentialSpace_le_add
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ d)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (C₀ : SectionChartCutoff n M F V) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
      [Fintype κ'] (C : ι → SectionChartCutoff n M G W) (b : Module.Basis κ ℝ (G →L[ℝ] ℝ))
      (C' : ι' → SectionChartCutoff n M F V) (b' : Module.Basis κ' ℝ (F →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).support → K ⊆ ⋃ i, (C' i).support →
      1 < p → p ≠ (∞ : ℝ≥0∞) → ∀ (s r : ℝ) (v : F →L[ℝ] ℝ),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V)
          (a : ι × κ → H^{s, p}(CoordinateSpace n, ℂ))
          (a' : ι' × κ' → H^{r, p}(CoordinateSpace n, ℂ)),
          (∀ k, (a k).toDistr = (C k.1).localization (b k.2)
            (BundleDistribution.differentialOperatorCLM hD u)) →
          (∀ k, (a' k).toDistr = (C' k.1).localization (b' k.2) u) →
            ∃ y : H^{s + d, p}(CoordinateSpace n, ℂ),
              y.toDistr = C₀.localization v u ∧ ‖y‖ ≤ c * (‖a‖ + ‖a'‖) := by
  have hP := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hD
  rw [← extendBundleDistributionCLM_realSectionPseudodifferentialCLM_eq_differentialOperatorCLM hP]
  exact ((isSectionClassicalElliptic_complexifyLinearMap_iff hD).2
    hDe).exists_isCompact_forall_norm_besselPotentialSpace_real_le_add hP C₀

/-- **Interior estimate on the Besov scale for real elliptic differential operators.** For
`1 ≤ p, q ≤ ∞` the estimate
`TauCeti.IsSectionElliptic.exists_isCompact_forall_norm_besselPotentialSpace_le_add` holds with
`B^s_{p,q}`, `B^r_{p,q}` and `B^{s+d}_{p,q}` in place of `H^{s,p}`, `H^{r,p}` and `H^{s+d,p}`. -/
theorem exists_isCompact_forall_norm_besovSpace_le_add
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ d)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (C₀ : SectionChartCutoff n M F V) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
      [Fintype κ'] (C : ι → SectionChartCutoff n M G W) (b : Module.Basis κ ℝ (G →L[ℝ] ℝ))
      (C' : ι' → SectionChartCutoff n M F V) (b' : Module.Basis κ' ℝ (F →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).support → K ⊆ ⋃ i, (C' i).support →
      ∀ (β : ContDiffBump (0 : CoordinateSpace n)) (s r : ℝ) (v : F →L[ℝ] ℝ),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V)
          (a : ι × κ → BesovSpace ℂ β s p q) (a' : ι' × κ' → BesovSpace ℂ β r p q),
          (∀ k, (a k).toDistr = (C k.1).localization (b k.2)
            (BundleDistribution.differentialOperatorCLM hD u)) →
          (∀ k, (a' k).toDistr = (C' k.1).localization (b' k.2) u) →
            ∃ y : BesovSpace ℂ β (s + d) p q,
              y.toDistr = C₀.localization v u ∧ ‖y‖ ≤ c * (‖a‖ + ‖a'‖) := by
  have hP := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hD
  rw [← extendBundleDistributionCLM_realSectionPseudodifferentialCLM_eq_differentialOperatorCLM hP]
  exact ((isSectionClassicalElliptic_complexifyLinearMap_iff hD).2
    hDe).exists_isCompact_forall_norm_besovSpace_real_le_add hP C₀

/-- **Interior Schauder estimate for real elliptic differential operators.** In the setting of
`TauCeti.IsSectionElliptic.exists_isCompact_forall_norm_besselPotentialSpace_le_add`, let `k` be a
natural number, `0 < α < 1` and `r` real. If `ψᵢ (D u)_{bⱼ}` is a function `fᵢⱼ ∈ C^{k,α}` and
`ψ'ᵢ u_{b'ⱼ} ∈ 𝒞^r = B^r_{∞,∞}`, then `φ u_v` is a function `g ∈ C^{k+d,α}` with

`‖g‖_{C^{k+d,α}} ≤ c (maxᵢⱼ ‖fᵢⱼ‖_{C^{k,α}} + maxᵢⱼ ‖ψ'ᵢ u_{b'ⱼ}‖_{𝒞^r})`,

with `c` independent of `u`. -/
theorem exists_isCompact_forall_norm_ckHolderSpace_le_add
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ d)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (C₀ : SectionChartCutoff n M F V) :
    ∃ K : Set M, IsCompact K ∧ ∀ {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
      [Fintype κ'] (C : ι → SectionChartCutoff n M G W) (b : Module.Basis κ ℝ (G →L[ℝ] ℝ))
      (C' : ι' → SectionChartCutoff n M F V) (b' : Module.Basis κ' ℝ (F →L[ℝ] ℝ)),
      K ⊆ ⋃ i, (C i).support → K ⊆ ⋃ i, (C' i).support →
      ∀ (β : ContDiffBump (0 : CoordinateSpace n)) {k : ℕ} {α : ℝ≥0},
        0 < α → α < 1 → ∀ (r : ℝ) (v : F →L[ℝ] ℝ),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V)
          (f : ι × κ → CkHolderSpace k α (CoordinateSpace n) ℂ)
          (a' : ι' × κ' → BesovSpace ℂ β r ∞ ∞),
          (∀ j, (BoundedContinuousFunction.toLpTop volume ℂ (f j).toBoundedContinuousFunction :
              𝓢'(CoordinateSpace n, ℂ)) = (C j.1).localization (b j.2)
            (BundleDistribution.differentialOperatorCLM hD u)) →
          (∀ j, (a' j).toDistr = (C' j.1).localization (b' j.2) u) →
            ∃ g : CkHolderSpace (k + d) α (CoordinateSpace n) ℂ,
              (BoundedContinuousFunction.toLpTop volume ℂ g.toBoundedContinuousFunction :
                𝓢'(CoordinateSpace n, ℂ)) = C₀.localization v u ∧
              ‖g‖ ≤ c * (‖f‖ + ‖a'‖) := by
  have hP := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hD
  rw [← extendBundleDistributionCLM_realSectionPseudodifferentialCLM_eq_differentialOperatorCLM hP]
  obtain ⟨K, hK, h⟩ := ((isSectionClassicalElliptic_complexifyLinearMap_iff hD).2
    hDe).exists_isCompact_forall_norm_ckHolderSpace_real_le_add hP C₀
  exact ⟨K, hK, fun C b C' b' hKC hKC' β _ _ ↦ h C b C' b' hKC hKC' β (by push_cast; rfl)⟩

end IsSectionElliptic

end DifferentialOperator

end TauCeti
