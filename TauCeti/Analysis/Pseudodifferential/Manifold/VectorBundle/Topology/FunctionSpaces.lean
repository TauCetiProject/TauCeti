/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Compact
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Distribution
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Topology.Algebra.Module.RealAdditive

/-!
# Operator-norm continuity on the Bessel-potential and Besov spaces

Let `E`, `F` be smooth complex vector bundles, with finite-dimensional model fibres, over a compact
manifold `M` modelled on `ℝⁿ`, `n ≠ 0`. A classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `m` acts on distributional sections as bounded operators

* `H^{s,p}(E) → H^{s - m,p}(F)`, for `1 < p < ∞`
  (`TauCeti.SquareChartPartition.besselPotentialSectionPseudodifferentialCLM`);
* `B^s_{p,q}(E) → B^{s - m}_{p,q}(F)`, for all `1 ≤ p, q ≤ ∞`, which for `p = q = ∞` is the
  operator `𝒞^s → 𝒞^{s - m}` between the Hölder–Zygmund spaces
  (`TauCeti.SquareChartPartition.besovSectionPseudodifferentialCLM`), and whose restriction for
  `q = ∞` is the action `b^s_{p,∞}(E) → b^{s - m}_{p,∞}(F)` on the little Besov spaces
  (`TauCeti.SquareChartPartition.coe_littleBesovSectionPseudodifferentialCLM_apply`).

This file proves that both operators depend continuously on `P` in the operator norm, when the
operators of order `m` carry the coefficient and remainder seminorms of their local symbols
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`), and proves the same
for the transposes `T ↦ T ∘ P` between the spaces of functionals on bundle tests. This extends to
the `L^p`-based scales the operator-norm continuity between the Sobolev spaces `H^s`
(`TauCeti.sectionClassicalPseudodifferentialOperators.continuous_sectionChartSobolevExtension`). So
the operator norms are bounded by finitely many seminorms of the local symbols, and every
continuous family of operators, for instance a continuous lift of a homotopy of principal symbols
(`TauCeti.exists_continuous_sectionClassicalPrincipalSymbolLinearMap_eq`), acts as a norm continuous
family. In particular the Fredholm index of the action of an elliptic operator on `H^{s,p}` is
locally constant along continuous families of elliptic operators.

## The argument

For a fixed distributional section `u` of `E`, the image `P u` depends continuously on `P` as a
distributional section of `F`
(`continuous_extendBundleDistributionCLM_sectionPseudodifferentialCLM_apply`, in the namespace
`TauCeti.sectionClassicalPseudodifferentialOperators`). An operator `S` between two of the Banach
spaces above is determined by the numbers `(S u)(φ)`, for `u` in the source and `φ` a dual-density
test, and these are continuous functions of `S` in the operator norm. So the graph of the map
sending `P` to its action is closed, and since the operators of order `m` form a Fréchet space, the
map is continuous by the closed graph theorem.

## Main results

All are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `continuous_besselPotentialSectionPseudodifferentialCLM` and
  `continuous_besovSectionPseudodifferentialCLM`: the actions on distributional sections are
  continuous in the operator norm.
* `continuous_besselPotentialSectionPseudodifferentialDualCLM` and
  `continuous_besovSectionPseudodifferentialDualCLM`: the same for the transposes.
* `isLocallyConstant_index_besselPotentialSectionPseudodifferentialCLM`: the index on `H^{s,p}` is
  locally constant along continuous families of elliptic operators.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  and Theorem 19.2.2.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (3.32)–(3.34),
  and Lecture II, (3.1)–(3.8) (the Zygmund and `H^{s,p}` estimates).
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 2.15 (the closed graph
  theorem).
-/

public section

noncomputable section

open Bundle Topology
open scoped ContDiff Manifold ENNReal CompactConvergenceCLM

namespace TauCeti.sectionClassicalPseudodifferentialOperators

open BundleTest SquareChartPartition

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- **Operator-norm continuity, tested on distributions.** Let `j` be an injective linear map from a
Banach space `Y` to functionals on a space `D` of tests, with `v ↦ j v φ` continuous for every test
`φ`. A family `P ↦ L P` of bounded operators `X → Y`, additive in the classical pseudodifferential
operator `P` of order `m`, is continuous in the operator norm as soon as the functional `j (L P u)`
depends continuously on `P` for every `u`. -/
private theorem continuous_of_forall_continuous_apply_apply {X Y D : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]
    {j : Y →ₗ[ℝ] (D →L_c[ℝ] ℝ)} (hj : Function.Injective j) (hj' : ∀ φ, Continuous fun v ↦ j v φ)
    {L : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m → X →L[ℝ] Y}
    (hadd : ∀ P Q u, j (L (P + Q) u) = j (L P u) + j (L Q u))
    (hL : ∀ u, Continuous fun P ↦ j (L P u)) : Continuous L := by
  let e : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m →+ X →L[ℝ] Y :=
    AddMonoidHom.mk' L fun P Q ↦ ContinuousLinearMap.ext fun u ↦ hj <| by
      rw [hadd, _root_.add_apply, map_add]
  let g : (X →L[ℝ] Y) →+ X × D → ℝ :=
    AddMonoidHom.mk' (fun S z ↦ j (S z.1) z.2) fun S S' ↦ funext fun z ↦ by
      simp
  refine e.continuous_of_injective_comp g
    (continuous_pi fun z ↦ (hj' z.2).comp (ContinuousLinearMap.apply ℝ Y z.1).continuous)
    (fun S S' h ↦ ContinuousLinearMap.ext fun u ↦ hj <| DFunLike.ext _ _ fun φ ↦
      congrFun h (u, φ)) (continuous_pi fun z ↦ ?_)
  exact (ContinuousEvalConst.continuous_eval_const z.2).comp (hL z.1)

/-! ### Transposes, on functionals on bundle tests -/

section Transpose

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) W F)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) V E)

/-- **The transpose is continuous in the operator norm on the `H^{s,p}` scale.** Over a compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, for `1 < p < ∞`, the transpose `T ↦ T ∘ P` from the functionals
of class `H^{s,p}` on the bundle tests of `F` to those of class `H^{s - m,p}` on the bundle tests of
`E` depends continuously, in the operator norm, on the classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`. -/
theorem continuous_besselPotentialSectionPseudodifferentialDualCLM {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      A.besselPotentialSectionPseudodifferentialDualCLM B s p P.property hp hp_top := by
  refine continuous_of_forall_continuous_apply_apply
    (B.besselPotentialToDistribution_injective (s := s - m) (p := p))
    (B.continuous_besselPotentialToDistribution_apply _ p) (fun P Q u ↦ ?_) fun u ↦ ?_
  · simp only [besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualCLM]
    exact DFunLike.congr_fun (sectionPseudodifferentialDualCLM_add P.property Q.property
      (P + Q).property) _
  · simpa only [besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualCLM] using
      continuous_sectionPseudodifferentialDualCLM_apply (A.besselPotentialToDistribution s p u)

/-- **The transpose is continuous in the operator norm on the Besov scale.** Over a compact manifold
modelled on `ℝⁿ`, `n ≠ 0`, for all `1 ≤ p, q ≤ ∞`, the transpose `T ↦ T ∘ P` from the functionals of
class `B^s_{p,q}` on the bundle tests of `F` to those of class `B^{s - m}_{p,q}` on the bundle tests
of `E` depends continuously, in the operator norm, on the classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`. -/
theorem continuous_besovSectionPseudodifferentialDualCLM
    (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ A.besovSectionPseudodifferentialDualCLM B φ s p q P.property := by
  refine continuous_of_forall_continuous_apply_apply
    (B.besovToDistribution_injective φ (s := s - m) (p := p) (q := q))
    (B.continuous_besovToDistribution_apply φ _ p q) (fun P Q u ↦ ?_) fun u ↦ ?_
  · simp only [besovToDistribution_besovSectionPseudodifferentialDualCLM]
    exact DFunLike.congr_fun (sectionPseudodifferentialDualCLM_add P.property Q.property
      (P + Q).property) _
  · simpa only [besovToDistribution_besovSectionPseudodifferentialDualCLM] using
      continuous_sectionPseudodifferentialDualCLM_apply (A.besovToDistribution φ s p q u)

end Transpose

/-! ### The action on distributional sections -/

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (W →L[ℝ] ℝ)
    (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))

/-- **Operator-norm continuity on the `H^{s,p}` scale of distributional sections.** Over a compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, for every real `s` and `1 < p < ∞`, the action
`H^{s,p}(E) → H^{s - m,p}(F)` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order
`m` on distributional sections depends continuously on `P`, in the operator norm. -/
theorem continuous_besselPotentialSectionPseudodifferentialCLM {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      A.besselPotentialSectionPseudodifferentialCLM B s p P.property hp hp_top := by
  refine continuous_of_forall_continuous_apply_apply
    (B.besselPotentialToDistribution_injective (s := s - m) (p := p))
    (B.continuous_besselPotentialToDistribution_apply _ p) (fun P Q u ↦ ?_) fun u ↦ ?_
  · simp only [besselPotentialToDistribution_besselPotentialSectionPseudodifferentialCLM]
    exact DFunLike.congr_fun (extendBundleDistributionCLM_sectionPseudodifferentialCLM_add
      P.property Q.property (P + Q).property) _
  · simpa only [besselPotentialToDistribution_besselPotentialSectionPseudodifferentialCLM] using
      continuous_extendBundleDistributionCLM_sectionPseudodifferentialCLM_apply
        (A.besselPotentialToDistribution s p u)

/-- **Operator-norm continuity on the Besov scale of distributional sections.** Over a compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, for every real `s` and all `1 ≤ p, q ≤ ∞`, the action
`B^s_{p,q}(E) → B^{s - m}_{p,q}(F)` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `m` on distributional sections depends continuously on `P`, in the operator norm. For
`p = q = ∞` this is the continuity of the action `𝒞^s → 𝒞^{s - m}` on the Hölder–Zygmund spaces. -/
theorem continuous_besovSectionPseudodifferentialCLM (φ : ContDiffBump (0 : CoordinateSpace n))
    (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ A.besovSectionPseudodifferentialCLM B φ s p q P.property := by
  refine continuous_of_forall_continuous_apply_apply
    (B.besovToDistribution_injective φ (s := s - m) (p := p) (q := q))
    (B.continuous_besovToDistribution_apply φ _ p q) (fun P Q u ↦ ?_) fun u ↦ ?_
  · simp only [besovToDistribution_besovSectionPseudodifferentialCLM]
    exact DFunLike.congr_fun (extendBundleDistributionCLM_sectionPseudodifferentialCLM_add
      P.property Q.property (P + Q).property) _
  · simpa only [besovToDistribution_besovSectionPseudodifferentialCLM] using
      continuous_extendBundleDistributionCLM_sectionPseudodifferentialCLM_apply
        (A.besovToDistribution φ s p q u)

/-- **The index on `H^{s,p}` is locally constant along continuous families of elliptic operators.**
On a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `y ↦ P y` be a family of elliptic classical
pseudodifferential operators `Γ(E) → Γ(F)` of order `m`, continuous for the coefficient and
remainder seminorms of the local symbols. For every real `s` and `1 < p < ∞`, the index of the
action `H^{s,p}(E) → H^{s - m,p}(F)` of `P y` on distributional sections is a locally constant
function of `y`. -/
theorem isLocallyConstant_index_besselPotentialSectionPseudodifferentialCLM {X : Type*}
    [TopologicalSpace X] {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V)
      (E := E) (W := W) (F := F) m} (hP : Continuous P)
    (hPe : ∀ y, IsSectionClassicalElliptic m (P y).val) {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : ℝ)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    IsLocallyConstant fun y ↦
      (A.besselPotentialSectionPseudodifferentialCLM B s p (P y).property hp hp_top).index :=
  ((continuous_besselPotentialSectionPseudodifferentialCLM A B s hp hp_top).comp
    hP).isLocallyConstant_index fun y ↦
      (hPe y).isFredholm_besselPotentialSectionPseudodifferentialCLM A B (P y).property hp hp_top s

end TauCeti.sectionClassicalPseudodifferentialOperators
