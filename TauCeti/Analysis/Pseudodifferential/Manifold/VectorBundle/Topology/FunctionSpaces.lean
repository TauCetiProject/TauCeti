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
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Holder
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Wkp
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Holder
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Wkp
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Compact
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Distribution
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Elliptic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Wkp.BundleDistribution
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Continuous
import TauCeti.Topology.Algebra.Module.RealAdditive

/-!
# Operator-norm continuity on the Bessel-potential, Besov, Hölder and `W^{k,p}` spaces

Let `E`, `F` be smooth complex vector bundles, with finite-dimensional model fibres, over a compact
manifold `M` modelled on `ℝⁿ`, `n ≠ 0`. A classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `m` acts on distributional sections as bounded operators

* `H^{s,p}(E) → H^{s - m,p}(F)`, for `1 < p < ∞`
  (`TauCeti.SquareChartPartition.besselPotentialSectionPseudodifferentialCLM`);
* `B^s_{p,q}(E) → B^{s - m}_{p,q}(F)`, for all `1 ≤ p, q ≤ ∞`, which for `p = q = ∞` is the
  operator `𝒞^s → 𝒞^{s - m}` between the Hölder–Zygmund spaces
  (`TauCeti.SquareChartPartition.besovSectionPseudodifferentialCLM`), and whose restriction for
  `q = ∞` is the action `b^s_{p,∞}(E) → b^{s - m}_{p,∞}(F)` on the little Besov spaces
  (`TauCeti.SquareChartPartition.coe_littleBesovSectionPseudodifferentialCLM_apply`);
* `C^{k,α}(E) → C^{l,α'}(F)`, for `0 < α, α' < 1` and `l + α' + m ≤ k + α`
  (`TauCeti.holderSectionPseudodifferentialCLM`), and `h^{k,α}(E) → h^{l,α'}(F)` between the little
  Hölder spaces, the closures of the smooth sections
  (`TauCeti.littleHolderSectionPseudodifferentialCLM`);
* `W^{k,p}(E) → W^{l,p}(F)`, for `1 < p < ∞` and `l + m ≤ k` (`TauCeti.sectionWkpExtension`).

This file proves that these operators depend continuously on `P` in the operator norm, when the
operators of order `m` carry the coefficient and remainder seminorms of their local symbols
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`), and proves the same
for the transposes `T ↦ T ∘ P` between the Bessel-potential and Besov spaces of functionals on
bundle tests. This extends to these scales the operator-norm continuity between the Sobolev spaces
`H^s`
(`TauCeti.sectionClassicalPseudodifferentialOperators.continuous_sectionChartSobolevExtension`). So
the operator norms are bounded by finitely many seminorms of the local symbols, and every
continuous family of operators, for instance a continuous lift of a homotopy of principal symbols
(`TauCeti.exists_continuous_sectionClassicalPrincipalSymbolLinearMap_eq`), acts as a norm continuous
family. In particular the Fredholm index of the action of an elliptic operator on `H^{s,p}`, on
`B^s_{p,q}`, from `C^{k,α}` to `C^{l,α'}` with `l + α' + m = k + α`, or from `W^{k,p}` to `W^{l,p}`
with `l + m = k`, is locally constant along continuous families of elliptic operators.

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
* `continuous_holderSectionPseudodifferentialCLM`,
  `continuous_littleHolderSectionPseudodifferentialCLM` and `continuous_sectionWkpExtension`: the
  same on the Hölder, little Hölder and `W^{k,p}` spaces of finite bundle atlases.
* `continuous_besselPotentialSectionPseudodifferentialDualCLM` and
  `continuous_besovSectionPseudodifferentialDualCLM`: the same for the transposes.
* `isLocallyConstant_index_besselPotentialSectionPseudodifferentialCLM`,
  `isLocallyConstant_index_besovSectionPseudodifferentialCLM`,
  `isLocallyConstant_index_littleBesovSectionPseudodifferentialCLM`,
  `isLocallyConstant_index_holderSectionPseudodifferentialCLM`,
  `isLocallyConstant_index_littleHolderSectionPseudodifferentialCLM` and
  `isLocallyConstant_index_sectionWkpExtension`: the indices on the `H^{s,p}`, Besov, little Besov,
  Hölder, little Hölder and `W^{k,p}` spaces are locally constant along continuous families of
  elliptic operators.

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

open Bundle MeasureTheory Topology
open scoped ContDiff Manifold ENNReal NNReal CompactConvergenceCLM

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

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- The closed-graph argument behind the operator-norm continuity theorems below. Let `L P` be
bounded operators into a Banach space `Y` of functionals on tests, embedded by an injective `j`
with continuous values on each test, and suppose that `j (L P u) = T P (i u)` for an action `T P`
which is additive in `P` and depends continuously on `P` at each point. Then `L` is continuous in
the operator norm. -/
private theorem continuous_of_toDistribution_eq {X Y D D' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [AddCommGroup D]
    [Module ℝ D] [TopologicalSpace D] {j : Y → D →L_c[ℝ] ℝ} (hj_add : ∀ v w, j (v + w) = j v + j w)
    (hj : Function.Injective j) (hjc : ∀ ψ, Continuous fun v ↦ j v ψ)
    {L : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m → X →L[ℝ] Y}
    (T : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m → D' → D →L_c[ℝ] ℝ) (hT : ∀ P Q v, T (P + Q) v = T P v + T Q v)
    (hTc : ∀ v, Continuous fun P ↦ T P v) (i : X → D') (hLT : ∀ P u, j (L P u) = T P (i u)) :
    Continuous L := by
  refine continuous_of_forall_continuous_apply_apply
    (j := .mk' (fun v ψ ↦ j v ψ) fun v w ↦ by ext; simp [hj_add])
    (DFunLike.coe_injective.comp hj)
    (continuous_pi hjc) (fun P Q u ↦ funext fun ψ ↦ ?_) fun u ↦ continuous_pi fun ψ ↦ ?_
  · simp only [AddMonoidHom.mk'_apply, Pi.add_apply, hLT, hT, _root_.add_apply]
  · simp only [AddMonoidHom.mk'_apply, hLT]
    exact (ContinuousEvalConst.continuous_eval_const ψ).comp (hTc (i u))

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
      A.besselPotentialSectionPseudodifferentialDualCLM B s p P.property hp hp_top :=
  continuous_of_toDistribution_eq (map_add _) B.besselPotentialToDistribution_injective
    (B.continuous_besselPotentialToDistribution_apply _ p)
    (fun P ↦ sectionPseudodifferentialDualCLM P.val P.property)
    (fun P Q ↦ DFunLike.congr_fun
      (sectionPseudodifferentialDualCLM_add P.property Q.property (P + Q).property))
    continuous_sectionPseudodifferentialDualCLM_apply (A.besselPotentialToDistribution s p)
    fun P ↦ besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualCLM A B
      P.property hp hp_top

/-- **The transpose is continuous in the operator norm on the Besov scale.** Over a compact manifold
modelled on `ℝⁿ`, `n ≠ 0`, for all `1 ≤ p, q ≤ ∞`, the transpose `T ↦ T ∘ P` from the functionals of
class `B^s_{p,q}` on the bundle tests of `F` to those of class `B^{s - m}_{p,q}` on the bundle tests
of `E` depends continuously, in the operator norm, on the classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`. -/
theorem continuous_besovSectionPseudodifferentialDualCLM
    (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ A.besovSectionPseudodifferentialDualCLM B φ s p q P.property :=
  continuous_of_toDistribution_eq (map_add _) (B.besovToDistribution_injective φ)
    (B.continuous_besovToDistribution_apply φ _ p q)
    (fun P ↦ sectionPseudodifferentialDualCLM P.val P.property)
    (fun P Q ↦ DFunLike.congr_fun
      (sectionPseudodifferentialDualCLM_add P.property Q.property (P + Q).property))
    continuous_sectionPseudodifferentialDualCLM_apply (A.besovToDistribution φ s p q)
    fun P ↦ besovToDistribution_besovSectionPseudodifferentialDualCLM A B φ P.property

end Transpose

/-! ### The action on distributional sections -/

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (W →L[ℝ] ℝ)
    (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))

omit [Fintype ι] [Fintype κ] in
/-- The closed-graph argument for the action on distributional sections. Let `L P` be bounded
operators into a Banach space `Y` of distributional sections of `F`, embedded by an injective `j`
with continuous values on each test, and suppose that `j (L P u)` is the image under `P` of a
distributional section `i u` of `E`. Then `L` is continuous in the operator norm. -/
private theorem continuous_of_toBundleDistribution_eq {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {j : Y → BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F}
    (hj_add : ∀ v w, j (v + w) = j v + j w) (hj : Function.Injective j)
    (hjc : ∀ ψ, Continuous fun v ↦ j v ψ)
    {L : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m → X →L[ℝ] Y} (i : X → BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
    (hLT : ∀ P u, j (L P u) =
      (sectionPseudodifferentialCLM P.val P.property).extendBundleDistributionCLM (i u)) :
    Continuous L :=
  continuous_of_toDistribution_eq hj_add hj hjc
    (fun P ↦ (sectionPseudodifferentialCLM P.val P.property).extendBundleDistributionCLM)
    (fun P Q ↦ DFunLike.congr_fun (extendBundleDistributionCLM_sectionPseudodifferentialCLM_add
      P.property Q.property (P + Q).property))
    continuous_extendBundleDistributionCLM_sectionPseudodifferentialCLM_apply
    i hLT

/-- **Operator-norm continuity on the `H^{s,p}` scale of distributional sections.** Over a compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, for every real `s` and `1 < p < ∞`, the action
`H^{s,p}(E) → H^{s - m,p}(F)` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order
`m` on distributional sections depends continuously on `P`, in the operator norm. -/
theorem continuous_besselPotentialSectionPseudodifferentialCLM {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      A.besselPotentialSectionPseudodifferentialCLM B s p P.property hp hp_top :=
  continuous_of_toBundleDistribution_eq (map_add _) B.besselPotentialToDistribution_injective
    (B.continuous_besselPotentialToDistribution_apply _ p)
    (A.besselPotentialToDistribution s p)
    fun P ↦ besselPotentialToDistribution_besselPotentialSectionPseudodifferentialCLM A B
      P.property hp hp_top

/-- **Operator-norm continuity on the Besov scale of distributional sections.** Over a compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, for every real `s` and all `1 ≤ p, q ≤ ∞`, the action
`B^s_{p,q}(E) → B^{s - m}_{p,q}(F)` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `m` on distributional sections depends continuously on `P`, in the operator norm. For
`p = q = ∞` this is the continuity of the action `𝒞^s → 𝒞^{s - m}` on the Hölder–Zygmund spaces. -/
theorem continuous_besovSectionPseudodifferentialCLM (φ : ContDiffBump (0 : CoordinateSpace n))
    (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ A.besovSectionPseudodifferentialCLM B φ s p q P.property :=
  continuous_of_toBundleDistribution_eq (map_add _) (B.besovToDistribution_injective φ)
    (B.continuous_besovToDistribution_apply φ _ p q)
    (A.besovToDistribution φ s p q)
    fun P ↦ besovToDistribution_besovSectionPseudodifferentialCLM A B P.property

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

/-- **The index on the Besov spaces is locally constant along continuous families of elliptic
operators.** On a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `y ↦ P y` be a family of elliptic
classical pseudodifferential operators `Γ(E) → Γ(F)` of order `m`, continuous for the coefficient
and remainder seminorms of the local symbols. For every real `s` and all `1 ≤ p, q ≤ ∞`, the index
of the action `B^s_{p,q}(E) → B^{s - m}_{p,q}(F)` of `P y` on distributional sections is a locally
constant function of `y`. For `p = q = ∞` this is the index on the Hölder–Zygmund spaces. -/
theorem isLocallyConstant_index_besovSectionPseudodifferentialCLM {X : Type*} [TopologicalSpace X]
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m} (hP : Continuous P) (hPe : ∀ y, IsSectionClassicalElliptic m (P y).val)
    (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] :
    IsLocallyConstant fun y ↦
      (A.besovSectionPseudodifferentialCLM B φ s p q (P y).property).index :=
  ((continuous_besovSectionPseudodifferentialCLM A B φ s p q).comp hP).isLocallyConstant_index
    fun y ↦ (hPe y).isFredholm_besovSectionPseudodifferentialCLM A B φ s p q (P y).property

/-- **The index on the little Besov spaces is locally constant along continuous families of elliptic
operators.** This is
`TauCeti.sectionClassicalPseudodifferentialOperators.isLocallyConstant_index_besovSectionPseudodifferentialCLM`
for the action `b^s_{p,∞}(E) → b^{s - m}_{p,∞}(F)`, `1 ≤ p ≤ ∞`. -/
theorem isLocallyConstant_index_littleBesovSectionPseudodifferentialCLM {X : Type*}
    [TopologicalSpace X] {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V)
      (E := E) (W := W) (F := F) m} (hP : Continuous P)
    (hPe : ∀ y, IsSectionClassicalElliptic m (P y).val)
    (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsLocallyConstant fun y ↦ ContinuousLinearMap.index (E := A.littleBesovSpace φ s p)
      (F := B.littleBesovSpace φ (s - m) p)
      (A.littleBesovSectionPseudodifferentialCLM B φ s p (P y).property) := by
  -- Both indices are twice the index of `P y` on smooth sections.
  convert isLocallyConstant_index_besovSectionPseudodifferentialCLM A B hP hPe φ s p ∞
    using 2 with y
  rw [(hPe y).index_besovSectionPseudodifferentialCLM A B φ s p ∞ (P y).property]
  exact (hPe y).index_littleBesovSectionPseudodifferentialCLM A B φ s p (P y).property

/-! ### The Hölder and `W^{k,p}` spaces of finite bundle atlases -/

section FiniteBundleAtlas

variable (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
  (B : FiniteBundleAtlas (CoordinateSpace n) M W F) {k l : ℕ}

/-- **Operator-norm continuity on the Hölder spaces.** Over a compact manifold modelled on `ℝⁿ`,
`n ≠ 0`, for `0 < α, α' < 1` and natural numbers with `l + α' + m ≤ k + α`, the action
`C^{k,α}(E) → C^{l,α'}(F)` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`
depends continuously on `P`, in the operator norm. -/
theorem continuous_holderSectionPseudodifferentialCLM {α α' : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (l : ℝ) + α' + m ≤ k + α) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      holderSectionPseudodifferentialCLM P.property A B k l hα0 hα1 hα0' hα1' hm :=
  continuous_of_toBundleDistribution_eq (map_add _) HolderSection.toBundleDistribution_injective
    HolderSection.continuous_toBundleDistribution_apply
    (HolderSection.toBundleDistribution A k α)
    fun P ↦ toBundleDistribution_holderSectionPseudodifferentialCLM P.property A B hα0 hα1 hα0' hα1'
      hm

/-- **Operator-norm continuity on the little Hölder spaces.** Over a compact manifold modelled on
`ℝⁿ`, `n ≠ 0`, for `0 < α, α' < 1` and natural numbers with `l + α' + m ≤ k + α`, the action
`h^{k,α}(E) → h^{l,α'}(F)` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`
depends continuously on `P`, in the operator norm. -/
theorem continuous_littleHolderSectionPseudodifferentialCLM {α α' : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (l : ℝ) + α' + m ≤ k + α) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      littleHolderSectionPseudodifferentialCLM P.property A B k l hα0 hα1 hα0' hα1' hm := by
  refine continuous_of_toBundleDistribution_eq
    (j := fun v : HolderSection.littleHolder B l α' ↦ HolderSection.toBundleDistribution B l α' v)
    (fun v w ↦ by simp)
    (HolderSection.toBundleDistribution_injective.comp Subtype.val_injective)
    (fun ψ ↦ (HolderSection.continuous_toBundleDistribution_apply ψ).comp
      (HolderSection.littleHolder B l α').subtypeL.continuous)
    (fun u ↦ HolderSection.toBundleDistribution A k α u) fun P u ↦ ?_
  rw [coe_littleHolderSectionPseudodifferentialCLM_apply,
    toBundleDistribution_holderSectionPseudodifferentialCLM]

/-- **The index on the Hölder spaces is locally constant along continuous families of elliptic
operators.** On a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `y ↦ P y` be a family of elliptic
classical pseudodifferential operators `Γ(E) → Γ(F)` of order `m`, continuous for the coefficient
and remainder seminorms of the local symbols. For `0 < α, α' < 1` and natural numbers with
`l + α' + m = k + α`, the index of the action `C^{k,α}(E) → C^{l,α'}(F)` of `P y` is a locally
constant function of `y`. -/
theorem isLocallyConstant_index_holderSectionPseudodifferentialCLM {X : Type*} [TopologicalSpace X]
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m} (hP : Continuous P) (hPe : ∀ y, IsSectionClassicalElliptic m (P y).val)
    {α α' : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1)
    (hm : (l : ℝ) + α' + m = k + α) :
    IsLocallyConstant fun y ↦
      (holderSectionPseudodifferentialCLM (P y).property A B k l hα0 hα1 hα0' hα1' hm.le).index :=
  ((continuous_holderSectionPseudodifferentialCLM A B hα0 hα1 hα0' hα1' hm.le).comp
    hP).isLocallyConstant_index fun y ↦
      (hPe y).isFredholm_holderSectionPseudodifferentialCLM A B (P y).property hα0 hα1 hα0' hα1' hm

omit [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] in
/-- **The index on the little Hölder spaces is locally constant along continuous families of
elliptic operators.** This is
`TauCeti.sectionClassicalPseudodifferentialOperators.isLocallyConstant_index_holderSectionPseudodifferentialCLM`
for the action `h^{k,α}(E) → h^{l,α'}(F)` between the closures of the smooth sections. -/
theorem isLocallyConstant_index_littleHolderSectionPseudodifferentialCLM {X : Type*}
    [TopologicalSpace X] {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V)
      (E := E) (W := W) (F := F) m} (hP : Continuous P)
    (hPe : ∀ y, IsSectionClassicalElliptic m (P y).val) {α α' : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (l : ℝ) + α' + m = k + α) :
    IsLocallyConstant fun y ↦ ContinuousLinearMap.index (E := HolderSection.littleHolder A k α)
      (F := HolderSection.littleHolder B l α')
      (littleHolderSectionPseudodifferentialCLM (P y).property A B k l hα0 hα1 hα0' hα1'
        hm.le) := by
  simp only [(hPe _).index_littleHolderSectionPseudodifferentialCLM A B (P _).property hα0 hα1 hα0'
    hα1' hm]
  exact (isLocallyConstant_index hP hPe).comp (2 * ·)

/-- **Operator-norm continuity on the `W^{k,p}` spaces.** Over a compact manifold modelled on `ℝⁿ`,
`n ≠ 0`, for `1 < p < ∞` and natural numbers with `l + m ≤ k`, the extension
`W^{k,p}(E) → W^{l,p}(F)` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`
depends continuously on `P`, in the operator norm. -/
theorem continuous_sectionWkpExtension {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hkl : l + m ≤ k) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ sectionWkpExtension A B P.val k l (p := p) :=
  continuous_of_toBundleDistribution_eq (map_add _) SobolevSection.toBundleDistribution_injective
    SobolevSection.continuous_toBundleDistribution_apply
    (SobolevSection.toBundleDistribution A volume p k)
    fun P ↦ toBundleDistribution_sectionWkpExtension A B P.property hp hp_top hkl

/-- **The index on `W^{k,p}` is locally constant along continuous families of elliptic operators.**
On a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `y ↦ P y` be a family of elliptic classical
pseudodifferential operators `Γ(E) → Γ(F)` of order `m`, continuous for the coefficient and
remainder seminorms of the local symbols. For `1 < p < ∞` and natural numbers with `l + m = k`, the
index of the extension `W^{k,p}(E) → W^{l,p}(F)` of `P y` is a locally constant function of `y`. -/
theorem isLocallyConstant_index_sectionWkpExtension {X : Type*} [TopologicalSpace X]
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m} (hP : Continuous P) (hPe : ∀ y, IsSectionClassicalElliptic m (P y).val)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (hkl : l + m = k) :
    IsLocallyConstant fun y ↦ (sectionWkpExtension A B (P y).val k l (p := p)).index :=
  ((continuous_sectionWkpExtension A B hp hp_top hkl.le).comp hP).isLocallyConstant_index fun y ↦
    IsSectionClassicalElliptic.isFredholm_sectionWkpExtension A B (P y).property (hPe y) hp hp_top
      hkl

end FiniteBundleAtlas

end TauCeti.sectionClassicalPseudodifferentialOperators
