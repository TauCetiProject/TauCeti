/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Distribution
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Cutoff

/-!
# Pseudodifferential operators are continuous on smooth sections

Let `M` be a `σ`-compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles
over `M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator (`TauCeti.sectionClassicalPseudodifferentialOperators`). This file
proves that `P` is continuous for the `C^∞` topologies `ContMDiffSection.frameTopology` of the
smooth sections of `E` and `F`, computed in any covering families of smooth frames
(`TauCeti.continuous_of_mem_sectionClassicalPseudodifferentialOperators`).

On bundle tests, the compactly supported smooth sections, `P` acts as a continuous linear map
(`TauCeti.BundleTest.sectionPseudodifferentialCLM`). Since `P` is properly supported, near a compact
set `P u` only depends on `u` on a compact set, so there it is the action of `P` on the test `g u`
for a compactly supported cutoff `g`. Cutting off is continuous
(`TauCeti.BundleTest.continuous_cutoff`), and continuity into the `C^∞` topology is local on the
base (`ContMDiffSection.continuous_frameTopology_of_forall_isCompact`).

On a compact manifold, continuity of a linear map between the Fréchet spaces of smooth sections is
the statement that each `C^k` seminorm of `P u` is bounded by a multiple of some `C^l` seminorm of
`u`: `P` loses at most finitely many derivatives. The sharper Hölder estimates, with the loss given
by the order of `P`, are `TauCeti.exists_norm_holderSection_ofContMDiffSection_apply_le`.

Composing with the joint continuity of evaluation (`ContMDiffSection.continuous_totalSpace_eval`),
`P` maps families of smooth sections `u y`, jointly smooth in a parameter `y` of a manifold and the
point, to families `P (u y)` that are jointly continuous in `y` and the point
(`TauCeti.continuous_totalSpaceMk_apply_of_mem_sectionClassicalPseudodifferentialOperators`): a
jointly smooth family is continuous for the `C^∞` topology
(`ContMDiffSection.continuous_frameTopology_of_contMDiff`). For instance `y` can be an element of a
Lie group moving a fixed section by a smooth action.

## Main results

* `TauCeti.continuous_of_mem_sectionClassicalPseudodifferentialOperators`: classical
  pseudodifferential operators are continuous on smooth sections.
* `TauCeti.continuous_totalSpaceMk_apply_of_mem_sectionClassicalPseudodifferentialOperators`: they
  map jointly smooth families of sections to jointly continuous families.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (properly supported pseudodifferential operators on manifolds act continuously on smooth
  functions).
* M. Taylor, *Pseudodifferential Operators*, Princeton University Press, 1981, Chapter II, §5
  (pseudodifferential operators on compact manifolds, acting on smooth sections).
-/

public noncomputable section

open Bundle TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M]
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
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-- **Pseudodifferential operators are continuous on smooth sections.** On a `σ`-compact manifold, a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` is continuous for the `C^∞` topologies
`ContMDiffSection.frameTopology` of any covering families of smooth frames of `E` and of `F`. -/
theorem continuous_of_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {ι : Type*} (e : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
    {κ : Type*} (e' : κ → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (e' j)]
    (U' : κ → Opens M) (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet)
    (hcover' : ∀ x, ∃ j, x ∈ U' j) :
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e' U' hU'
    Continuous P := by
  let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
  let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e' U' hU'
  -- Continuity is local. Over a compact set `K`, the operator only sees its input on a compact set
  -- `K'`, so `P s` agrees near `K` with the continuous action of `P` on the bundle test `g s`, for
  -- a compactly supported cutoff `g` equal to `1` on `K'`.
  refine continuous_frameTopology_of_forall_isCompact e' U' hU' fun K hK ↦ ?_
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨K', hK', hPK⟩ := (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1
    |>.exists_isCompact_forall_eqOn hL
  obtain ⟨g, hg, hg1⟩ :=
    hK'.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  refine ⟨fun s ↦ BundleTest.toSection ℝ _ W F
      (BundleTest.sectionPseudodifferentialCLM P hP (BundleTest.cutoff V E g hg s)),
    (BundleTest.continuous_toSection ℝ e' U' hU' hcover').comp
      ((BundleTest.sectionPseudodifferentialCLM P hP).continuous.comp
        (BundleTest.continuous_cutoff e U hU hcover hg)), fun s ↦ ?_⟩
  refine Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hKL) fun x hx ↦ ?_
  have h := hPK s (BundleTest.toSection ℝ _ V E (BundleTest.cutoff V E g hg s))
    (fun y hy ↦ by simp [hg1.self_of_nhdsSet y hy]) x (interior_subset hx)
  simpa [BundleTest.toSection_eq_val] using h

/-- **Pseudodifferential operators map smooth families to continuous families.** On a `σ`-compact
manifold, let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator and `u y` a family of
smooth sections of `E`, indexed by a smooth manifold `Y`, such that `(y, x) ↦ u y x` is smooth as a
map into the total space. Then `(y, x) ↦ P (u y) x` is continuous as a map into the total space of
`F`. -/
theorem continuous_totalSpaceMk_apply_of_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
    [IsManifold IY ∞ Y] {u : Y → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : ContMDiff (IY.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
      fun z : Y × M ↦ TotalSpace.mk' V z.2 (u z.1 z.2)) :
    Continuous fun z : Y × M ↦ TotalSpace.mk' W z.2 (P (u z.1) z.2) := by
  -- Use the frames of the trivializations at all points, for which the frame topologies are
  -- defined and cover `M`.
  let e (x : M) := trivializationAt V E x
  let U (x : M) : Opens M := ⟨(e x).baseSet, (e x).open_baseSet⟩
  let e' (x : M) := trivializationAt W F x
  let U' (x : M) : Opens M := ⟨(e' x).baseSet, (e' x).open_baseSet⟩
  have hU (x : M) : (U x : Set M) ⊆ (e x).baseSet := subset_rfl
  have hU' (x : M) : (U' x : Set M) ⊆ (e' x).baseSet := subset_rfl
  have hcover (x : M) : ∃ y, x ∈ U y := ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  have hcover' (x : M) : ∃ y, x ∈ U' y := ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
  let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e' U' hU'
  exact (continuous_totalSpace_eval e' U' hU' hcover').comp
    (((continuous_of_mem_sectionClassicalPseudodifferentialOperators hP e U hU hcover e' U' hU'
      hcover').comp (continuous_frameTopology_of_contMDiff e U hU hu)).prodMap continuous_id)

end TauCeti
