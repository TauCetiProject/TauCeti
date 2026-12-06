/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BasepointChange
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Skeleton
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ZeroSkeleton
public import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# The chains on the based path space over the zero-skeleton

Let `C` be a CW complex in a space `B`, relative to a base `D`, and `b ∈ B`. Brown's semi-free model
of the chains `C_*(P_b B; R)` on the based Moore path space, over the chains `C_*(Ω_b B; R)` on the
Moore loops, is built along the filtration of `C_*(P_b B; R)` by the chains over the skeleta
(`TauCeti.pathFromChainSkeleton`), with one free generator for each cell. This file treats the
zero-cells, the first stage, where the generators are attached to nothing.

For each zero-cell `q`, with point `x_q`, choose a Moore path `τ_q` from `b` to `x_q`. The free
generator of `q` goes to the `0`-chain `[τ_q]` of `τ_q`, read in `C_*(P_b B; R)` by pushing it
forward along `TauCeti.MoorePathBetween.toMoorePathFrom`. So the free module on the zero-cells maps
to the chains over the zero-skeleton by `(α_q)_q ↦ ∑_q α_q · [τ_q]`, linearly over
`C_*(Ω_b B; R)`, and this map is a quasi-isomorphism
(`TauCeti.exists_mapRange_eq_and_linearCombination_add_differential_sub_mem_pathFromChainSkeleton`).
The statement is written as the relative cycles of the map being relative boundaries, modulo the
stage below the zero-skeleton, the chains on the paths ending in `D`, which is zero for an absolute
CW complex. In this form it is the hypothesis on the new
generators of the cell attachment step
`TauCeti.RowFiniteTwistingCocycle.exists_attach_of_forall_exists`, with the stages `-1` and `0` of
the filtration.

The chains over the zero-skeleton split over `D` and the zero-cells. A cube of paths ending in the
zero-skeleton ends in `D` or at a single zero-cell, since the cube is connected and `D` and the
points of the zero-cells are open and closed in the zero-skeleton; so these chains are the chains
over `D` plus the sums of chains over the fibres `P_{b→x_q} B` of the end point map
(`TauCeti.restrictScalars_pathFromChainSkeleton` with
`TauCeti.cubicalChainModuleSupportedIn_preimageSkeleton_zero_eq_sup_iSup`), and the sum is direct
modulo the chains over `D`, since the fibres are disjoint from each other and from the paths ending
in `D`
(`TauCeti.eq_zero_of_sum_cubicalChainModuleLinearMap_toMoorePathFrom_mem_pathFromChainSkeleton`).
Over the fibre of a single zero-cell, appending `τ_q` is a quasi-isomorphism
`C_*(Ω_b B) → C_*(P_{b→x_q} B)` of left modules
(`TauCeti.exists_cubicalChainDifferential_eq_and_smul_pathChainPoint_add_eq`).

## Main results

* `TauCeti.eq_zero_of_sum_cubicalChainModuleLinearMap_moorePathBetweenToMoorePathFrom_eq_zero`:
  chains over distinct fibres are independent.
* `TauCeti.eq_zero_of_sum_cubicalChainModuleLinearMap_toMoorePathFrom_mem_pathFromChainSkeleton`:
  they are also independent of the chains on the paths ending in the base.
* `TauCeti.exists_mapRange_eq_and_linearCombination_add_differential_sub_mem_pathFromChainSkeleton`:
  the free module on the zero-cells is quasi-isomorphic to the chains over the zero-skeleton, modulo
  the chains on the paths ending in the base.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3--4 and §7.1.
-/

public section

noncomputable section

open Set Topology Topology.RelCWComplex Finsupp

namespace TauCeti

open MoorePathBetween (isEmbedding_toMoorePathFrom toMoorePathFrom toMoorePathFrom_smul)

universe u

variable {B : Type u} [TopologicalSpace B] [T2Space B] {b : B} {C D : Set B} [RelCWComplex C D]
  {H : Type*} {R : Type*} [CommRing R]

/-- The chains over the fibre of a zero-cell lie over the zero-skeleton. -/
theorem cubicalChainModuleLinearMap_moorePathBetweenToMoorePathFrom_mem_pathFromChainSkeleton_zero
    (q : cell C 0)
    (x : cubicalChainModule (MoorePathBetween B b (zeroCellCenter C q))
      (MooreLoopSpace B (zeroCellCenter C q)) R) :
    cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _) x ∈
      pathFromChainSkeleton b C H R 0 :=
  mem_pathFromChainSkeleton.2 <| cubicalChainModuleLinearMap_mem_preimageSkeleton_zero
    MoorePathBetween.range_toMoorePathFrom.le x

/-- **Chains over distinct zero-cells are independent**: if a finite sum of chains over the fibres
of distinct zero-cells vanishes, every term vanishes. -/
theorem eq_zero_of_sum_cubicalChainModuleLinearMap_moorePathBetweenToMoorePathFrom_eq_zero
    {s : Finset (cell C 0)}
    {x : ∀ q : cell C 0, cubicalChainModule (MoorePathBetween B b (zeroCellCenter C q))
      (MooreLoopSpace B (zeroCellCenter C q)) R}
    (hx : ∑ q ∈ s,
      cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _) (x q) = 0)
    {q : cell C 0} (hq : q ∈ s) :
    x q = 0 :=
  eq_zero_of_sum_cubicalChainModuleLinearMap_eq_zero_of_range_subset
    (g := fun q ↦ toMoorePathFrom b (zeroCellCenter C q : B))
    (fun _ ↦ isEmbedding_toMoorePathFrom.injective)
    (fun _ ↦ MoorePathBetween.range_toMoorePathFrom.le) hx hq

/-- **Chains over the zero-cells are independent of the chains over the base**: if a finite sum
of chains over the fibres of distinct zero-cells lies over the base, every term vanishes. -/
theorem eq_zero_of_sum_cubicalChainModuleLinearMap_toMoorePathFrom_mem_pathFromChainSkeleton
    {s : Finset (cell C 0)}
    {x : ∀ q : cell C 0, cubicalChainModule (MoorePathBetween B b (zeroCellCenter C q))
      (MooreLoopSpace B (zeroCellCenter C q)) R}
    (hx : ∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _) (x q) ∈
      pathFromChainSkeleton b C H R (-1))
    {q : cell C 0} (hq : q ∈ s) :
    x q = 0 :=
  eq_zero_of_sum_cubicalChainModuleLinearMap_mem_preimage_base_of_range_subset
    (f := MoorePathFrom.endpoint B b)
    (g := fun q ↦ toMoorePathFrom b (zeroCellCenter C q : B))
    (fun _ ↦ isEmbedding_toMoorePathFrom.injective)
    (fun _ ↦ MoorePathBetween.range_toMoorePathFrom.le)
    ((mem_pathFromChainSkeleton_of_neg (by norm_num)).1 hx) hq

/-- A relative cycle `(y, w)` of the map `(α_q)_q ↦ ∑_q α_q · [τ q]` modulo the chains over the
base splits over the zero-cells: `w` is a chain `w₀` over the base plus chains `W q` over the fibres
of the zero-cells `q` of a finite set `s` carrying `y`, and `y q · [τ q]` bounds `W q` for each of
them. -/
private theorem exists_eq_add_sum_and_smul_pathChainPoint_eq
    (τ : ∀ q : cell C 0, MoorePathBetween B b (zeroCellCenter C q))
    (y : cell C 0 →₀ loopChainAlgebra B b R) (w : cubicalChainModule (MoorePathFrom B b) H R)
    (hw : w ∈ pathFromChainSkeleton b C H R 0)
    (hyw : linearCombination (loopChainAlgebra B b R)
        (fun q ↦ cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _)
          (pathChainPoint R (τ q))) y -
      cubicalChainModuleDifferential (MoorePathFrom B b) H R w ∈
        pathFromChainSkeleton b C H R (-1)) :
    ∃ w₀ ∈ pathFromChainSkeleton b C H R (-1),
      ∃ (W : ∀ q : cell C 0, cubicalChainModule (MoorePathBetween B b (zeroCellCenter C q))
        (MooreLoopSpace B (zeroCellCenter C q)) R) (s : Finset (cell C 0)), y.support ⊆ s ∧
        w = w₀ + ∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _) (W q) ∧
          ∀ q ∈ s, y q • pathChainPoint R (τ q) = cubicalChainModuleDifferential _ _ R (W q) := by
  classical
  obtain ⟨w₀, hw₀, W, t, hWt, rfl⟩ :=
    exists_eq_add_sum_cubicalChainModuleLinearMap_of_mem_preimageSkeleton_zero
      (G := fun q ↦ MooreLoopSpace B (zeroCellCenter C q))
      (g := fun q ↦ toMoorePathFrom b (zeroCellCenter C q : B))
      (fun _ ↦ isEmbedding_toMoorePathFrom) (fun _ ↦ MoorePathBetween.range_toMoorePathFrom)
      (mem_pathFromChainSkeleton.1 hw)
  have hw₀' : w₀ ∈ pathFromChainSkeleton b C H R (-1) :=
    (mem_pathFromChainSkeleton_of_neg (by norm_num)).2 hw₀
  set s := t ∪ y.support
  have hws : ∑ q ∈ t, cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _) (W q) =
      ∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _) (W q) :=
    Finset.sum_subset Finset.subset_union_left fun q _ hq ↦ by rw [hWt q hq, map_zero]
  have hys : linearCombination (loopChainAlgebra B b R)
      (fun q ↦ cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _)
        (pathChainPoint R (τ q))) y =
        ∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _)
          (y q • pathChainPoint R (τ q)) := by
    rw [linearCombination_apply]
    simp_rw [← cubicalChainModuleLinearMap_smul _ toMoorePathFrom_smul]
    exact sum_of_support_subset _ Finset.subset_union_right _ fun q _ ↦ by rw [zero_smul, map_zero]
  refine ⟨w₀, hw₀', W, s, Finset.subset_union_right, by rw [hws], fun q hq ↦ ?_⟩
  -- Over each zero-cell, `y q · [τ q]` bounds `W q`, since chains over distinct fibres are
  -- independent of each other and of the chains over the base.
  refine sub_eq_zero.1
    (eq_zero_of_sum_cubicalChainModuleLinearMap_toMoorePathFrom_mem_pathFromChainSkeleton
      (H := H)
      (x := fun q ↦ y q • pathChainPoint R (τ q) - cubicalChainModuleDifferential _ _ R (W q))
      ?_ hq)
  have h := Submodule.add_mem _ hyw (cubicalChainModuleDifferential_mem_pathFromChainSkeleton hw₀')
  convert h using 1
  simp only [map_sub, Finset.sum_sub_distrib, ← hys, ← cubicalChainModuleDifferential_linearMap,
    ← map_sum, ← hws, map_add]
  abel

/-- **The free module on the zero-cells is quasi-isomorphic to the chains over the
zero-skeleton.** Choose a Moore path `τ q` from `b` to each zero-cell `q`, and send the free
generator of `q` to the `0`-chain `[τ q]`, read in `C_*(P_b B; R)`. Every relative cycle `(y, w)` of
the resulting map `(α_q)_q ↦ ∑_q α_q · [τ q]`, with `w` over the zero-skeleton, is a relative
boundary `(d y', ∑_q y'_q · [τ q] + d w')` with `w'` over the zero-skeleton, modulo the chains over
the stage `-1`, the chains on the paths ending in the base `D` (zero for an absolute CW complex).

This is the hypothesis on the new generators in
`TauCeti.RowFiniteTwistingCocycle.exists_attach_of_forall_exists` for the zero-cells, with the
stages `-1` and `0` of `TauCeti.pathFromChainSkeleton`. -/
theorem exists_mapRange_eq_and_linearCombination_add_differential_sub_mem_pathFromChainSkeleton
    (τ : ∀ q : cell C 0, MoorePathBetween B b (zeroCellCenter C q))
    (y : cell C 0 →₀ loopChainAlgebra B b R) (w : cubicalChainModule (MoorePathFrom B b) H R)
    (hy : mapRange.linearMap (cubicalChainDifferential (MooreLoopSpace B b) R) y = 0)
    (hw : w ∈ pathFromChainSkeleton b C H R 0)
    (hyw : linearCombination (loopChainAlgebra B b R)
        (fun q ↦ cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _)
          (pathChainPoint R (τ q))) y -
      cubicalChainModuleDifferential (MoorePathFrom B b) H R w ∈
        pathFromChainSkeleton b C H R (-1)) :
    ∃ (y' : cell C 0 →₀ loopChainAlgebra B b R) (w' : cubicalChainModule (MoorePathFrom B b) H R),
      w' ∈ pathFromChainSkeleton b C H R 0 ∧
        mapRange.linearMap (cubicalChainDifferential (MooreLoopSpace B b) R) y' = y ∧
          linearCombination (loopChainAlgebra B b R)
              (fun q ↦ cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _)
                (pathChainPoint R (τ q))) y' +
            cubicalChainModuleDifferential (MoorePathFrom B b) H R w' - w ∈
              pathFromChainSkeleton b C H R (-1) := by
  classical
  -- Split `w` over the base and the zero-cells; over each zero-cell, `y q · [τ q]` bounds `W q`.
  obtain ⟨w₀, hw₀, W, s, hys, rfl, heq⟩ :=
    exists_eq_add_sum_and_smul_pathChainPoint_eq τ y w hw hyw
  -- Over each zero-cell, appending `τ q` is a quasi-isomorphism.
  choose! α' W' hα' hW' using fun q hq ↦
    exists_cubicalChainDifferential_eq_and_smul_pathChainPoint_add_eq (τ q)
      (by simpa using DFunLike.congr_fun hy q) (heq q hq)
  refine ⟨∑ q ∈ s, single q (α' q),
    ∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _) (W' q),
    Submodule.sum_mem _ fun q _ ↦
      cubicalChainModuleLinearMap_moorePathBetweenToMoorePathFrom_mem_pathFromChainSkeleton_zero
        q _,
    ?_, ?_⟩
  · refine Finsupp.ext fun q ↦ ?_
    simp only [map_sum, mapRange.linearMap_apply, mapRange_single, Finset.sum_apply',
      single_apply, Finset.sum_ite_eq']
    split_ifs with hq
    · exact hα' q hq
    · exact (notMem_support_iff.1 fun h ↦ hq (hys h)).symm
  · -- The terms over the zero-cells cancel, and what is left is minus the chain over the base.
    have hcancel : linearCombination (loopChainAlgebra B b R)
          (fun q ↦ cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _)
            (pathChainPoint R (τ q))) (∑ q ∈ s, single q (α' q)) +
        cubicalChainModuleDifferential (MoorePathFrom B b) H R
          (∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _) (W' q)) =
        ∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R (toMoorePathFrom b _) (W q) := by
      rw [map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [linearCombination_single, ← cubicalChainModuleLinearMap_smul _ toMoorePathFrom_smul,
        cubicalChainModuleDifferential_linearMap, ← map_add, hW' q hq]
    rw [hcancel, add_comm w₀, sub_add_eq_sub_sub, sub_self, zero_sub]
    exact Submodule.neg_mem _ hw₀

end TauCeti
