/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Bimodule
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ZeroSkeleton
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import TauCeti.Topology.CWComplex.Classical.Zero
public import TauCeti.Topology.PathSpace.Moore.Replacement.Append

/-!
# The chains on the Moore-path replacement over the zero-skeleton

Let `p : E → B` be a continuous map, `E'` the total space of its Moore-path replacement and `F'_x`
its fibre over `x`, the pairs `(e, γ)` of a point `e ∈ E` and a Moore path `γ` from `p e` to `x`.
Let `C ⊆ B` be a CW complex relative to a base `D`, and `b ∈ B`. The chains on `E'` are filtered by
the chains supported over the preimages of the skeleta of `C` under the end point map `E' → B`,
starting with the chains over `D`. This file computes the first stage, over the zero-skeleton,
modulo the chains over `D`, in terms of the chains on the fibre `F'_b`, one copy for each
zero-cell.

For each zero-cell `q`, with point `x_q`, choose a Moore path `τ q` from `b` to `x_q`. Pair the
coefficient `σ_q` of `q`, a chain of `F'_b`, with the `0`-chain `[τ q]` of the path along the append
map `F'_b × P_b B → E'`. The resulting map `(σ_q)_q ↦ ∑_q append_*(σ_q × [τ q])` is a
quasi-isomorphism onto the chains over the zero-skeleton modulo those over `D`
(`exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_zero`, in
the namespace `TauCeti`), written on chains as in
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.PositiveCell`: every relative cycle is a
relative boundary, modulo the stage below the zero-skeleton, the chains over `D`, which are zero
for an absolute CW complex.

The chains over the zero-skeleton split over the base and the zero-cells, as a chain over `D` plus
finite sums of chains of the fibres over the points of the zero-cells, independent of each other
and of the base
(`TauCeti.exists_eq_add_sum_cubicalChainModuleLinearMap_of_mem_preimageSkeleton_zero`,
`TauCeti.eq_zero_of_sum_cubicalChainModuleLinearMap_mem_preimage_base_of_range_subset`), as for the
based path space in `TauCeti.AlgebraicTopology.DGLocalSystem.Path.ZeroCell`.
Over a single zero-cell, `append_*(σ × [τ q])` is the push-forward of `σ` along appending `τ q`,
`F'_b → F'_{x_q}`, a homotopy equivalence (`TauCeti.MooreReplacement.Fiber.appendHomotopyEquiv`),
hence a weak homotopy equivalence and a quasi-isomorphism on chains (in the namespace
`ContinuousMap.IsWeakHomotopyEquivalence`,
`exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq`).

## Main results

* `exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_zero`: the
  coefficient vectors on the zero-cells are quasi-isomorphic to the chains on `E'` over the
  zero-skeleton, modulo the chains over the base.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (Theorem 7.2.1).
-/

public section

noncomputable section

open Set Topology Topology.RelCWComplex Finsupp

namespace TauCeti

open MooreReplacement

universe u

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {p : C(E, B)}
  {b : B} {C D : Set B} [RelCWComplex C D] {H : Type*} {R : Type u} [CommRing R]

/-- The inclusion of the fibre `F'_x` into the total space `E'` of the Moore-path replacement. -/
private abbrev fiberVal (x : B) : C(Fiber p x, MooreReplacement p) :=
  ⟨Fiber.val, Fiber.continuous_val⟩

omit [T2Space B] in
/-- Pairing a coefficient with the point chain of a path `δ` from `b` along the append map
`F'_b × P_b B → E'` is the push-forward along appending `δ` to the fibre. -/
private theorem cubicalChainPairing_appendFromMap_pathChainPoint {x : B}
    (δ : MoorePathBetween B b x) (c : cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    cubicalChainPairing (MooreLoopSpace B b) H R (Fiber.appendFromMap p b) c
        (cubicalChainModuleLinearMap (G' := H) R (MoorePathBetween.toMoorePathFrom b x)
          (pathChainPoint R δ)) =
      cubicalChainModuleLinearMap (G' := H) R (fiberVal x)
        (cubicalChainModuleLinearMap (G' := MooreLoopSpace B b) R
          (Fiber.appendHomotopyEquiv δ).toFun c) := by
  rw [pathChainPoint_def, cubicalChainModuleLinearMap_lof, NormalizedCubicalChain.map_ofCube,
    show (MoorePathBetween.toMoorePathFrom b x).comp (SingularCube.point δ) =
      SingularCube.point (MoorePathBetween.toMoorePathFrom b x δ) from
        ContinuousMap.ext fun _ ↦ by simp,
    cubicalChainPairing_lof_point_right, cubicalChainModuleLinearMap_linearMap]
  -- Both maps append `δ` to a point of the fibre.
  have hmap : (Fiber.appendFromMap p b).comp ((ContinuousMap.id _).prodMk
      (ContinuousMap.const _ (MoorePathBetween.toMoorePathFrom b x δ))) =
        (fiberVal x).comp (Fiber.appendHomotopyEquiv δ).toFun :=
    ContinuousMap.ext fun y ↦ MooreReplacement.ext (by simp) (by simp)
  rw [hmap]

/-- On a single zero-cell `q`, pairing with the point chain of `τ q` is the push-forward along
appending `τ q` to the fibre, read in the total space. -/
private theorem coefficientPairing_pathChainPoint_single
    (τ : ∀ q : cell C 0, MoorePathBetween B b (zeroCellCenter C q)) (q : cell C 0)
    (x : cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    coefficientPairing (fun q ↦ cubicalChainModuleLinearMap (G' := H) R
        (MoorePathBetween.toMoorePathFrom b _) (pathChainPoint R (τ q)))
        (Fiber.appendFromMap p b) (single q x) =
      cubicalChainModuleLinearMap (G' := H) R (fiberVal (p := p) (zeroCellCenter C q : B))
        (cubicalChainModuleLinearMap (G' := MooreLoopSpace B b) R
          (Fiber.appendHomotopyEquiv (τ q)).toFun x) := by
  rw [coefficientPairing_single, cubicalChainPairing_appendFromMap_pathChainPoint]

/-- **A relative cycle over the zero-skeleton splits over the base and the zero-cells.** If the
pairing of `c` with the point chains of the paths `τ q` bounds a chain `w` over the zero-skeleton,
modulo the chains over the base `D`, then `w` is a chain `w₀` over `D` plus a finite sum of chains
`W q` of the fibres over the zero-cells, on a finite set `s` containing the support of `c`, and over
each zero-cell appending `τ q` to `c q` bounds `W q`. -/
private theorem exists_eq_add_sum_and_forall_cubicalChainModuleLinearMap_eq
    (τ : ∀ q : cell C 0, MoorePathBetween B b (zeroCellCenter C q))
    {c : cell C 0 →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    {w : cubicalChainModule (MooreReplacement p) H R}
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) 0))
    (hcw : coefficientPairing (fun q ↦ cubicalChainModuleLinearMap (G' := H) R
        (MoorePathBetween.toMoorePathFrom b _) (pathChainPoint R (τ q)))
        (Fiber.appendFromMap p b) c - cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
      cubicalChainModuleSupportedIn H R (endpoint p ⁻¹' D)) :
    ∃ w₀ ∈ cubicalChainModuleSupportedIn H R (endpoint p ⁻¹' D),
      ∃ (W : ∀ q : cell C 0,
          cubicalChainModule (Fiber p (zeroCellCenter C q)) (MooreLoopSpace B b) R)
        (s : Finset (cell C 0)), c.support ⊆ s ∧
        w = w₀ + ∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R
          (fiberVal (p := p) (zeroCellCenter C q : B)) (W q) ∧
        ∀ q ∈ s, cubicalChainModuleLinearMap (G' := MooreLoopSpace B b) R
          (Fiber.appendHomotopyEquiv (τ q)).toFun (c q) =
            cubicalChainModuleDifferential _ _ R (W q) := by
  classical
  obtain ⟨w₀, hw₀, W, t, hWt, rfl⟩ :=
    exists_eq_add_sum_cubicalChainModuleLinearMap_of_mem_preimageSkeleton_zero
      (G := fun _ ↦ MooreLoopSpace B b) (g := fun q ↦ fiberVal (p := p) (zeroCellCenter C q : B))
      (fun _ ↦ Fiber.isEmbedding_val) (fun _ ↦ Fiber.range_val) hw
  have hws : ∑ q ∈ t, cubicalChainModuleLinearMap (G' := H) R
      (fiberVal (p := p) (zeroCellCenter C q : B)) (W q) =
        ∑ q ∈ t ∪ c.support, cubicalChainModuleLinearMap (G' := H) R
          (fiberVal (p := p) (zeroCellCenter C q : B)) (W q) :=
    Finset.sum_subset Finset.subset_union_left fun q _ hq ↦ by rw [hWt q hq, map_zero]
  have hcs : coefficientPairing (fun q ↦ cubicalChainModuleLinearMap (G' := H) R
        (MoorePathBetween.toMoorePathFrom b _) (pathChainPoint R (τ q)))
        (Fiber.appendFromMap p b) c =
      ∑ q ∈ t ∪ c.support, coefficientPairing (fun q ↦ cubicalChainModuleLinearMap (G' := H) R
        (MoorePathBetween.toMoorePathFrom b _) (pathChainPoint R (τ q)))
        (Fiber.appendFromMap p b) (single q (c q)) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [map_finsuppSum]
    exact Finsupp.sum_of_support_subset _ Finset.subset_union_right _ fun q _ ↦ by
      rw [single_zero, map_zero]
  refine ⟨w₀, hw₀, W, t ∪ c.support, Finset.subset_union_right, by rw [hws], fun q hq ↦ ?_⟩
  -- Chains over distinct zero-cells are independent of each other and of the base.
  refine sub_eq_zero.1
    (eq_zero_of_sum_cubicalChainModuleLinearMap_mem_preimage_base_of_range_subset (H := H)
      (g := fun q ↦ fiberVal (p := p) (zeroCellCenter C q : B))
      (fun _ ↦ Fiber.isEmbedding_val.injective)
      (fun _ ↦ Fiber.range_val.le)
      (x := fun q ↦ cubicalChainModuleLinearMap (G' := MooreLoopSpace B b) R
        (Fiber.appendHomotopyEquiv (τ q)).toFun (c q) -
          cubicalChainModuleDifferential _ _ R (W q)) ?_ hq)
  -- The sum is the relative cycle `hcw` plus the boundary of the chain `w₀` over the base.
  convert add_mem hcw (cubicalChainModuleDifferential_mem_cubicalChainModuleSupportedIn hw₀)
    using 1
  simp only [map_sub, Finset.sum_sub_distrib, ← coefficientPairing_pathChainPoint_single, ← hcs,
    ← cubicalChainModuleDifferential_linearMap, ← map_sum, ← hws, map_add]
  abel

/-- **The coefficients on the zero-cells are quasi-isomorphic to the chains on the Moore-path
replacement over the zero-skeleton, modulo the base.** Let `C ⊆ B` be a CW complex relative to a
base `D`. Choose a Moore path `τ q` from `b` to each zero-cell `q`, and pair the coefficient
`σ_q ∈ C_*(F'_b)` of `q` with the `0`-chain `[τ q]`, read in `C_*(P_b B)`, along the append map
`F'_b × P_b B → E'`. Every relative cycle `(σ, w)` of the resulting map
`(σ_q)_q ↦ ∑_q append_*(σ_q × [τ q])`, with `w` over the zero-skeleton, is a relative boundary
`(d σ', ∑_q append_*(σ'_q × [τ q]) + d w')` with `w'` over the zero-skeleton, modulo the chains
over the stage `-1` of the skeletal filtration, the chains over `D`, which are zero for an absolute
CW complex. -/
theorem exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_zero
    (τ : ∀ q : cell C 0, MoorePathBetween B b (zeroCellCenter C q))
    (c : cell C 0 →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
    (w : cubicalChainModule (MooreReplacement p) H R)
    (hc : mapRange.linearMap
      (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) c = 0)
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) 0))
    (hcw : coefficientPairing (fun q ↦ cubicalChainModuleLinearMap (G' := H) R
        (MoorePathBetween.toMoorePathFrom b _) (pathChainPoint R (τ q)))
        (Fiber.appendFromMap p b) c - cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
      cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (-1))) :
    ∃ (c' : cell C 0 →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
      (w' : cubicalChainModule (MooreReplacement p) H R),
      w' ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) 0) ∧
        mapRange.linearMap
          (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) c' = c ∧
          coefficientPairing (fun q ↦ cubicalChainModuleLinearMap (G' := H) R
              (MoorePathBetween.toMoorePathFrom b _) (pathChainPoint R (τ q)))
              (Fiber.appendFromMap p b) c' +
            cubicalChainModuleDifferential (MooreReplacement p) H R w' - w ∈
          cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (-1)) := by
  classical
  rw [preimageSkeleton_of_neg (q := -1) _ (by norm_num)] at hcw ⊢
  -- Split `w` over the base and the zero-cells, where appending `τ q` is a homotopy equivalence of
  -- fibres.
  obtain ⟨w₀, hw₀, W, s, hcs, rfl, heq⟩ :=
    exists_eq_add_sum_and_forall_cubicalChainModuleLinearMap_eq τ hw hcw
  choose! c' W' hc' hW' using fun q hq ↦
    (Fiber.appendHomotopyEquiv (p := p) (τ q)).isWeakHomotopyEquivalence
      |>.exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq
        (by simpa using DFunLike.congr_fun hc q) (heq q hq)
  refine ⟨∑ q ∈ s, single q (c' q),
    ∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R
      (fiberVal (p := p) (zeroCellCenter C q : B)) (W' q),
    Submodule.sum_mem _ fun q _ ↦ cubicalChainModuleLinearMap_mem_preimageSkeleton_zero
      Fiber.range_val.le _, ?_, ?_⟩
  · refine Finsupp.ext fun q ↦ ?_
    simp only [map_sum, mapRange.linearMap_apply, mapRange_single, Finset.sum_apply',
      single_apply, Finset.sum_ite_eq']
    split_ifs with hq
    · exact hc' q hq
    · exact (notMem_support_iff.1 fun h ↦ hq (hcs h)).symm
  · -- Over each zero-cell the error vanishes, so the whole error is `-w₀`, a chain over the base.
    have hcell : ∀ q ∈ s, coefficientPairing (fun q ↦ cubicalChainModuleLinearMap (G' := H) R
          (MoorePathBetween.toMoorePathFrom b _) (pathChainPoint R (τ q)))
          (Fiber.appendFromMap p b) (single q (c' q)) +
        cubicalChainModuleDifferential (MooreReplacement p) H R
          (cubicalChainModuleLinearMap (G' := H) R
            (fiberVal (p := p) (zeroCellCenter C q : B)) (W' q)) =
        cubicalChainModuleLinearMap (G' := H) R
          (fiberVal (p := p) (zeroCellCenter C q : B)) (W q) := fun q hq ↦ by
      rw [coefficientPairing_pathChainPoint_single, cubicalChainModuleDifferential_linearMap,
        ← map_add, hW' q hq]
    convert neg_mem hw₀ using 1
    rw [map_sum, map_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl hcell]
    abel

end TauCeti
