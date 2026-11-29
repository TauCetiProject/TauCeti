/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Bimodule
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.HomotopyInvariance
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import TauCeti.Topology.CWComplex.Classical.Zero
public import TauCeti.Topology.PathSpace.Moore.Replacement.Append

/-!
# The chains on the Moore-path replacement over the zero-skeleton

Let `p : E → B` be a continuous map, `E'` the total space of its Moore-path replacement and `F'_x`
its fibre over `x`, the pairs `(e, γ)` of a point `e ∈ E` and a Moore path `γ` from `p e` to `x`.
Let `C ⊆ B` be a CW complex and `b ∈ B`. The chains on `E'` are filtered by the chains supported
over the preimages of the skeleta of `C` under the end point map `E' → B`. This file computes the
first stage, over the zero-skeleton, in terms of the chains on the fibre `F'_b`, one copy for each
zero-cell.

For each zero-cell `q`, with point `x_q`, choose a Moore path `τ q` from `b` to `x_q`. Pair the
coefficient `σ_q` of `q`, a chain of `F'_b`, with the `0`-chain `[τ q]` of the path along the append
map `F'_b × P_b B → E'`. The resulting map `(σ_q)_q ↦ ∑_q append_*(σ_q × [τ q])` is a
quasi-isomorphism onto the chains over the zero-skeleton
(`exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_zero`, in
the namespace `TauCeti`), written on chains as in
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.PositiveCell`: every relative cycle is a
relative boundary, modulo the stage below the zero-skeleton, which is zero.

The chains over the zero-skeleton split over the zero-cells: a cube of `E'` over the zero-skeleton
lies over a single zero-cell, since the cube is connected and the zero-skeleton is discrete
(`TauCeti.exists_forall_eq_zeroCellPoint`), and chains over distinct zero-cells are independent.
Over a single zero-cell, `append_*(σ × [τ q])` is the push-forward of `σ` along appending `τ q`,
`F'_b → F'_{x_q}`, a homotopy equivalence (`TauCeti.MooreReplacement.Fiber.appendHomotopyEquiv`),
which is a quasi-isomorphism on chains
(`ContinuousMap.HomotopyEquiv.exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq`).

## Main results

* `exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_zero`: the
  coefficient vectors on the zero-cells are quasi-isomorphic to the chains on `E'` over the
  zero-skeleton.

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
  {b : B} {C : Set B} [CWComplex C] {H : Type*} {R : Type u} [CommRing R]

/-- The inclusion of the fibre `F'_x` into the total space `E'` of the Moore-path replacement. -/
private abbrev fiberVal (x : B) : C(Fiber p x, MooreReplacement p) :=
  ⟨Fiber.val, Fiber.continuous_val⟩

omit [T2Space B] in
/-- The chains of the fibre `F'_x`, pushed forward to the total space of the replacement, are the
chains supported over the point `x`. -/
private theorem range_cubicalChainModuleLinearMap_fiberVal (x : B) {G : Type*} :
    LinearMap.range (cubicalChainModuleLinearMap (G := G) (G' := H) R (fiberVal (p := p) x)) =
      cubicalChainModuleSupportedIn H R (endpoint p ⁻¹' {x}) := by
  rw [range_cubicalChainModuleLinearMap Fiber.isEmbedding_val.isInducing, ContinuousMap.coe_mk,
    Fiber.range_val]

/-- The chains of the fibre over a zero-cell lie over the zero-skeleton. -/
private theorem cubicalChainModuleLinearMap_fiberVal_mem_preimageSkeleton_zero (q : cell C 0)
    {G : Type*} (x : cubicalChainModule (Fiber p (zeroCellPoint C q)) G R) :
    cubicalChainModuleLinearMap (G' := H) R (fiberVal (p := p) (zeroCellPoint C q)) x ∈
      cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) 0) := by
  refine cubicalChainModuleSupportedIn_mono ?_
    ((range_cubicalChainModuleLinearMap_fiberVal (H := H) (R := R) _).le
      (LinearMap.mem_range_self _ x))
  intro y hy
  rw [mem_preimage, mem_singleton_iff] at hy
  refine (mem_preimageSkeleton_iff _ _ _).2 ?_
  simpa [hy] using (zeroCellPoint C q).property

/-- **The chains over the zero-skeleton split over the zero-cells**: they are the sums of the
chains supported over the points of the zero-cells. A cube of `E'` over the zero-skeleton lies over
a single zero-cell, since the cube is connected and the zero-skeleton is discrete. -/
private theorem cubicalChainModuleSupportedIn_preimageSkeleton_zero :
    cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) 0) =
      ⨆ q : cell C 0, cubicalChainModuleSupportedIn H R
        (endpoint p ⁻¹' {(zeroCellPoint C q : B)}) := by
  refine le_antisymm ?_ (iSup_le fun q ↦ cubicalChainModuleSupportedIn_mono fun y hy ↦ ?_)
  · rw [cubicalChainModuleSupportedIn_eq_span, Submodule.span_le]
    rintro _ ⟨n, σ, hσ, rfl⟩
    obtain ⟨q, hq⟩ := exists_forall_eq_zeroCellPoint (C := C)
      ((map_continuous (endpoint p)).comp (map_continuous σ))
      fun t ↦ by simpa using (mem_preimageSkeleton_iff _ _ _).1 (hσ ⟨t, rfl⟩)
    exact Submodule.mem_iSup_of_mem q
      (cubicalChainModuleLof_ofCube_mem_cubicalChainModuleSupportedIn
        (by rintro _ ⟨t, rfl⟩; exact hq t))
  · rw [mem_preimage, mem_singleton_iff] at hy
    refine (mem_preimageSkeleton_iff _ _ _).2 ?_
    simpa [hy] using (zeroCellPoint C q).property

/-- **Chains over distinct zero-cells are independent**: if a finite sum of chains of the fibres
over distinct zero-cells vanishes in the total space, every term vanishes. -/
private theorem eq_zero_of_sum_cubicalChainModuleLinearMap_fiberVal_eq_zero {G : Type*}
    {s : Finset (cell C 0)}
    {x : ∀ q : cell C 0, cubicalChainModule (Fiber p (zeroCellPoint C q)) G R}
    (hx : ∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R
      (fiberVal (p := p) (zeroCellPoint C q : B)) (x q) = 0)
    {q : cell C 0} (hq : q ∈ s) :
    x q = 0 :=
  cubicalChainModuleLinearMap_injective (H := H) Fiber.isEmbedding_val.injective <| by
    rw [map_zero]
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
      (iSupIndep_cubicalChainModuleSupportedIn fun q q' hqq' ↦ Disjoint.preimage _
        (disjoint_singleton.2 fun h ↦ hqq' (zeroCellPoint_injective C (Subtype.ext h)))) s _
      (fun q _ ↦ (range_cubicalChainModuleLinearMap_fiberVal (H := H) (R := R) _).le
        (LinearMap.mem_range_self _ (x q)))
      hx q hq

/-- A chain over the zero-skeleton is a finite sum of chains of the fibres over the zero-cells, and
the chains of the fibres vanish off the finite set. -/
private theorem exists_eq_sum_of_mem_preimageSkeleton_zero {G : Type*}
    {w : cubicalChainModule (MooreReplacement p) H R}
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) 0)) :
    ∃ (W : ∀ q : cell C 0, cubicalChainModule (Fiber p (zeroCellPoint C q)) G R)
      (t : Finset (cell C 0)), (∀ q ∉ t, W q = 0) ∧
        w = ∑ q ∈ t, cubicalChainModuleLinearMap (G' := H) R
          (fiberVal (p := p) (zeroCellPoint C q : B)) (W q) := by
  rw [cubicalChainModuleSupportedIn_preimageSkeleton_zero] at hw
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hw
  choose W hW using fun q ↦
    (range_cubicalChainModuleLinearMap_fiberVal (G := G) (H := H) (R := R) _).ge (hf q)
  refine ⟨W, f.support, fun q hq ↦ cubicalChainModuleLinearMap_injective (H := H)
    (f := fiberVal (p := p) (zeroCellPoint C q : B)) Fiber.isEmbedding_val.injective ?_, ?_⟩
  · rw [hW, map_zero, ← notMem_support_iff.1 hq]
  · simp only [Finsupp.sum, hW]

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
    (τ : ∀ q : cell C 0, MoorePathBetween B b (zeroCellPoint C q)) (q : cell C 0)
    (x : cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    coefficientPairing (fun q ↦ cubicalChainModuleLinearMap (G' := H) R
        (MoorePathBetween.toMoorePathFrom b _) (pathChainPoint R (τ q)))
        (Fiber.appendFromMap p b) (single q x) =
      cubicalChainModuleLinearMap (G' := H) R (fiberVal (p := p) (zeroCellPoint C q : B))
        (cubicalChainModuleLinearMap (G' := MooreLoopSpace B b) R
          (Fiber.appendHomotopyEquiv (τ q)).toFun x) := by
  rw [coefficientPairing_single, cubicalChainPairing_appendFromMap_pathChainPoint]

/-- **A cycle over the zero-skeleton splits over the zero-cells.** If the pairing of `c` with the
point chains of the paths `τ q` bounds a chain `w` over the zero-skeleton, then `w` is a finite sum
of chains `W q` of the fibres over the zero-cells, on a finite set `s` containing the support of
`c`, and over each zero-cell appending `τ q` to `c q` bounds `W q`. -/
private theorem exists_eq_sum_and_forall_cubicalChainModuleLinearMap_eq
    (τ : ∀ q : cell C 0, MoorePathBetween B b (zeroCellPoint C q))
    {c : cell C 0 →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    {w : cubicalChainModule (MooreReplacement p) H R}
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) 0))
    (hcw : coefficientPairing (fun q ↦ cubicalChainModuleLinearMap (G' := H) R
        (MoorePathBetween.toMoorePathFrom b _) (pathChainPoint R (τ q)))
        (Fiber.appendFromMap p b) c = cubicalChainModuleDifferential (MooreReplacement p) H R w) :
    ∃ (W : ∀ q : cell C 0, cubicalChainModule (Fiber p (zeroCellPoint C q)) (MooreLoopSpace B b) R)
      (s : Finset (cell C 0)), c.support ⊆ s ∧
        w = ∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R
          (fiberVal (p := p) (zeroCellPoint C q : B)) (W q) ∧
        ∀ q ∈ s, cubicalChainModuleLinearMap (G' := MooreLoopSpace B b) R
          (Fiber.appendHomotopyEquiv (τ q)).toFun (c q) =
            cubicalChainModuleDifferential _ _ R (W q) := by
  classical
  obtain ⟨W, t, hWt, rfl⟩ :=
    exists_eq_sum_of_mem_preimageSkeleton_zero (G := MooreLoopSpace B b) hw
  have hws : ∑ q ∈ t, cubicalChainModuleLinearMap (G' := H) R
      (fiberVal (p := p) (zeroCellPoint C q : B)) (W q) =
        ∑ q ∈ t ∪ c.support, cubicalChainModuleLinearMap (G' := H) R
          (fiberVal (p := p) (zeroCellPoint C q : B)) (W q) :=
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
  refine ⟨W, t ∪ c.support, Finset.subset_union_right, hws, fun q hq ↦ ?_⟩
  -- Chains over distinct zero-cells are independent.
  refine sub_eq_zero.1
    (eq_zero_of_sum_cubicalChainModuleLinearMap_fiberVal_eq_zero (H := H)
      (x := fun q ↦ cubicalChainModuleLinearMap (G' := MooreLoopSpace B b) R
        (Fiber.appendHomotopyEquiv (τ q)).toFun (c q) -
          cubicalChainModuleDifferential _ _ R (W q)) ?_ hq)
  simp only [map_sub, Finset.sum_sub_distrib, ← coefficientPairing_pathChainPoint_single, ← hcs,
    ← cubicalChainModuleDifferential_linearMap, ← map_sum, ← hws, hcw, sub_self]

/-- **The coefficients on the zero-cells are quasi-isomorphic to the chains on the Moore-path
replacement over the zero-skeleton.** Choose a Moore path `τ q` from `b` to each zero-cell `q`, and
pair the coefficient `σ_q ∈ C_*(F'_b)` of `q` with the `0`-chain `[τ q]`, read in `C_*(P_b B)`,
along the append map `F'_b × P_b B → E'`. Every relative cycle `(σ, w)` of the resulting map
`(σ_q)_q ↦ ∑_q append_*(σ_q × [τ q])`, with `w` over the zero-skeleton, is a relative boundary
`(d σ', ∑_q append_*(σ'_q × [τ q]) + d w')` with `w'` over the zero-skeleton, modulo the chains
over the stage `-1` of the skeletal filtration, which are zero. -/
theorem exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_zero
    (τ : ∀ q : cell C 0, MoorePathBetween B b (zeroCellPoint C q))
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
  have hbot : cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (-1)) = ⊥ := by
    rw [preimageSkeleton_eq_empty _ (by norm_num), cubicalChainModuleSupportedIn_empty]
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at hcw
  rw [hbot]
  -- Split `w` over the zero-cells, where appending `τ q` is a homotopy equivalence of fibres.
  obtain ⟨W, s, hcs, rfl, heq⟩ := exists_eq_sum_and_forall_cubicalChainModuleLinearMap_eq τ hw hcw
  choose! c' W' hc' hW' using fun q hq ↦
    ContinuousMap.HomotopyEquiv.exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq
      (Fiber.appendHomotopyEquiv (p := p) (τ q)) (by simpa using DFunLike.congr_fun hc q)
      (heq q hq)
  refine ⟨∑ q ∈ s, single q (c' q),
    ∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R
      (fiberVal (p := p) (zeroCellPoint C q : B)) (W' q),
    Submodule.sum_mem _ fun q _ ↦
      cubicalChainModuleLinearMap_fiberVal_mem_preimageSkeleton_zero q _, ?_, ?_⟩
  · refine Finsupp.ext fun q ↦ ?_
    simp only [map_sum, mapRange.linearMap_apply, mapRange_single, Finset.sum_apply',
      single_apply, Finset.sum_ite_eq']
    split_ifs with hq
    · exact hc' q hq
    · exact (notMem_support_iff.1 fun h ↦ hq (hcs h)).symm
  · rw [Submodule.mem_bot, map_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [coefficientPairing_pathChainPoint_single, cubicalChainModuleDifferential_linearMap,
      ← map_add]
    exact sub_eq_zero.2 (congrArg _ (hW' q hq))

end TauCeti
