/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.PositiveCell
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.ReplacementCell
public import TauCeti.AlgebraicTopology.Singular.Cubical.CrossProduct.Relative
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing

/-!
# The fibration comparison over the cells of positive dimension

Let `p : E → B` be a continuous map, `E'` the total space of its Moore-path replacement and `F'_b`
the fibre of `E' → B` over a point `b`, so that the chains `C_*(F'_b)` form the DG local system of
`p` at `b` (`TauCeti.fibrationLocalSystem`). Let `C ⊆ B` be a relative CW complex. Brown's
theorem compares the twisted complex of Brown's model of `C`, with coefficients in `C_*(F'_b)`,
with the chains of `E'`, through the fibration comparison
`TauCeti.BrownModel.fibrationComparison`, `σ ⊗ x ↦ append_*(σ × g(x))`. Both sides are filtered by
the skeleta of `C`, and the comparison is a quasi-isomorphism as soon as it is one on the graded
pieces
(`BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_forall_exists`
in the namespace `TauCeti`). This file proves the cellular statement from which the cases of that
hypothesis in every positive dimension `m + 1` are to be derived, once the graded piece of Brown's
model of index `m + 1` is identified with the coefficient vectors on the `(m + 1)`-cells.

Choose a Moore path from `b` to the centre of each `(m + 1)`-cell `j`, and let `cⱼ` be the cube of
paths that follows it and then the radial segments of the disk of `j`
(`TauCeti.cellSectionPathChain`), the image of the generator of `j` in Brown's model modulo the
lower skeleta. Pairing coefficient vectors `(σⱼ)ⱼ`, with `σⱼ` a chain of `F'_b`, with these chains
along appending paths, `(σⱼ)ⱼ ↦ ∑ⱼ append_*(σⱼ × cⱼ)`, is a quasi-isomorphism onto the quotient of
the chains of `E'` over the `(m + 1)`-skeleton by those over the `m`-skeleton, written as the
relative cycles of the map being relative boundaries (in the namespace
`TauCeti.MooreReplacement`,
`exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_succ`).

The proof goes through the pullback `P` of `E' → B` to the disks of the `(m + 1)`-cells and its
part `∂P` over the boundary spheres, `TauCeti.cellReplacementPullbackPair`. Read in `E'`, the chain
`append_*(σⱼ × cⱼ)` is the push-forward of `append_*(σⱼ × [Iᵐ⁺¹])`, the cross product with the
identity cube pushed forward along appending the radial paths of `j` (`TauCeti.cellAppendSection`).
The relative chains of `(P, ∂P)` map quasi-isomorphically onto the quotient of the two stages of
the skeletal filtration
(`TauCeti.MooreReplacement.exists_add_differential_sub_mem_preimageSkeleton`). Their relative
homology vanishes below degree `m + 1`
(`TauCeti.isZero_cubicalHomology_cellReplacementPullbackPair_of_lt`), and above it is a direct sum
of copies of the homology of `F'_b`, one for each cell, through the chains
`append_*(z × [Iᵐ⁺¹])` (`TauCeti.cellReplacementPullbackHomologyEquiv`). Read on chains, these say
that a cycle of coefficient vectors whose append map bounds modulo `∂P` is itself a boundary, and
that every relative cycle of `(P, ∂P)` is, up to a relative boundary, the append map of a cycle of
coefficient vectors (`TopPair.exists_d_eq_of_sum_sub_d_mem_range`,
`TopPair.exists_sub_sum_sub_d_mem_range`). These combine with the quasi-isomorphism onto the
skeletal quotient by `TauCeti.exists_relative_boundary_of_comp`, as for the based path space, the
inclusion of a point, in `TauCeti.AlgebraicTopology.DGLocalSystem.Path.PositiveCell`, with the
coefficients in the chains of the fibre in place of the chains on the Moore loops.

## Main results

* `exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_succ`
  (in the namespace `TauCeti.MooreReplacement`): the coefficient vectors on the `(m + 1)`-cells
  are quasi-isomorphic to the `(m + 1)`-th quotient
  of the skeletal filtration of the chains on the Moore-path replacement.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (Theorem 7.2.1).
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory Limits Set Topology Topology.RelCWComplex MooreReplacement unitInterval

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {b : B}
  {C D : Set B} [RelCWComplex C D] {R : Type} [CommRing R]

variable (p C) in
/-- The part `∂P` of the pullback of the Moore-path replacement to the disks of the `n`-cells
lying over their boundary spheres. -/
private abbrev cellReplacementSphere (n : ℕ) :
    Set (MooreReplacementPullback p (sigmaCellMap C n)) :=
  ContinuousMap.pullbackFst ⇑(sigmaCellMap C n) ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin n → ℝ)‖ = 1}

section Chains

open Finsupp

variable {m : ℕ} (γ : ∀ j : cell C (m + 1), MoorePathBetween B b (map (m + 1) j 0)) {H : Type*}

/-- The chain `append_*(a × [Iᵐ⁺¹])` of the pullback over the cells, for a chain `a` of the fibre
and an `(m + 1)`-cell `j`: the cross product with the identity cube pushed forward along appending
the radial paths of `j` (`TauCeti.cellAppendSection`). -/
private def cellAppendCube (j : cell C (m + 1)) {q : ℕ}
    (a : NormalizedCubicalChain (Fiber p b) R q) :
    NormalizedCubicalChain (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R (q + (m + 1)) :=
  NormalizedCubicalChain.map R (cellAppendSection p C (m + 1) γ j) (q + (m + 1))
    (NormalizedCubicalChain.crossProduct (Fiber p b) (Fin (m + 1) → I) R q (m + 1) a
      (NormalizedCubicalChain.ofCube _ R (ContinuousMap.id _)))

/-- Appending the radial paths of the `(m + 1)`-cell `j` to the chains of the fibre,
`σ ↦ append_*(σ × [Iᵐ⁺¹])`, with values in the chains of the pullback over the cells. -/
private def cellAppendChain (j : cell C (m + 1)) :
    cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R →ₗ[R]
      cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R :=
  (cubicalChainPairing (MooreLoopSpace B b) H R (cellAppendSection p C (m + 1) γ j)).flip
    (cubicalChainModuleLof (Fin (m + 1) → I) H R (m + 1)
      (NormalizedCubicalChain.ofCube _ R (ContinuousMap.id _)))

/-- Appending the radial paths of the cells to coefficient vectors on the `(m + 1)`-cells. -/
private def cellAppendMap :
    (cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) →ₗ[R]
      cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R :=
  Finsupp.lsum R (cellAppendChain (H := H) γ)

/-- On a finite sum of generators with coefficients of a single dimension `q`, the append map is
the sum of the chains `append_*(aⱼ × [Iᵐ⁺¹])`, in dimension `q + m + 1`. -/
private theorem cellAppendMap_sum_single {q : ℕ} (s : Finset (cell C (m + 1)))
    (a : cell C (m + 1) → NormalizedCubicalChain (Fiber p b) R q) :
    cellAppendMap (H := H) γ
        (∑ j ∈ s, single j (cubicalChainModuleLof _ (MooreLoopSpace B b) R q (a j))) =
      cubicalChainModuleLof _ H R (q + m + 1) (∑ j ∈ s, cellAppendCube γ j (a j)) := by
  simp only [map_sum, cellAppendMap, lsum_single, cellAppendChain, LinearMap.flip_apply,
    cubicalChainPairing_lof_lof]
  -- The two sides differ only in the dimension index: `q + (m + 1)`, the dimension of the cross
  -- product, against `q + m + 1`. The index is a dependent argument of `cubicalChainModuleLof`, so
  -- it cannot be rewritten; both reduce to `Nat.succ (q + m)` by the definition of `Nat.add`, so
  -- the two terms are definitionally equal.
  rfl

/-- Appending the radial paths of a cell over the boundary of the cube lands over the boundary
sphere of the cell. -/
private theorem cellAppendSection_mem_cellReplacementSphere (j : cell C (m + 1)) (x : Fiber p b)
    {d : Fin (m + 1) → I} (hd : d ∈ Cube.boundary (Fin (m + 1))) :
    cellAppendSection p C (m + 1) γ j (x, d) ∈ cellReplacementSphere p C (m + 1) := by
  simpa [cellReplacementSphere, cellCubeMap_apply, norm_cubeHomeomorphClosedBall_eq_one_iff]
    using hd

/-- The graded Leibniz rule for the append map holds modulo the chains over the boundary spheres,
on coefficients of a single degree. -/
private theorem differential_cellAppendMap_sub_mem {i : ℤ}
    {y : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hy : ∀ j, y j ∈ cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R i) :
    cubicalChainModuleDifferential _ H R (cellAppendMap γ y) -
        cellAppendMap γ (mapRange.linearMap
          (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) y) ∈
      cubicalChainModuleSupportedIn H R (cellReplacementSphere p C (m + 1)) := by
  rw [cellAppendMap, lsum_apply, lsum_apply, mapRange.linearMap_apply,
    sum_mapRange_index (fun _ ↦ map_zero _), map_finsuppSum, ← Finsupp.sum_sub, Finsupp.sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [cellAppendChain, LinearMap.flip_apply, LinearMap.flip_apply,
    cubicalChainModuleDifferential_cubicalChainPairing _ (hy j), add_sub_cancel_left,
    Units.smul_def]
  exact zsmul_mem (cubicalChainPairing_mem_cubicalChainModuleSupportedIn
    (fun x _ hd ↦ cellAppendSection_mem_cellReplacementSphere γ j x hd) _
    (by
      rw [cubicalChainModuleDifferential_lof_succ]
      exact cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn
        (NormalizedCubicalChain.boundary_ofCube_id_mem_supportedIn R m))) _

/-- The append map raises the cohomological degree of the coefficients by the dimension of the
cells. -/
private theorem cellAppendMap_mem {i : ℤ}
    {y : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hy : ∀ j, y j ∈
      cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R (i + (m + 1 : ℕ))) :
    cellAppendMap (H := H) γ y ∈
      cubicalChainModuleGrading (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R i := by
  rw [cellAppendMap, lsum_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun j _ ↦ ?_
  have h := cubicalChainPairing_mem (cellAppendSection p C (m + 1) γ j) (hy j)
    (cubicalChainModuleLof_mem (G := H) (NormalizedCubicalChain.ofCube _ R
      (ContinuousMap.id (Fin (m + 1) → I))))
  rwa [add_neg_cancel_right] at h

/-- Read in the total space of the Moore-path replacement, the append map is the pairing of the
coefficients with the chains of the cells in the based path space, along appending paths to the
points of the fibre. -/
private theorem cubicalChainModuleLinearMap_pullbackSnd_cellAppendMap
    (y : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    cubicalChainModuleLinearMap R
        (ContinuousMap.pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p))
        (cellAppendMap (H := H) γ y) =
      coefficientPairing (cellSectionPathChain (H := H) (R := R) γ)
        (Fiber.appendFromMap p b) y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | single j c =>
    have hc : NormalizedCubicalChain.ofCube _ R (cellSectionCube C (m + 1) γ j) =
        NormalizedCubicalChain.map R (cellSectionCube C (m + 1) γ j) (m + 1)
          (NormalizedCubicalChain.ofCube _ R (ContinuousMap.id _)) := by
      rw [NormalizedCubicalChain.map_ofCube, ContinuousMap.comp_id]
    rw [cellAppendMap, lsum_single, coefficientPairing_single, cellAppendChain,
      LinearMap.flip_apply, cubicalChainModuleLinearMap_cubicalChainPairing,
      cellSectionPathChain_def, hc, ← cubicalChainModuleLinearMap_lof,
      ← LinearMap.comp_apply (cubicalChainModuleLinearMap R _),
      ← cubicalChainModuleLinearMap_comp, cubicalChainPairing_cubicalChainModuleLinearMap_right]
    refine congrArg (fun f ↦ cubicalChainPairing _ H R f c _) (ContinuousMap.ext fun z ↦ ?_)
    simp only [ContinuousMap.coe_comp, Function.comp_apply, ContinuousMap.coe_pullbackSnd,
      snd_cellAppendSection, ContinuousMap.prodMap_apply, ContinuousMap.coe_id,
      Fiber.appendFromMap_apply, Prod.map_fst, Prod.map_snd, id_eq]
    congr 1
    refine MoorePathFrom.ext ?_
    rw [MoorePathFrom.toMoorePath_mk, MoorePathPullback.toMoorePathFrom_toMoorePath,
      path_cellSectionCube, cellCubeMap_apply]

end Chains

section Model

open Finsupp

variable [T2Space B] {m : ℕ} (γ : ∀ j : cell C (m + 1), MoorePathBetween B b (map (m + 1) j 0))
  {H : Type*}

omit [T2Space B] in
/-- The end point of a point of the pullback over the disks of the cells is the image of its
parameter. -/
private theorem endpoint_pullbackSnd (z : MooreReplacementPullback p (sigmaCellMap C (m + 1))) :
    endpoint p (ContinuousMap.pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p) z) =
      sigmaCellMap C (m + 1)
        (ContinuousMap.pullbackFst ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p) z) := by
  rw [ContinuousMap.coe_pullbackSnd, ContinuousMap.coe_pullbackFst]
  exact z.property.symm

/-- The chains of the pullback over the disks of the `(m + 1)`-cells lie over the
`(m + 1)`-skeleton. -/
private theorem cubicalChainModuleLinearMap_pullbackSnd_mem_succ
    (x : cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R) :
    cubicalChainModuleLinearMap R
        (ContinuousMap.pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)) x ∈
      cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)) := by
  refine cubicalChainModuleLinearMap_mem_cubicalChainModuleSupportedIn (S := univ)
    (fun z _ ↦ ?_) (by simp)
  rw [mem_preimageSkeleton_iff, endpoint_pullbackSnd,
    show ((((m + 1 : ℕ) : ℤ) + 1).toNat : ℕ∞) = ((m + 1 + 1 : ℕ) : ℕ∞) by norm_cast,
    sigmaCellMap_apply]
  exact map_mem_skeletonLT_succ _ (mem_closedBall_zero_iff.1
    (ContinuousMap.pullbackFst ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p) z).2.property)

/-- The chains of the pullback over the boundary spheres of the `(m + 1)`-cells lie over the
`m`-skeleton. -/
private theorem cubicalChainModuleLinearMap_pullbackSnd_mem_of_mem
    {x : cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R}
    (hx : x ∈ cubicalChainModuleSupportedIn H R (cellReplacementSphere p C (m + 1))) :
    cubicalChainModuleLinearMap R
        (ContinuousMap.pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)) x ∈
      cubicalChainModuleSupportedIn H R
        (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1)) := by
  refine cubicalChainModuleLinearMap_mem_cubicalChainModuleSupportedIn (fun z hz ↦ ?_) hx
  rw [mem_preimageSkeleton_iff, endpoint_pullbackSnd, sub_add_cancel, Int.toNat_natCast,
    sigmaCellMap_apply]
  exact cellFrontier_subset_skeletonLT (m + 1) _ ⟨_, mem_sphere_zero_iff_norm.2 hz, rfl⟩

omit [T2Space B] in
/-- **Injectivity on coefficient vectors.** If appending the radial paths of the cells to a cycle
`y` of coefficient vectors on the `(m + 1)`-cells gives a relative boundary of the pullback over
the cells, then `y` is a boundary. -/
private theorem exists_mapRange_eq_of_cellAppendMap_sub_differential_mem {i : ℤ}
    {y : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hy : ∀ j, y j ∈
      cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R (i + (m + 1 : ℕ)))
    (hdy : mapRange.linearMap
      (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) y = 0)
    {u : cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R}
    (hu : u ∈ cubicalChainModuleGrading _ H R (i - 1))
    (hyu : cellAppendMap γ y - cubicalChainModuleDifferential _ H R u ∈
      cubicalChainModuleSupportedIn H R (cellReplacementSphere p C (m + 1))) :
    ∃ y' : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R,
      (∀ j, y' j ∈
        cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R (i - 1 + (m + 1 : ℕ))) ∧
        mapRange.linearMap
          (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) y' = y := by
  classical
  rcases lt_or_ge 0 (i + (m + 1 : ℕ)) with hi | hi
  · refine ⟨0, fun _ ↦ zero_mem _, Finsupp.ext fun j ↦ ?_⟩
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply,
      eq_zero_of_mem_cubicalChainModuleGrading (hy j) hi]
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = -(i + (m + 1 : ℕ)) :=
    ⟨(-(i + (m + 1 : ℕ))).toNat, Int.toNat_of_nonneg (by omega)⟩
  choose a ha using fun j ↦ exists_cubicalChainModuleLof_eq (hy j) q hq
  have hy' : y = ∑ j ∈ y.support,
      single j (cubicalChainModuleLof _ (MooreLoopSpace B b) R q (a j)) := by
    simp_rw [ha]
    exact (Finsupp.sum_single y).symm
  have hcyc (j : cell C (m + 1)) :
      ((normalizedCubicalChainComplex R).obj (_root_.TopCat.of (Fiber p b))).d q
        (q - 1) (a j) = 0 := by
    rw [normalizedCubicalChainComplex_d_eq_zero_iff,
      ← cubicalChainModuleEquiv_lof (G := MooreLoopSpace B b),
      ← cubicalChainModuleEquiv_differential,
      LinearEquiv.map_eq_zero_iff, ha]
    simpa using DFunLike.congr_fun hdy j
  obtain ⟨u, rfl⟩ := exists_cubicalChainModuleLof_eq hu (q + m + 1 + 1) (by push_cast; omega)
  rw [hy', cellAppendMap_sum_single, cubicalChainModuleDifferential_lof_succ, ← map_sub,
    cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff] at hyu
  have hc (j : cell C (m + 1)) (hj : j ∈ y.support) :
      ∃ c : NormalizedCubicalChain (Fiber p b) R (q + 1),
        NormalizedCubicalChain.boundary _ R q c = a j := by
    obtain ⟨c, hc⟩ := TopPair.exists_d_eq_of_sum_sub_d_mem_range
      (cellReplacementPullbackHomologyEquiv p γ R q) (fun j ↦ cellAppendCube γ j)
      (isCubicalRepresentative_cellReplacementPullbackHomologyEquiv p γ R q) y.support a hcyc u
      ((TopPair.sub_d_mem_range_ofSubset_map_f_iff _ u).2 hyu) j hj
    exact ⟨c, (normalizedCubicalChainComplex_obj_d_apply _ q c).symm.trans hc⟩
  choose! c hc using hc
  refine ⟨∑ j ∈ y.support, single j (cubicalChainModuleLof _ (MooreLoopSpace B b) R (q + 1) (c j)),
    fun j ↦ ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply]
    refine sum_mem fun k _ ↦ ?_
    rw [single_apply]
    split_ifs
    · convert cubicalChainModuleLof_mem (G := MooreLoopSpace B b) (c k) using 2
      push_cast
      omega
    · exact zero_mem _
  · conv_rhs => rw [hy']
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mapRange.linearMap_apply, mapRange_single, cubicalChainModuleDifferential_lof_succ,
      hc j hj]

omit [T2Space B] in
/-- **Surjectivity onto the relative cycles of the pullback over the cells.** Every relative cycle
of the pullback over the `(m + 1)`-cells is, up to a relative boundary, the append map of a cycle
of coefficient vectors on the cells. -/
private theorem exists_sub_cellAppendMap_sub_differential_mem {i : ℤ}
    {r : cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R}
    (hr : r ∈ cubicalChainModuleGrading _ H R i)
    (hdr : cubicalChainModuleDifferential _ H R r ∈
      cubicalChainModuleSupportedIn H R (cellReplacementSphere p C (m + 1))) :
    ∃ (z : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
      (v : cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R),
      mapRange.linearMap
          (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) z = 0 ∧
        r - cellAppendMap γ z - cubicalChainModuleDifferential _ H R v ∈
          cubicalChainModuleSupportedIn H R (cellReplacementSphere p C (m + 1)) := by
  classical
  rcases lt_or_ge 0 i with hi | hi
  · refine ⟨0, 0, map_zero _, ?_⟩
    rw [eq_zero_of_mem_cubicalChainModuleGrading hr hi, map_zero, map_zero, sub_zero, sub_zero]
    exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -i := ⟨(-i).toNat, Int.toNat_of_nonneg (by omega)⟩
  rcases lt_or_ge n (m + 1) with hnm | hnm
  · obtain ⟨r, rfl⟩ := exists_cubicalChainModuleLof_eq hr n hn
    -- Below the cell dimension the relative homology vanishes, so `r` is a relative boundary.
    obtain ⟨v, hv⟩ : ∃ v : NormalizedCubicalChain
        (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R (n + 1), _ :=
      TopPair.exists_d_sub_mem_range_of_isZero
        (isZero_cubicalHomology_cellReplacementPullbackPair_of_lt p R hnm) r (by
          rcases n with _ | n
          · rw [HomologicalComplex.shape _ 0 (0 - 1) (by simp)]
            exact zero_mem _
          · rw [cubicalChainModuleDifferential_lof_succ,
              cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff] at hdr
            rw [Nat.add_sub_cancel]
            exact (TopPair.d_mem_range_ofSubset_map_f_iff r).2 hdr)
    refine ⟨0, cubicalChainModuleLof _ H R (n + 1) v, map_zero _, ?_⟩
    rw [map_zero, sub_zero, cubicalChainModuleDifferential_lof_succ, ← map_sub]
    exact cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn
      ((TopPair.sub_d_mem_range_ofSubset_map_f_iff r v).1 hv)
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + (m + 1) := ⟨n - (m + 1), by omega⟩
    obtain ⟨r, rfl⟩ := exists_cubicalChainModuleLof_eq hr (q + m + 1) (by push_cast; omega)
    rw [cubicalChainModuleDifferential_lof_succ,
      cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff] at hdr
    -- Above it, `r` is `∑ⱼ append_*(aⱼ × [Iᵐ⁺¹])` up to a relative boundary.
    obtain ⟨s, a, ha, v, hv⟩ : ∃ (s : Finset (cell C (m + 1)))
        (a : cell C (m + 1) → NormalizedCubicalChain (Fiber p b) R q), _ ∧
        ∃ v : NormalizedCubicalChain (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R
          (q + (m + 1) + 1), _ :=
      TopPair.exists_sub_sum_sub_d_mem_range (cellReplacementPullbackHomologyEquiv p γ R q)
        (fun j ↦ cellAppendCube γ j)
        (isCubicalRepresentative_cellReplacementPullbackHomologyEquiv p γ R q) r
        ((TopPair.d_mem_range_ofSubset_map_f_iff (n := q + m) r).2 hdr)
    refine ⟨∑ j ∈ s, single j (cubicalChainModuleLof _ (MooreLoopSpace B b) R q (a j)),
      cubicalChainModuleLof _ H R (q + m + 1 + 1) v, ?_, ?_⟩
    · rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h := (normalizedCubicalChainComplex_d_eq_zero_iff (a j)).1 (ha j)
      rw [← cubicalChainModuleEquiv_lof (G := MooreLoopSpace B b),
        ← cubicalChainModuleEquiv_differential, LinearEquiv.map_eq_zero_iff] at h
      rw [mapRange.linearMap_apply, mapRange_single, h, single_zero]
    · rw [cellAppendMap_sum_single, cubicalChainModuleDifferential_lof_succ, ← map_sub,
        ← map_sub]
      exact cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn
        ((TopPair.sub_d_mem_range_ofSubset_map_f_iff _ v).1 hv)

namespace MooreReplacement

/-- **The coefficient vectors on the `(m + 1)`-cells are quasi-isomorphic to the `(m + 1)`-th
quotient of the skeletal filtration of the chains on the Moore-path replacement.** Let `p : E → B`
be continuous, `C ⊆ B` a relative CW complex, and choose a Moore path from `b` to the centre of
each `(m + 1)`-cell. Pairing coefficient vectors `(σⱼ)ⱼ` on the `(m + 1)`-cells, with values in
the chains of the fibre `F'_b` of the Moore-path replacement `E' → B` of `p`, with the chains `cⱼ`
of the radial paths to the points of the disks of the cells (`TauCeti.cellSectionPathChain`)
along appending paths, `(σⱼ)ⱼ ↦ ∑ⱼ append_*(σⱼ × cⱼ)`, is a quasi-isomorphism onto the quotient of
the chains of `E'` over the `(m + 1)`-skeleton by those over the `m`-skeleton: every relative cycle
`(y, w)`, with `w` over the `(m + 1)`-skeleton, is a relative boundary
`(d y', ∑ⱼ append_*(y'ⱼ × cⱼ) + d w')` with `w'` over the `(m + 1)`-skeleton, modulo the chains
over the `m`-skeleton.

This is the cellular statement from which the case of index `m + 1` of the hypothesis `hgr` of
`BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_forall_exists`
(in the namespace `TauCeti`), for Brown's model with coefficients in the DG local system of `p`, is
to be derived, once the graded piece of index `m + 1` of that model is identified with the
coefficient vectors on the `(m + 1)`-cells. For the inclusion of a point it is
`exists_mapRange_eq_and_linearCombination_add_differential_sub_mem_pathFromChainSkeleton_succ`. -/
theorem exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_succ
    (y : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
    (w : cubicalChainModule (MooreReplacement p) H R)
    (hy : mapRange.linearMap
      (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) y = 0)
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)))
    (hyw : coefficientPairing (cellSectionPathChain (H := H) (R := R) γ)
          (Fiber.appendFromMap p b) y - cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
      cubicalChainModuleSupportedIn H R
        (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1))) :
    ∃ (y' : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
      (w' : cubicalChainModule (MooreReplacement p) H R),
      w' ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)) ∧
        mapRange.linearMap
          (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) y' = y ∧
          coefficientPairing (cellSectionPathChain (H := H) (R := R) γ)
              (Fiber.appendFromMap p b) y' +
            cubicalChainModuleDifferential (MooreReplacement p) H R w' - w ∈
            cubicalChainModuleSupportedIn H R
              (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1)) :=
  exists_relative_boundary_of_comp
    (𝒢 := rowFiniteTotalGrading (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R)
      fun _ : cell C (m + 1) ↦ ((m + 1 : ℕ) : ℤ))
    (𝒦 := cubicalChainModuleGrading (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R)
    (𝒩 := cubicalChainModuleGrading (MooreReplacement p) H R) (Ψ := cellAppendMap γ)
    (π := cubicalChainModuleLinearMap R
      (ContinuousMap.pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)))
    (Z := cubicalChainModuleSupportedIn H R (cellReplacementSphere p C (m + 1)))
    (LinearMap.isHomogeneous_def.mpr fun _ _ hy ↦ (mem_rowFiniteTotalGrading_iff _ _).2 fun j ↦ by
      rw [mapRange.linearMap_apply, mapRange_apply, add_right_comm]
      exact (cubicalChainModuleDifferential_isHomogeneous _ _ R).map_mem
        ((mem_rowFiniteTotalGrading_iff _ _).1 hy j))
    (cubicalChainModuleDifferential_isHomogeneous _ H R)
    (cubicalChainModuleDifferential_isHomogeneous _ H R)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hy ↦ by
      rw [add_zero]
      exact cellAppendMap_mem γ ((mem_rowFiniteTotalGrading_iff _ _).1 hy))
    (cubicalChainModuleLinearMap_isHomogeneous _)
    (cubicalChainModuleLinearMap_pullbackSnd_cellAppendMap γ)
    (cubicalChainModuleDifferential_linearMap _)
    (isHomogeneous_cubicalChainModuleSupportedIn _) (isHomogeneous_cubicalChainModuleSupportedIn _)
    (isHomogeneous_cubicalChainModuleSupportedIn _) cubicalChainModuleLinearMap_pullbackSnd_mem_succ
    (fun _ ↦ cubicalChainModuleLinearMap_pullbackSnd_mem_of_mem)
    (fun _ _ hy ↦ differential_cellAppendMap_sub_mem γ ((mem_rowFiniteTotalGrading_iff _ _).1 hy))
    (fun _ hx _ hw hxw ↦
      MooreReplacement.exists_add_differential_sub_mem_preimageSkeleton (n := m + 1) hx hw hxw)
    (fun _ _ hy hdy _ hu hyu ↦ by
      obtain ⟨y', hy', rfl⟩ := exists_mapRange_eq_of_cellAppendMap_sub_differential_mem γ
        ((mem_rowFiniteTotalGrading_iff _ _).1 hy) hdy hu hyu
      exact ⟨y', (mem_rowFiniteTotalGrading_iff _ _).2 hy', rfl⟩)
    (fun _ _ hr hdr ↦ exists_sub_cellAppendMap_sub_differential_mem γ hr hdr) hy hw hyw

end MooreReplacement

end Model

end TauCeti
