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
import TauCeti.Algebra.Homology.ComplexShape.Basic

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
in the namespace `TauCeti`). This file proves it on the graded piece of every positive dimension
`m + 1`.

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
coefficient vectors. The argument is the one for the based path space, the inclusion of a point,
in `TauCeti.AlgebraicTopology.DGLocalSystem.Path.PositiveCell`, with the coefficients in the
chains of the fibre in place of the chains on the Moore loops.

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

section Homology

variable {m : ℕ} (γ : ∀ j : cell C (m + 1), MoorePathBetween B b (map (m + 1) j 0))

/-- **Relative boundaries of the pullback over the cells, on chains.** -/
private theorem sub_d_mem_range_cellReplacementPullbackPair_map_f_iff {n : ℕ}
    (x : ((normalizedCubicalChainComplex R).obj (cellReplacementPullbackPair p C (m + 1)).fst).X n)
    (v : ((normalizedCubicalChainComplex R).obj
      (cellReplacementPullbackPair p C (m + 1)).fst).X (n + 1)) :
    x - ((normalizedCubicalChainComplex R).obj (cellReplacementPullbackPair p C (m + 1)).fst).d
        (n + 1) n v ∈ LinearMap.range (((normalizedCubicalChainComplex R).map
          (cellReplacementPullbackPair p C (m + 1)).map).f n).hom ↔
      normalizedCubicalChainComplexXEquiv _ n x - NormalizedCubicalChain.boundary _ R n
          (normalizedCubicalChainComplexXEquiv _ (n + 1) v) ∈
        NormalizedCubicalChain.supportedIn R (cellReplacementSphere p C (m + 1)) n := by
  rw [TopPair.mem_range_normalizedCubicalChainComplex_map_f_iff, TopPair.range_ofSubset_map,
    map_sub, normalizedCubicalChainComplexXEquiv_d_apply]
  exact Iff.rfl

/-- **Relative cycles of the pullback over the cells, on chains.** -/
private theorem d_mem_range_cellReplacementPullbackPair_map_f_iff {n : ℕ}
    (u : ((normalizedCubicalChainComplex R).obj
      (cellReplacementPullbackPair p C (m + 1)).fst).X (n + 1)) :
    ((normalizedCubicalChainComplex R).obj (cellReplacementPullbackPair p C (m + 1)).fst).d
        (n + 1) n u ∈ LinearMap.range (((normalizedCubicalChainComplex R).map
          (cellReplacementPullbackPair p C (m + 1)).map).f n).hom ↔
      NormalizedCubicalChain.boundary _ R n (normalizedCubicalChainComplexXEquiv _ (n + 1) u) ∈
        NormalizedCubicalChain.supportedIn R (cellReplacementSphere p C (m + 1)) n := by
  rw [TopPair.mem_range_normalizedCubicalChainComplex_map_f_iff, TopPair.range_ofSubset_map,
    normalizedCubicalChainComplexXEquiv_d_apply]
  exact Iff.rfl

/-- The chain `append_*(a × [Iᵐ⁺¹])` of the pullback over the cells, for a chain `a` of the fibre
and an `(m + 1)`-cell `j`: the cross product with the identity cube pushed forward along appending
the radial paths of `j` (`TauCeti.cellAppendSection`). -/
private def cellAppendCube (j : cell C (m + 1)) {q : ℕ}
    (a : NormalizedCubicalChain (Fiber p b) R q) :
    NormalizedCubicalChain (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R (q + (m + 1)) :=
  NormalizedCubicalChain.map R (cellAppendSection p C (m + 1) γ j) (q + (m + 1))
    (NormalizedCubicalChain.crossProduct (Fiber p b) (Fin (m + 1) → I) R q (m + 1) a
      (NormalizedCubicalChain.ofCube _ R (ContinuousMap.id _)))

/-- **Injectivity of `TauCeti.cellReplacementPullbackHomologyEquiv` on chains.** If
`∑ⱼ append_*(aⱼ × [Iᵐ⁺¹])` is a relative boundary of the pullback over the `(m + 1)`-cells, for
`q`-cycles `aⱼ` of the fibre, then every `aⱼ` is a boundary. -/
private theorem exists_boundary_eq_of_sum_cellAppendCube_sub_boundary_mem {q : ℕ}
    (s : Finset (cell C (m + 1))) (a : cell C (m + 1) → NormalizedCubicalChain (Fiber p b) R q)
    (ha : ∀ j, ((normalizedCubicalChainComplex R).obj (_root_.TopCat.of (Fiber p b))).d q
      (q - 1) (a j) = 0)
    (u : NormalizedCubicalChain (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R
      (q + (m + 1) + 1))
    (hu : ∑ j ∈ s, cellAppendCube γ j (a j) -
        NormalizedCubicalChain.boundary _ R (q + (m + 1)) u ∈
      NormalizedCubicalChain.supportedIn R (cellReplacementSphere p C (m + 1)) (q + (m + 1))) :
    ∀ j ∈ s, ∃ a' : NormalizedCubicalChain (Fiber p b) R (q + 1),
      NormalizedCubicalChain.boundary _ R q a' = a j := by
  classical
  intro j hj
  set K := (normalizedCubicalChainComplex R).obj (_root_.TopCat.of (Fiber p b))
  let z (j : cell C (m + 1)) : K.cycles q :=
    K.moduleCatCyclesMk (a j) (q - 1) (ChainComplex.next_nat q) (ha j)
  have hz (j : cell C (m + 1)) : K.iCycles q (z j) = a j := K.iCycles_moduleCatCyclesMk _ _ _ _ _
  have hrep := TopPair.IsCubicalRepresentative.sum (s := s) fun j _ ↦ by
    have h := isCubicalRepresentative_cellReplacementPullbackHomologyEquiv p γ R q j (z j)
    rwa [normalizedCubicalChainComplexXEquiv_apply, hz] at h
  have h0 := hrep.eq_zero_iff.2
    ⟨u, (sub_d_mem_range_cellReplacementPullbackPair_map_f_iff _ u).2 hu⟩
  rw [← map_sum, LinearEquiv.map_eq_zero_iff] at h0
  have hj0 : K.homologyπ q (z j) = 0 := by
    simpa [DirectSum.lof_eq_of, DirectSum.of_apply, hj] using congrArg (fun x ↦ x j) h0
  obtain ⟨a', ha'⟩ := (K.moduleCat_homologyπ_eq_zero_iff (m := q + 1) (by simp) (z j)).1 hj0
  refine ⟨a', ?_⟩
  have := congrArg (K.iCycles q) ha'
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, hz] at this
  exact (normalizedCubicalChainComplex_obj_d_apply _ q a').symm.trans this

/-- **Surjectivity of `TauCeti.cellReplacementPullbackHomologyEquiv` on chains.** Every relative
cycle of dimension `q + m + 1` of the pullback over the `(m + 1)`-cells is, up to a relative
boundary, `∑ⱼ append_*(aⱼ × [Iᵐ⁺¹])` for `q`-cycles `aⱼ` of the fibre. -/
private theorem exists_sub_sum_cellAppendCube_sub_boundary_mem {q : ℕ}
    (u : NormalizedCubicalChain (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R
      (q + (m + 1)))
    (hu : NormalizedCubicalChain.boundary _ R (q + m) u ∈
      NormalizedCubicalChain.supportedIn R (cellReplacementSphere p C (m + 1)) (q + m)) :
    ∃ (s : Finset (cell C (m + 1))) (a : cell C (m + 1) → NormalizedCubicalChain (Fiber p b) R q),
      (∀ j, ((normalizedCubicalChainComplex R).obj (_root_.TopCat.of (Fiber p b))).d q
        (q - 1) (a j) = 0) ∧
      ∃ v : NormalizedCubicalChain (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R
          (q + (m + 1) + 1),
        u - ∑ j ∈ s, cellAppendCube γ j (a j) -
          NormalizedCubicalChain.boundary _ R (q + (m + 1)) v ∈
        NormalizedCubicalChain.supportedIn R (cellReplacementSphere p C (m + 1)) (q + (m + 1)) := by
  classical
  set K := (normalizedCubicalChainComplex R).obj (_root_.TopCat.of (Fiber p b))
  obtain ⟨μ, hμ⟩ := TopPair.exists_isCubicalRepresentative_of_d_mem
    (P := cellReplacementPullbackPair p C (m + 1)) (n := q + m + 1) u (by
      rw [Nat.add_sub_cancel]
      exact (d_mem_range_cellReplacementPullbackPair_map_f_iff u).2 hu)
  set ν := (cellReplacementPullbackHomologyEquiv p γ R q).symm μ
  choose z hz using fun j ↦ K.moduleCat_homologyπ_surjective q (ν j)
  have hrep := TopPair.IsCubicalRepresentative.sum (s := ν.support) fun j _ ↦
    isCubicalRepresentative_cellReplacementPullbackHomologyEquiv p γ R q j (z j)
  have hsum : ∑ j ∈ ν.support, cellReplacementPullbackHomologyEquiv p γ R q
      (DirectSum.lof R _ _ j (K.homologyπ q (z j))) = μ := by
    rw [← map_sum, ← (cellReplacementPullbackHomologyEquiv p γ R q).apply_symm_apply μ]
    congr 1
    simp_rw [hz, DirectSum.lof_eq_of]
    exact DirectSum.sum_support_of ν
  rw [hsum] at hrep
  obtain ⟨v, hv⟩ := (hμ.sub hrep).eq_zero_iff.1 (sub_self μ)
  refine ⟨ν.support, fun j ↦ normalizedCubicalChainComplexXEquiv _ q (K.iCycles q (z j)),
    fun j ↦ K.moduleCat_d_iCycles_apply q _ (z j), v, ?_⟩
  exact (sub_d_mem_range_cellReplacementPullbackPair_map_f_iff _ v).1 hv

/-- **Relative cycles below the cell dimension bound.** A relative cycle of dimension `p < m + 1`
of the pullback over the `(m + 1)`-cells is a relative boundary. -/
private theorem exists_sub_boundary_mem_of_lt {n : ℕ} (hn : n < m + 1)
    (u : NormalizedCubicalChain (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R n)
    (hu : ((normalizedCubicalChainComplex R).obj (cellReplacementPullbackPair p C (m + 1)).fst).d
        n (n - 1) u ∈
      LinearMap.range (((normalizedCubicalChainComplex R).map
        (cellReplacementPullbackPair p C (m + 1)).map).f (n - 1)).hom) :
    ∃ v : NormalizedCubicalChain (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R (n + 1),
      u - NormalizedCubicalChain.boundary _ R n v ∈
        NormalizedCubicalChain.supportedIn R (cellReplacementSphere p C (m + 1)) n := by
  obtain ⟨v, hv⟩ := TopPair.exists_d_sub_mem_range_of_isZero
    (isZero_cubicalHomology_cellReplacementPullbackPair_of_lt p R hn) u hu
  exact ⟨v, (sub_d_mem_range_cellReplacementPullbackPair_map_f_iff u v).1 hv⟩

end Homology

section Chains

open Finsupp

variable {m : ℕ} (γ : ∀ j : cell C (m + 1), MoorePathBetween B b (map (m + 1) j 0)) {H : Type*}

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
/-- The pairing of coefficient vectors on the `(m + 1)`-cells with the chains of the cells is
homogeneous of degree zero for the total grading. -/
private theorem isHomogeneous_coefficientPairing_cellSectionPathChain :
    LinearMap.IsHomogeneous
      (coefficientPairing (cellSectionPathChain (H := H) (R := R) γ) (Fiber.appendFromMap p b))
      (rowFiniteTotalGrading (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R)
        fun _ : cell C (m + 1) ↦ ((m + 1 : ℕ) : ℤ))
      (cubicalChainModuleGrading (MooreReplacement p) H R) 0 :=
  LinearMap.isHomogeneous_def.mpr fun i y hy ↦ by
    rw [← cubicalChainModuleLinearMap_pullbackSnd_cellAppendMap, add_zero]
    exact cubicalChainModuleLinearMap_mem _
      (cellAppendMap_mem γ ((mem_rowFiniteTotalGrading_iff _ _).1 hy))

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
  choose! c hc using
    exists_boundary_eq_of_sum_cellAppendCube_sub_boundary_mem γ y.support a hcyc u hyu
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
    obtain ⟨v, hv⟩ := exists_sub_boundary_mem_of_lt hnm r (by
      rcases n with _ | n
      · rw [HomologicalComplex.shape _ 0 (0 - 1) (by simp)]
        exact zero_mem _
      · rw [cubicalChainModuleDifferential_lof_succ,
          cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff] at hdr
        rw [Nat.add_sub_cancel]
        exact (d_mem_range_cellReplacementPullbackPair_map_f_iff r).2 hdr)
    refine ⟨0, cubicalChainModuleLof _ H R (n + 1) v, map_zero _, ?_⟩
    rw [map_zero, sub_zero, cubicalChainModuleDifferential_lof_succ, ← map_sub]
    exact cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn hv
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + (m + 1) := ⟨n - (m + 1), by omega⟩
    obtain ⟨r, rfl⟩ := exists_cubicalChainModuleLof_eq hr (q + m + 1) (by push_cast; omega)
    rw [cubicalChainModuleDifferential_lof_succ,
      cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff] at hdr
    obtain ⟨s, a, ha, v, hv⟩ := exists_sub_sum_cellAppendCube_sub_boundary_mem γ r hdr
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
      exact cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn hv

/-- For a relative cycle `(y, w)` of a single degree `i`, the quasi-isomorphism from the relative
chains of the pullback over the cells onto the quotient of the skeletal filtration
(`TauCeti.MooreReplacement.exists_add_differential_sub_mem_preimageSkeleton`) gives a chain `u₀`
of the pullback, of degree `i - 1`, bounding the append map of `y` modulo the boundary spheres,
and a chain `v₀` over the `(m + 1)`-skeleton with `π u₀ + d v₀ ≡ w` modulo the `m`-skeleton. -/
private theorem exists_differential_sub_mem_of_homogeneous {i : ℤ}
    {y : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hy : ∀ j, y j ∈
      cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R (i + (m + 1 : ℕ)))
    (hdy : mapRange.linearMap
      (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) y = 0)
    {w : cubicalChainModule (MooreReplacement p) H R}
    (hwi : w ∈ cubicalChainModuleGrading _ H R (i - 1))
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)))
    (hyw : coefficientPairing (cellSectionPathChain (H := H) (R := R) γ)
          (Fiber.appendFromMap p b) y - cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
      cubicalChainModuleSupportedIn H R
        (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1))) :
    ∃ u₀ ∈ cubicalChainModuleGrading (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R
        (i - 1),
      ∃ v₀ ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)),
        cellAppendMap γ y - cubicalChainModuleDifferential _ H R u₀ ∈
          cubicalChainModuleSupportedIn H R (cellReplacementSphere p C (m + 1)) ∧
        cubicalChainModuleLinearMap R
            (ContinuousMap.pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)) u₀ +
            cubicalChainModuleDifferential _ H R v₀ - w ∈
          cubicalChainModuleSupportedIn H R
            (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1)) := by
  classical
  have hx := differential_cellAppendMap_sub_mem (H := H) γ hy
  rw [hdy, map_zero, sub_zero] at hx
  obtain ⟨u, v, hv, hu, huv⟩ := MooreReplacement.exists_add_differential_sub_mem_preimageSkeleton
    (n := m + 1) hx hw (by rwa [cubicalChainModuleLinearMap_pullbackSnd_cellAppendMap])
  have hΦy : cellAppendMap (H := H) γ y ∈ cubicalChainModuleGrading _ H R i :=
    cellAppendMap_mem γ hy
  have hπu : (DirectSum.decompose (cubicalChainModuleGrading _ H R)
      (cubicalChainModuleLinearMap R
        (ContinuousMap.pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)) u) (i - 1) :
        cubicalChainModule (MooreReplacement p) H R) =
      cubicalChainModuleLinearMap R
        (ContinuousMap.pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p))
        (DirectSum.decompose (cubicalChainModuleGrading _ H R) u (i - 1) :
          cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R) := by
    rw [(cubicalChainModuleLinearMap_isHomogeneous _).map_decompose, add_zero]
  -- Keep the components of `u` and `v` of the degrees of `y` and `w`.
  refine ⟨_, SetLike.coe_mem (DirectSum.decompose (cubicalChainModuleGrading _ H R) u (i - 1)),
    _, isHomogeneous_cubicalChainModuleSupportedIn _ (i - 1 - 1) hv, ?_, ?_⟩
  · have h := neg_mem (isHomogeneous_cubicalChainModuleSupportedIn _ i hu)
    rwa [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
      DirectSum.decompose_of_mem_same _ hΦy, decompose_cubicalChainModuleDifferential, neg_sub] at h
  · have h := isHomogeneous_cubicalChainModuleSupportedIn _ (i - 1) huv
    rwa [DirectSum.decompose_sub, DirectSum.decompose_add, DirectSum.sub_apply,
      DirectSum.add_apply, AddSubgroupClass.coe_sub, AddMemClass.coe_add,
      DirectSum.decompose_of_mem_same _ hwi, hπu, decompose_cubicalChainModuleDifferential] at h

/-- The quasi-isomorphism of
`exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_succ`,
for a relative cycle `(y, w)` of a single degree. -/
private theorem exists_mapRange_eq_and_add_sub_mem_of_homogeneous {i : ℤ}
    {y : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hy : ∀ j, y j ∈
      cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R (i + (m + 1 : ℕ)))
    (hdy : mapRange.linearMap
      (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) y = 0)
    {w : cubicalChainModule (MooreReplacement p) H R}
    (hwi : w ∈ cubicalChainModuleGrading _ H R (i - 1))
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
              (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1)) := by
  obtain ⟨u₀, hu₀i, v₀, hv₀, hu₀, huv₀⟩ :=
    exists_differential_sub_mem_of_homogeneous γ hy hdy hwi hw hyw
  -- `y` is a boundary `d y'`, and `u₀ - Φ y'` is a relative cycle.
  obtain ⟨y', hy'i, hy'⟩ :=
    exists_mapRange_eq_of_cellAppendMap_sub_differential_mem γ hy hdy hu₀i hu₀
  have hr : cubicalChainModuleDifferential _ H R (u₀ - cellAppendMap γ y') ∈
      cubicalChainModuleSupportedIn H R (cellReplacementSphere p C (m + 1)) := by
    have h := add_mem (differential_cellAppendMap_sub_mem (H := H) γ hy'i) hu₀
    rw [hy'] at h
    convert neg_mem h using 1
    rw [map_sub]
    abel
  -- That relative cycle is the append map of a cycle `z`, up to a relative boundary `d u''`.
  obtain ⟨z, u'', hz, hzu⟩ := exists_sub_cellAppendMap_sub_differential_mem γ
    (sub_mem hu₀i (cellAppendMap_mem γ (i := i - 1) hy'i)) hr
  refine ⟨y' + z, cubicalChainModuleLinearMap R
      (ContinuousMap.pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)) u'' + v₀,
    add_mem (cubicalChainModuleLinearMap_pullbackSnd_mem_succ _) hv₀,
    by rw [map_add, hy', hz, add_zero], ?_⟩
  have key : coefficientPairing (cellSectionPathChain (H := H) (R := R) γ)
        (Fiber.appendFromMap p b) (y' + z) + cubicalChainModuleDifferential (MooreReplacement p) H R
          (cubicalChainModuleLinearMap R
            (ContinuousMap.pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)) u'' + v₀) - w =
      (cubicalChainModuleLinearMap R
          (ContinuousMap.pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)) u₀ +
        cubicalChainModuleDifferential _ H R v₀ - w) -
      cubicalChainModuleLinearMap R
        (ContinuousMap.pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p))
        (u₀ - cellAppendMap γ y' - cellAppendMap γ z -
          cubicalChainModuleDifferential _ H R u'') := by
    rw [map_add, map_add, cubicalChainModuleDifferential_linearMap,
      ← cubicalChainModuleLinearMap_pullbackSnd_cellAppendMap,
      ← cubicalChainModuleLinearMap_pullbackSnd_cellAppendMap]
    simp only [map_sub]
    abel
  rw [key]
  exact sub_mem huv₀ (cubicalChainModuleLinearMap_pullbackSnd_mem_of_mem hzu)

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

This is the graded piece of index `m + 1` of the comparison between the twisted complex of Brown's
model, with coefficients in the DG local system of `p`, and the chains of `E'`, the hypothesis of
`BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_forall_exists`
(in the namespace `TauCeti`). For the inclusion of a point it is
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
              (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1)) := by
  -- Split the relative cycle into homogeneous pieces, and treat each one.
  obtain ⟨y', w', hw', hy', hyw'⟩ := exists_relative_boundary_of_forall_homogeneous
    (𝒢 := rowFiniteTotalGrading (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R)
      fun _ : cell C (m + 1) ↦ ((m + 1 : ℕ) : ℤ))
    (Φ := coefficientPairing (cellSectionPathChain (H := H) (R := R) γ) (Fiber.appendFromMap p b))
    (A := ⊥)
    (S := cubicalChainModuleSupportedIn H R
      (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1)))
    (T := cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)))
    (dM := mapRange.linearMap (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R))
    (dN := cubicalChainModuleDifferential (MooreReplacement p) H R)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hy ↦ (mem_rowFiniteTotalGrading_iff _ _).2 fun j ↦ by
      rw [mapRange.linearMap_apply, mapRange_apply, add_right_comm]
      exact (cubicalChainModuleDifferential_isHomogeneous _ _ R).map_mem
        ((mem_rowFiniteTotalGrading_iff _ _).1 hy j))
    (cubicalChainModuleDifferential_isHomogeneous _ H R)
    (isHomogeneous_coefficientPairing_cellSectionPathChain γ)
    (fun _ _ hx ↦ by
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx, DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero])
    (isHomogeneous_cubicalChainModuleSupportedIn _)
    (isHomogeneous_cubicalChainModuleSupportedIn _)
    (fun i y hy w hw hdy hwT hyw ↦ by
      obtain ⟨y', w', hw', hy', hyw'⟩ := exists_mapRange_eq_and_add_sub_mem_of_homogeneous γ
        ((mem_rowFiniteTotalGrading_iff _ _).1 hy) ((Submodule.mem_bot R).1 hdy) hw hwT hyw
      exact ⟨y', w', hw', (Submodule.mem_bot R).2 (sub_eq_zero.2 hy'), hyw'⟩)
    ((Submodule.mem_bot R).2 hy) hw hyw
  exact ⟨y', w', hw', sub_eq_zero.1 ((Submodule.mem_bot R).1 hy'), hyw'⟩

end MooreReplacement

end Model

end TauCeti
