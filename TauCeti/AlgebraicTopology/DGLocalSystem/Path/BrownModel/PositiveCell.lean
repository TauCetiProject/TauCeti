/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.PositiveCell
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.ReplacementCell
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing
import TauCeti.Algebra.Homology.ComplexShape.Basic

/-!
# The chains on the Moore-path replacement over the cells of positive dimension

Let `p : E → B` be a continuous map, `E'` the total space of its Moore-path replacement, `F'_b` its
fibre over `b`, and `C ⊆ B` a relative CW complex. The chains on `E'` are filtered by the chains
supported over the preimages of the skeleta of `C` under the end point map `E' → B`; the spectral
sequence of this filtration is the Serre spectral sequence of `E' → B`. This file computes its
`(m + 1)`-th graded piece in terms of the chains on `F'_b`, one copy for each `(m + 1)`-cell.

Choose a Moore path from `b` to the centre of each `(m + 1)`-cell `j`. Followed by the images of
the radial segments of the disk of `j`, it gives an `(m + 1)`-cube `cⱼ` of Moore paths from `b`
(`TauCeti.cellSectionPathChain`), which is the image of the generator of `j` in Brown's model of
the chains on the based path space, modulo the lower skeleta. Pair the coefficient `σ_j` of `j`,
a chain of `F'_b`, with `cⱼ` along the append map `F'_b × P_b B → E'`, `((e, γ), δ) ↦ (e, γ ⋆ δ)`.
The resulting map

`(σ_j)_j ↦ ∑_j append_*(σ_j × cⱼ)`

from the coefficient vectors on the `(m + 1)`-cells to the chains on `E'` over the
`(m + 1)`-skeleton is a quasi-isomorphism onto the quotient by the chains over the `m`-skeleton
(`exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_succ`, in
the namespace `TauCeti`), written on chains: every relative cycle is a relative boundary.

The proof goes through the pullback `P` of `E' → B` to the disks of the cells and its part `∂P`
over the boundary spheres. Appending the radial paths of the cells to coefficients, paired with the
identity cube, gives chains of `P` that represent the computation
`TauCeti.cellReplacementPullbackHomologyEquiv` of `H_*(P, ∂P)` as a direct sum of copies of
`H_*(F'_b)`, and the relative chains of `(P, ∂P)` map quasi-isomorphically onto the quotient of the
two stages of the filtration
(`TauCeti.MooreReplacement.exists_add_differential_sub_mem_preimageSkeleton`). For the based path
fibration this is the computation behind Brown's semi-free model, in
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.PositiveCell`, and the arguments run in parallel.

## Main results

* `exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_succ`: the
  coefficient vectors on the `(m + 1)`-cells are quasi-isomorphic to the `(m + 1)`-th quotient of
  the skeletal filtration of the chains on `E'`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (Theorem 7.2.1).
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex ContinuousMap
open scoped unitInterval

namespace TauCeti

open MooreReplacement

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {b : B}
  {C D : Set B} [RelCWComplex C D] {R : Type} [CommRing R]

section Homology

variable {m : ℕ} (γ : ∀ j : cell C (m + 1), MoorePathBetween B b (map (m + 1) j 0))

/-- **Relative boundaries of the pullback over the cells, on chains.** For chains `x` and `v` of
the pullback `P` of the Moore-path replacement over the `(m + 1)`-cells, `x - d v` lies in the
image of the chains of its part `∂P` over the boundary spheres if and only if `x - ∂v` is supported
over the spheres. -/
private theorem sub_d_mem_range_cellReplacementPullbackPair_map_f_iff {n : ℕ}
    (x : ((normalizedCubicalChainComplex R).obj (cellReplacementPullbackPair p C (m + 1)).fst).X n)
    (v : ((normalizedCubicalChainComplex R).obj
      (cellReplacementPullbackPair p C (m + 1)).fst).X (n + 1)) :
    x - ((normalizedCubicalChainComplex R).obj (cellReplacementPullbackPair p C (m + 1)).fst).d
        (n + 1) n v ∈ LinearMap.range (((normalizedCubicalChainComplex R).map
          (cellReplacementPullbackPair p C (m + 1)).map).f n).hom ↔
      normalizedCubicalChainComplexXEquiv _ n x - NormalizedCubicalChain.boundary _ R n
          (normalizedCubicalChainComplexXEquiv _ (n + 1) v) ∈
        NormalizedCubicalChain.supportedIn R (pullbackFst ⇑(sigmaCellMap C (m + 1))
          ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1}) n := by
  rw [TopPair.mem_range_normalizedCubicalChainComplex_map_f_iff, TopPair.range_ofSubset_map,
    map_sub, normalizedCubicalChainComplexXEquiv_d_apply]
  exact Iff.rfl

/-- **Relative cycles of the pullback over the cells, on chains.** The boundary of a chain `u` of
the pullback `P` over the `(m + 1)`-cells lies in the image of the chains of its part `∂P` over
the boundary spheres if and only if `∂u` is supported over the spheres. -/
private theorem d_mem_range_cellReplacementPullbackPair_map_f_iff {n : ℕ}
    (u : ((normalizedCubicalChainComplex R).obj
      (cellReplacementPullbackPair p C (m + 1)).fst).X (n + 1)) :
    ((normalizedCubicalChainComplex R).obj (cellReplacementPullbackPair p C (m + 1)).fst).d
        (n + 1) n u ∈ LinearMap.range (((normalizedCubicalChainComplex R).map
          (cellReplacementPullbackPair p C (m + 1)).map).f n).hom ↔
      NormalizedCubicalChain.boundary _ R n (normalizedCubicalChainComplexXEquiv _ (n + 1) u) ∈
        NormalizedCubicalChain.supportedIn R (pullbackFst ⇑(sigmaCellMap C (m + 1))
          ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1}) n := by
  rw [TopPair.mem_range_normalizedCubicalChainComplex_map_f_iff, TopPair.range_ofSubset_map,
    normalizedCubicalChainComplexXEquiv_d_apply]
  exact Iff.rfl

/-- **Injectivity of `TauCeti.cellReplacementPullbackHomologyEquiv` on chains.** If
`∑ⱼ append_*(aⱼ × [Iᵐ⁺¹])ⱼ` is a relative boundary of the pullback over the `(m + 1)`-cells, for
`q`-cycles `aⱼ` of the fibre `F'_b`, then every `aⱼ` is a boundary. -/
private theorem exists_boundary_eq_of_sum_map_crossProduct_sub_boundary_mem {q : ℕ}
    (s : Finset (cell C (m + 1))) (a : cell C (m + 1) → NormalizedCubicalChain (Fiber p b) R q)
    (ha : ∀ j, ((normalizedCubicalChainComplex R).obj (_root_.TopCat.of (Fiber p b))).d q
      (q - 1) (a j) = 0)
    (u : NormalizedCubicalChain (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R
      (q + (m + 1) + 1))
    (hu : ∑ j ∈ s, NormalizedCubicalChain.map R (cellAppendSection p C (m + 1) γ j) (q + (m + 1))
          (NormalizedCubicalChain.crossProduct (Fiber p b) (Fin (m + 1) → I) R q (m + 1) (a j)
            (NormalizedCubicalChain.ofCube _ R (ContinuousMap.id _))) -
        NormalizedCubicalChain.boundary _ R (q + (m + 1)) u ∈
      NormalizedCubicalChain.supportedIn R (pullbackFst ⇑(sigmaCellMap C (m + 1))
        ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1}) (q + (m + 1))) :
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
boundary, `∑ⱼ append_*(aⱼ × [Iᵐ⁺¹])ⱼ` for `q`-cycles `aⱼ` of the fibre `F'_b`. -/
private theorem exists_sub_sum_map_crossProduct_sub_boundary_mem {q : ℕ}
    (u : NormalizedCubicalChain (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R
      (q + (m + 1)))
    (hu : NormalizedCubicalChain.boundary _ R (q + m) u ∈
      NormalizedCubicalChain.supportedIn R (pullbackFst ⇑(sigmaCellMap C (m + 1))
        ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1}) (q + m)) :
    ∃ (s : Finset (cell C (m + 1))) (a : cell C (m + 1) → NormalizedCubicalChain (Fiber p b) R q),
      (∀ j, ((normalizedCubicalChainComplex R).obj (_root_.TopCat.of (Fiber p b))).d q
        (q - 1) (a j) = 0) ∧
      ∃ v : NormalizedCubicalChain (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R
          (q + (m + 1) + 1),
        u - ∑ j ∈ s, NormalizedCubicalChain.map R (cellAppendSection p C (m + 1) γ j)
            (q + (m + 1)) (NormalizedCubicalChain.crossProduct (Fiber p b) (Fin (m + 1) → I) R q
              (m + 1) (a j) (NormalizedCubicalChain.ofCube _ R (ContinuousMap.id _))) -
          NormalizedCubicalChain.boundary _ R (q + (m + 1)) v ∈
        NormalizedCubicalChain.supportedIn R (pullbackFst ⇑(sigmaCellMap C (m + 1))
          ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1}) (q + (m + 1)) := by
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

/-- **Relative cycles below the cell dimension bound.** A relative cycle of dimension `n < m + 1`
of the pullback over the `(m + 1)`-cells is a relative boundary. -/
private theorem exists_sub_boundary_mem_of_lt {n : ℕ} (hn : n < m + 1)
    (u : NormalizedCubicalChain (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R n)
    (hu : ((normalizedCubicalChainComplex R).obj (cellReplacementPullbackPair p C (m + 1)).fst).d n
        (n - 1) u ∈
      LinearMap.range (((normalizedCubicalChainComplex R).map
        (cellReplacementPullbackPair p C (m + 1)).map).f (n - 1)).hom) :
    ∃ v : NormalizedCubicalChain (MooreReplacementPullback p (sigmaCellMap C (m + 1))) R (n + 1),
      u - NormalizedCubicalChain.boundary _ R n v ∈
        NormalizedCubicalChain.supportedIn R (pullbackFst ⇑(sigmaCellMap C (m + 1))
          ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1}) n := by
  obtain ⟨v, hv⟩ := TopPair.exists_d_sub_mem_range_of_isZero
    (isZero_cubicalHomology_cellReplacementPullbackPair_of_lt p R hn) u hu
  exact ⟨v, (sub_d_mem_range_cellReplacementPullbackPair_map_f_iff u v).1 hv⟩

end Homology

section Chains

open Finsupp

variable {m : ℕ} (γ : ∀ j : cell C (m + 1), MoorePathBetween B b (map (m + 1) j 0))
  {H : Type*}

/-- Appending the radial paths of the `(m + 1)`-cells to coefficient chains of the fibre: the
coefficient `σ` at the cell `j` goes to `append_*(σ × [Iᵐ⁺¹])ⱼ`, the push-forward along
`TauCeti.cellAppendSection` of the cross product of `σ` with the identity cube, a chain of the
pullback of the Moore-path replacement to the disks of the cells. -/
private def cellAppendHom :
    (cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) →ₗ[R]
      cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R :=
  Finsupp.lsum R fun j ↦ (cubicalChainPairing (MooreLoopSpace B b) H R
    (cellAppendSection p C (m + 1) γ j)).flip
      (cubicalChainModuleLof (Fin (m + 1) → I) H R (m + 1)
        (NormalizedCubicalChain.ofCube _ R (ContinuousMap.id _)))

private theorem cellAppendHom_single (j : cell C (m + 1))
    (c : cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    cellAppendHom (H := H) γ (single j c) =
      cubicalChainPairing (MooreLoopSpace B b) H R (cellAppendSection p C (m + 1) γ j) c
        (cubicalChainModuleLof (Fin (m + 1) → I) H R (m + 1)
          (NormalizedCubicalChain.ofCube _ R (ContinuousMap.id _))) := by
  simp [cellAppendHom]

/-- On a finite sum of coefficients of a single dimension `q`, appending the radial paths is the
sum of the chains `append_*(aⱼ × [Iᵐ⁺¹])ⱼ` of dimension `q + m + 1`. -/
private theorem cellAppendHom_sum_single {q : ℕ} (s : Finset (cell C (m + 1)))
    (a : cell C (m + 1) → NormalizedCubicalChain (Fiber p b) R q) :
    cellAppendHom (H := H) γ
        (∑ j ∈ s, single j (cubicalChainModuleLof (Fiber p b) (MooreLoopSpace B b) R q (a j))) =
      cubicalChainModuleLof (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R (q + m + 1)
        (∑ j ∈ s, NormalizedCubicalChain.map R (cellAppendSection p C (m + 1) γ j) (q + (m + 1))
          (NormalizedCubicalChain.crossProduct (Fiber p b) (Fin (m + 1) → I) R q (m + 1) (a j)
            (NormalizedCubicalChain.ofCube _ R (ContinuousMap.id _)))) := by
  simp only [map_sum, cellAppendHom_single, cubicalChainPairing_lof_lof]
  -- The two sides differ only in the dimension index: `q + (m + 1)`, the dimension of the cross
  -- product, against `q + m + 1`. Both reduce to `Nat.succ (q + m)` by the definition of
  -- `Nat.add`, so the two terms are definitionally equal.
  rfl

/-- The boundary of the identity cube lies over the boundary of the cube. -/
private theorem cubicalChainModuleDifferential_lof_ofCube_id_mem :
    cubicalChainModuleDifferential (Fin (m + 1) → I) H R
        (cubicalChainModuleLof (Fin (m + 1) → I) H R (m + 1)
          (NormalizedCubicalChain.ofCube _ R (ContinuousMap.id _))) ∈
      cubicalChainModuleSupportedIn H R (Cube.boundary (Fin (m + 1))) := by
  rw [cubicalChainModuleDifferential_lof_succ, NormalizedCubicalChain.boundary_ofCube, map_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [map_smul, map_sub]
  refine Submodule.smul_mem _ _ (sub_mem ?_ ?_) <;>
  · refine cubicalChainModuleLof_ofCube_mem_cubicalChainModuleSupportedIn ?_
    rintro _ ⟨d, rfl⟩
    exact ⟨i, by simp⟩

/-- Appending the radial paths of a cell to the points of the fibre over the boundary of the cube
lands over the boundary sphere of the cell. -/
private theorem cellAppendSection_mem_sphere (j : cell C (m + 1)) (x : Fiber p b)
    {d : Fin (m + 1) → I} (hd : d ∈ Cube.boundary (Fin (m + 1))) :
    cellAppendSection p C (m + 1) γ j (x, d) ∈ pullbackFst ⇑(sigmaCellMap C (m + 1))
      ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1} := by
  simpa [cellCubeMap_apply, norm_cubeHomeomorphClosedBall_eq_one_iff] using hd

/-- The graded Leibniz rule for appending the radial paths holds modulo the chains over the
boundary spheres, which contain the pairings with the boundary of the identity cube. -/
private theorem differential_cellAppendHom_sub_mem
    (c : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    cubicalChainModuleDifferential _ H R (cellAppendHom γ c) -
        cellAppendHom γ (mapRange.linearMap
          (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) c) ∈
      cubicalChainModuleSupportedIn H R (pullbackFst ⇑(sigmaCellMap C (m + 1))
        ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1}) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact add_mem hc hc'
  | single j c =>
    induction c using DirectSum.Decomposition.inductionOn
      (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R) with
    | zero => simp
    | add c c' hc hc' =>
      rw [single_add, map_add, map_add, map_add, map_add, add_sub_add_comm]
      exact add_mem hc hc'
    | homogeneous c =>
      rw [mapRange.linearMap_apply, mapRange_single, cellAppendHom_single, cellAppendHom_single,
        cubicalChainModuleDifferential_cubicalChainPairing _ c.property, add_sub_cancel_left,
        Units.smul_def]
      exact zsmul_mem (cubicalChainPairing_mem_cubicalChainModuleSupportedIn
        (fun x _ hd ↦ cellAppendSection_mem_sphere γ j x hd) _
        cubicalChainModuleDifferential_lof_ofCube_id_mem) _

/-- Read in the total space of the replacement, appending the radial paths of the cells is the
pairing of the coefficients with the chains `TauCeti.cellSectionPathChain` of the cells along the
append map `F'_b × P_b B → E'`. -/
private theorem cubicalChainModuleLinearMap_pullbackSnd_cellAppendHom
    (c : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    cubicalChainModuleLinearMap R (pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p))
        (cellAppendHom (H := H) γ c) =
      coefficientPairing (cellSectionPathChain (H := H) (R := R) γ) (Fiber.appendFromMap p b)
        c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | single j c =>
    have hc : NormalizedCubicalChain.ofCube _ R (cellSectionCube C (m + 1) γ j) =
        NormalizedCubicalChain.map R (cellSectionCube C (m + 1) γ j) (m + 1)
          (NormalizedCubicalChain.ofCube _ R (ContinuousMap.id _)) := by
      rw [NormalizedCubicalChain.map_ofCube, ContinuousMap.comp_id]
    rw [cellAppendHom_single, coefficientPairing_single,
      cubicalChainModuleLinearMap_cubicalChainPairing, cellSectionPathChain_def, hc,
      ← cubicalChainModuleLinearMap_lof (G := H), cubicalChainModuleLinearMap_linearMap,
      cubicalChainPairing_cubicalChainModuleLinearMap_right]
    -- Both maps append the radial path of `j` at a point of the cube to a point of the fibre.
    have hmap : (pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)).comp
        (cellAppendSection p C (m + 1) γ j) = (Fiber.appendFromMap p b).comp
          ((ContinuousMap.id _).prodMap
            (MoorePathPullback.toMoorePathFrom.comp (cellSectionCube C (m + 1) γ j))) :=
      ContinuousMap.ext fun z ↦ by
        simp only [ContinuousMap.comp_apply, coe_pullbackSnd, snd_cellAppendSection,
          ContinuousMap.prodMap_apply, Fiber.appendFromMap_apply]
        exact congrArg _ (MoorePathFrom.ext (by simp))
    rw [hmap]

/-- The chains of the pullback over the disks of the `(m + 1)`-cells lie over the
`(m + 1)`-skeleton in the total space of the replacement. -/
private theorem cubicalChainModuleLinearMap_pullbackSnd_mem_succ [T2Space B]
    (x : cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R) :
    cubicalChainModuleLinearMap R (pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)) x ∈
      cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)) := by
  refine cubicalChainModuleLinearMap_mem_cubicalChainModuleSupportedIn (S := univ)
    (fun z _ ↦ ?_) (by simp)
  rw [mem_preimageSkeleton_iff, coe_pullbackSnd, Function.Pullback.snd, ← z.property,
    show ((((m + 1 : ℕ) : ℤ) + 1).toNat : ℕ∞) = ((m + 1 + 1 : ℕ) : ℕ∞) by norm_cast,
    sigmaCellMap_apply]
  exact map_mem_skeletonLT_succ z.fst.1 (mem_closedBall_zero_iff.1 z.fst.2.property)

/-- The chains of the pullback over the boundary spheres of the `(m + 1)`-cells lie over the
`m`-skeleton in the total space of the replacement. -/
private theorem cubicalChainModuleLinearMap_pullbackSnd_mem_of_mem [T2Space B]
    {x : cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R}
    (hx : x ∈ cubicalChainModuleSupportedIn H R (pullbackFst ⇑(sigmaCellMap C (m + 1))
        ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1})) :
    cubicalChainModuleLinearMap R (pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)) x ∈
      cubicalChainModuleSupportedIn H R
        (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1)) := by
  refine cubicalChainModuleLinearMap_mem_cubicalChainModuleSupportedIn (fun z hz ↦ ?_) hx
  rw [mem_preimage, coe_pullbackFst] at hz
  rw [mem_preimageSkeleton_iff, coe_pullbackSnd, Function.Pullback.snd, ← z.property,
    sub_add_cancel, Int.toNat_natCast, sigmaCellMap_apply]
  exact cellFrontier_subset_skeletonLT (m + 1) z.fst.1 ⟨_, mem_sphere_zero_iff_norm.2 hz, rfl⟩

/-- Appending the radial paths to coefficients of degree `i + m + 1` gives chains of degree `i`. -/
private theorem cellAppendHom_mem_cubicalChainModuleGrading {i : ℤ}
    {c : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hc : ∀ j, c j ∈ cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R
      (i + (m + 1 : ℕ))) :
    cellAppendHom (H := H) γ c ∈
      cubicalChainModuleGrading (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R i := by
  rw [cellAppendHom, Finsupp.lsum_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun j _ ↦ ?_
  have h := cubicalChainPairing_mem (cellAppendSection p C (m + 1) γ j) (hc j)
    (cubicalChainModuleLof_mem (G := H) (NormalizedCubicalChain.ofCube (Fin (m + 1) → I) R
      (ContinuousMap.id _)))
  rwa [add_neg_cancel_right] at h

/-- **Injectivity on the coefficient vectors.** If appending the radial paths of the cells to a
cycle `c` of coefficients gives a relative boundary of the pullback over the cells, then `c` is a
boundary. -/
private theorem exists_mapRange_eq_of_cellAppendHom_sub_differential_mem {i : ℤ}
    {c : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hc : ∀ j, c j ∈ cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R
      (i + (m + 1 : ℕ)))
    (hdc : mapRange.linearMap
      (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) c = 0)
    {u : cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R}
    (hu : u ∈ cubicalChainModuleGrading _ H R (i - 1))
    (hcu : cellAppendHom γ c - cubicalChainModuleDifferential _ H R u ∈
      cubicalChainModuleSupportedIn H R (pullbackFst ⇑(sigmaCellMap C (m + 1))
        ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1})) :
    ∃ c' : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R,
      (∀ j, c' j ∈ cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R
        (i - 1 + (m + 1 : ℕ))) ∧
        mapRange.linearMap
          (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) c' = c := by
  classical
  rcases lt_or_ge 0 (i + (m + 1 : ℕ)) with hi | hi
  · refine ⟨0, fun _ ↦ zero_mem _, Finsupp.ext fun j ↦ ?_⟩
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply,
      eq_zero_of_mem_cubicalChainModuleGrading (hc j) hi]
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = -(i + (m + 1 : ℕ)) :=
    ⟨(-(i + (m + 1 : ℕ))).toNat, Int.toNat_of_nonneg (by omega)⟩
  choose a ha using fun j ↦ exists_cubicalChainModuleLof_eq (hc j) q hq
  have hc' : c = ∑ j ∈ c.support,
      single j (cubicalChainModuleLof (Fiber p b) (MooreLoopSpace B b) R q (a j)) := by
    simp_rw [ha]
    exact (Finsupp.sum_single c).symm
  have hcyc (j : cell C (m + 1)) :
      ((normalizedCubicalChainComplex R).obj (_root_.TopCat.of (Fiber p b))).d q
        (q - 1) (a j) = 0 := by
    rw [normalizedCubicalChainComplex_d_eq_zero_iff, ← cubicalChainModuleEquiv_lof
      (G := MooreLoopSpace B b), ← cubicalChainModuleEquiv_differential,
      LinearEquiv.map_eq_zero_iff, ha]
    simpa using DFunLike.congr_fun hdc j
  obtain ⟨u, rfl⟩ := exists_cubicalChainModuleLof_eq hu (q + m + 1 + 1) (by push_cast; omega)
  rw [hc', cellAppendHom_sum_single, cubicalChainModuleDifferential_lof_succ, ← map_sub,
    cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff] at hcu
  choose! c'' hc'' using
    exists_boundary_eq_of_sum_map_crossProduct_sub_boundary_mem γ c.support a hcyc u hcu
  refine ⟨∑ j ∈ c.support,
    single j (cubicalChainModuleLof (Fiber p b) (MooreLoopSpace B b) R (q + 1) (c'' j)),
    fun j ↦ ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply]
    refine sum_mem fun k _ ↦ ?_
    rw [single_apply]
    split_ifs
    · convert cubicalChainModuleLof_mem (G := MooreLoopSpace B b) (c'' k) using 2
      push_cast
      omega
    · exact zero_mem _
  · conv_rhs => rw [hc']
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mapRange.linearMap_apply, mapRange_single, cubicalChainModuleDifferential_lof_succ,
      hc'' j hj]

/-- **Surjectivity onto the relative cycles of the pullback over the cells.** Every relative cycle
of the pullback over the `(m + 1)`-cells is, up to a relative boundary, obtained by appending the
radial paths of the cells to a cycle of coefficients. -/
private theorem exists_sub_cellAppendHom_sub_differential_mem {i : ℤ}
    {r : cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R}
    (hr : r ∈ cubicalChainModuleGrading _ H R i)
    (hdr : cubicalChainModuleDifferential _ H R r ∈ cubicalChainModuleSupportedIn H R
      (pullbackFst ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p) ⁻¹'
        {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1})) :
    ∃ (z : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
      (v : cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R),
      mapRange.linearMap (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) z =
          0 ∧
        r - cellAppendHom γ z - cubicalChainModuleDifferential _ H R v ∈
          cubicalChainModuleSupportedIn H R (pullbackFst ⇑(sigmaCellMap C (m + 1))
        ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1}) := by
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
    obtain ⟨s, a, ha, v, hv⟩ := exists_sub_sum_map_crossProduct_sub_boundary_mem γ r hdr
    refine ⟨∑ j ∈ s, single j (cubicalChainModuleLof _ (MooreLoopSpace B b) R q (a j)),
      cubicalChainModuleLof _ H R (q + m + 1 + 1) v, ?_, ?_⟩
    · rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := (normalizedCubicalChainComplex_d_eq_zero_iff (a j)).1 (ha j)
      rw [← cubicalChainModuleEquiv_lof (G := MooreLoopSpace B b),
        ← cubicalChainModuleEquiv_differential, LinearEquiv.map_eq_zero_iff] at hj
      rw [mapRange.linearMap_apply, mapRange_single, hj, single_zero]
    · rw [cellAppendHom_sum_single, cubicalChainModuleDifferential_lof_succ, ← map_sub,
        ← map_sub]
      exact cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn hv

end Chains

section Model

open Finsupp

variable [T2Space B] {m : ℕ} (γ : ∀ j : cell C (m + 1), MoorePathBetween B b (map (m + 1) j 0))
  {H : Type*}

/-- For a relative cycle `(c, w)` of a single degree `i`, the quasi-isomorphism from the relative
chains of the pullback over the cells onto the quotient of the skeletal filtration
(`TauCeti.MooreReplacement.exists_add_differential_sub_mem_preimageSkeleton`) gives a chain `u₀`
of the pullback, of degree `i - 1`, bounding the appended chain of `c` modulo the boundary
spheres, and a chain `v₀` over the `(m + 1)`-skeleton with `π u₀ + d v₀ ≡ w` modulo the
`m`-skeleton. -/
private theorem exists_differential_sub_mem_of_homogeneous {i : ℤ}
    {c : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hc : ∀ j, c j ∈ cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R
      (i + (m + 1 : ℕ)))
    (hdc : mapRange.linearMap
      (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) c = 0)
    {w : cubicalChainModule (MooreReplacement p) H R}
    (hwi : w ∈ cubicalChainModuleGrading _ H R (i - 1))
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)))
    (hcw : coefficientPairing (cellSectionPathChain (H := H) (R := R) γ)
        (Fiber.appendFromMap p b) c - cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
      cubicalChainModuleSupportedIn H R
        (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1))) :
    ∃ u₀ ∈ cubicalChainModuleGrading (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R
        (i - 1),
      ∃ v₀ ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)),
        cellAppendHom γ c - cubicalChainModuleDifferential _ H R u₀ ∈
          cubicalChainModuleSupportedIn H R (pullbackFst ⇑(sigmaCellMap C (m + 1))
        ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1}) ∧
        cubicalChainModuleLinearMap R (pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)) u₀ +
            cubicalChainModuleDifferential _ H R v₀ - w ∈
          cubicalChainModuleSupportedIn H R
            (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1)) := by
  classical
  have hx := differential_cellAppendHom_sub_mem (H := H) γ c
  rw [hdc, map_zero, sub_zero] at hx
  obtain ⟨u, v, hv, hu, huv⟩ := MooreReplacement.exists_add_differential_sub_mem_preimageSkeleton
    (n := m + 1) hx hw (by rwa [cubicalChainModuleLinearMap_pullbackSnd_cellAppendHom])
  have hΦc := cellAppendHom_mem_cubicalChainModuleGrading (H := H) γ hc
  have hπu : (DirectSum.decompose (cubicalChainModuleGrading _ H R)
      (cubicalChainModuleLinearMap R (pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)) u)
        (i - 1) : cubicalChainModule (MooreReplacement p) H R) =
      cubicalChainModuleLinearMap R (pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p))
        (DirectSum.decompose (cubicalChainModuleGrading _ H R) u (i - 1) :
          cubicalChainModule (MooreReplacementPullback p (sigmaCellMap C (m + 1))) H R) := by
    rw [(cubicalChainModuleLinearMap_isHomogeneous _).map_decompose, add_zero]
  -- Keep the components of `u` and `v` of the degrees of `c` and `w`.
  refine ⟨_, SetLike.coe_mem (DirectSum.decompose (cubicalChainModuleGrading _ H R) u (i - 1)),
    _, isHomogeneous_cubicalChainModuleSupportedIn _ (i - 1 - 1) hv, ?_, ?_⟩
  · have h := neg_mem (isHomogeneous_cubicalChainModuleSupportedIn _ i hu)
    rwa [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
      DirectSum.decompose_of_mem_same _ hΦc, decompose_cubicalChainModuleDifferential, neg_sub] at h
  · have h := isHomogeneous_cubicalChainModuleSupportedIn _ (i - 1) huv
    rwa [DirectSum.decompose_sub, DirectSum.decompose_add, DirectSum.sub_apply,
      DirectSum.add_apply, AddSubgroupClass.coe_sub, AddMemClass.coe_add,
      DirectSum.decompose_of_mem_same _ hwi, hπu, decompose_cubicalChainModuleDifferential] at h

/-- The quasi-isomorphism of
`exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_succ`, for a
relative cycle `(c, w)` of a single degree. -/
private theorem exists_mapRange_eq_and_add_sub_mem_of_homogeneous {i : ℤ}
    {c : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hc : ∀ j, c j ∈ cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R
      (i + (m + 1 : ℕ)))
    (hdc : mapRange.linearMap
      (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) c = 0)
    {w : cubicalChainModule (MooreReplacement p) H R}
    (hwi : w ∈ cubicalChainModuleGrading _ H R (i - 1))
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)))
    (hcw : coefficientPairing (cellSectionPathChain (H := H) (R := R) γ)
        (Fiber.appendFromMap p b) c - cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
      cubicalChainModuleSupportedIn H R
        (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1))) :
    ∃ (c' : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
      (w' : cubicalChainModule (MooreReplacement p) H R),
      w' ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)) ∧
        mapRange.linearMap
          (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) c' = c ∧
          coefficientPairing (cellSectionPathChain (H := H) (R := R) γ)
              (Fiber.appendFromMap p b) c' +
            cubicalChainModuleDifferential (MooreReplacement p) H R w' - w ∈
          cubicalChainModuleSupportedIn H R
            (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1)) := by
  obtain ⟨u₀, hu₀i, v₀, hv₀, hu₀, huv₀⟩ :=
    exists_differential_sub_mem_of_homogeneous γ hc hdc hwi hw hcw
  -- `c` is a boundary `d c'`, and `u₀ - Φ c'` is a relative cycle.
  obtain ⟨c', hc'i, hc'⟩ :=
    exists_mapRange_eq_of_cellAppendHom_sub_differential_mem γ hc hdc hu₀i hu₀
  have hr : cubicalChainModuleDifferential _ H R (u₀ - cellAppendHom γ c') ∈
      cubicalChainModuleSupportedIn H R (pullbackFst ⇑(sigmaCellMap C (m + 1))
        ⇑(endpoint p) ⁻¹' {q | ‖(q.2 : Fin (m + 1) → ℝ)‖ = 1}) := by
    have h := add_mem (differential_cellAppendHom_sub_mem (H := H) γ c') hu₀
    rw [hc'] at h
    convert neg_mem h using 1
    rw [map_sub]
    abel
  -- That relative cycle is the appended chain of a cycle `z`, up to a relative boundary `d u''`.
  obtain ⟨z, u'', hz, hzu⟩ := exists_sub_cellAppendHom_sub_differential_mem γ
    (sub_mem hu₀i (cellAppendHom_mem_cubicalChainModuleGrading γ hc'i)) hr
  refine ⟨c' + z, cubicalChainModuleLinearMap R
    (pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)) u'' + v₀,
    add_mem (cubicalChainModuleLinearMap_pullbackSnd_mem_succ _) hv₀,
    by rw [map_add, hc', hz, add_zero], ?_⟩
  have key : coefficientPairing (cellSectionPathChain (H := H) (R := R) γ)
        (Fiber.appendFromMap p b) (c' + z) + cubicalChainModuleDifferential (MooreReplacement p) H R
          (cubicalChainModuleLinearMap R (pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p))
            u'' + v₀) - w =
      (cubicalChainModuleLinearMap R (pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)) u₀ +
        cubicalChainModuleDifferential _ H R v₀ - w) -
      cubicalChainModuleLinearMap R (pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p))
        (u₀ - cellAppendHom γ c' - cellAppendHom γ z -
          cubicalChainModuleDifferential _ H R u'') := by
    rw [map_add, map_add, cubicalChainModuleDifferential_linearMap,
      ← cubicalChainModuleLinearMap_pullbackSnd_cellAppendHom,
      ← cubicalChainModuleLinearMap_pullbackSnd_cellAppendHom]
    simp only [map_sub]
    abel
  rw [key]
  exact sub_mem huv₀ (cubicalChainModuleLinearMap_pullbackSnd_mem_of_mem hzu)

/-- **The coefficient vectors on the `(m + 1)`-cells are quasi-isomorphic to the `(m + 1)`-th
quotient of the skeletal filtration of the chains on the Moore-path replacement.** Choose a Moore
path from `b` to the centre of each `(m + 1)`-cell, and pair the coefficient `σ_j ∈ C_*(F'_b)` of
the cell `j` with the chain `cⱼ` of the radial paths to the points of its disk
(`TauCeti.cellSectionPathChain`) along the append map `F'_b × P_b B → E'`. Every relative cycle
`(σ, w)` of the resulting map `(σ_j)_j ↦ ∑_j append_*(σ_j × cⱼ)`, with `w` over the
`(m + 1)`-skeleton, is a relative boundary `(d σ', ∑_j append_*(σ'_j × cⱼ) + d w')` with `w'`
over the `(m + 1)`-skeleton, modulo the chains over the `m`-skeleton. -/
theorem exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_succ
    (c : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
    (w : cubicalChainModule (MooreReplacement p) H R)
    (hc : mapRange.linearMap
      (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) c = 0)
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)))
    (hcw : coefficientPairing (cellSectionPathChain (H := H) (R := R) γ)
        (Fiber.appendFromMap p b) c - cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
      cubicalChainModuleSupportedIn H R
        (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1))) :
    ∃ (c' : cell C (m + 1) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
      (w' : cubicalChainModule (MooreReplacement p) H R),
      w' ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)) ∧
        mapRange.linearMap
          (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) c' = c ∧
          coefficientPairing (cellSectionPathChain (H := H) (R := R) γ)
              (Fiber.appendFromMap p b) c' +
            cubicalChainModuleDifferential (MooreReplacement p) H R w' - w ∈
          cubicalChainModuleSupportedIn H R
            (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1)) := by
  -- Split the relative cycle into homogeneous pieces, and treat each one.
  obtain ⟨c', w', hw', hc', hcw'⟩ := exists_relative_boundary_of_forall_homogeneous
    (𝒢 := rowFiniteTotalGrading (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R)
      fun _ : cell C (m + 1) ↦ ((m + 1 : ℕ) : ℤ))
    (Φ := coefficientPairing (cellSectionPathChain (H := H) (R := R) γ)
      (Fiber.appendFromMap p b))
    (A := ⊥) (S := cubicalChainModuleSupportedIn H R
      (preimageSkeleton C (endpoint p) (((m + 1 : ℕ) : ℤ) - 1)))
    (T := cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) (m + 1 : ℕ)))
    (dM := mapRange.linearMap (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R))
    (dN := cubicalChainModuleDifferential (MooreReplacement p) H R)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hc ↦ (mem_rowFiniteTotalGrading_iff _ _).2 fun j ↦ by
      rw [mapRange.linearMap_apply, mapRange_apply, add_right_comm]
      exact (cubicalChainModuleDifferential_isHomogeneous _ _ _).map_mem
        ((mem_rowFiniteTotalGrading_iff _ _).1 hc j))
    (cubicalChainModuleDifferential_isHomogeneous _ H R)
    (LinearMap.isHomogeneous_def.mpr fun i c hc ↦ by
      rw [add_zero, ← cubicalChainModuleLinearMap_pullbackSnd_cellAppendHom]
      exact cubicalChainModuleLinearMap_mem _ (cellAppendHom_mem_cubicalChainModuleGrading γ
        fun j ↦ (mem_rowFiniteTotalGrading_iff _ _).1 hc j))
    (fun _ _ hx ↦ by
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx, DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero])
    (isHomogeneous_cubicalChainModuleSupportedIn _)
    (isHomogeneous_cubicalChainModuleSupportedIn _)
    (fun i c hc w hw hdc hwT hcw ↦ by
      obtain ⟨c', w', hw', hc', hcw'⟩ := exists_mapRange_eq_and_add_sub_mem_of_homogeneous γ
        ((mem_rowFiniteTotalGrading_iff _ _).1 hc) ((Submodule.mem_bot R).1 hdc) hw hwT hcw
      exact ⟨c', w', hw', (Submodule.mem_bot R).2 (sub_eq_zero.2 hc'), hcw'⟩)
    ((Submodule.mem_bot R).2 hc) hw hcw
  exact ⟨c', w', hw', sub_eq_zero.1 ((Submodule.mem_bot R).1 hc'), hcw'⟩

end Model

end TauCeti
