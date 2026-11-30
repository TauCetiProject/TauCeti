/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.PositiveCell
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.ReplacementCell
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing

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
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.PositiveCell`, and the two computations share the
reading of the homology on chains (`TopPair.exists_boundary_eq_of_sum_sub_boundary_mem_supportedIn`,
`TopPair.exists_sub_sum_sub_boundary_mem_supportedIn`) and the composition of the two
quasi-isomorphisms (`TauCeti.exists_relative_boundary_comp_of_homogeneous`).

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
        (cubicalChainModuleDifferential_lof_ofCube_id_mem_cubicalChainModuleSupportedIn H R
          (m + 1))) _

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
    rw [normalizedCubicalChainComplex_d_eq_zero_iff_cubicalChainModuleDifferential_lof
      (G := MooreLoopSpace B b), ha]
    simpa using DFunLike.congr_fun hdc j
  obtain ⟨u, rfl⟩ := exists_cubicalChainModuleLof_eq hu (q + m + 1 + 1) (by push_cast; omega)
  rw [hc', cellAppendHom_sum_single, cubicalChainModuleDifferential_lof_succ, ← map_sub,
    cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff] at hcu
  choose! c'' hc'' using TopPair.exists_boundary_eq_of_sum_sub_boundary_mem_supportedIn
    (cellReplacementPullbackHomologyEquiv p γ R q)
    (fun j a ↦ NormalizedCubicalChain.map R (cellAppendSection p C (m + 1) γ j) (q + (m + 1))
      (NormalizedCubicalChain.crossProduct (Fiber p b) (Fin (m + 1) → I) R q (m + 1) a
        (NormalizedCubicalChain.ofCube _ R (ContinuousMap.id _))))
    (isCubicalRepresentative_cellReplacementPullbackHomologyEquiv p γ R q) c.support a hcyc u hcu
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
    obtain ⟨v, hv⟩ := TopPair.exists_sub_boundary_mem_supportedIn_of_isZero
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
    exact cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn hv
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + (m + 1) := ⟨n - (m + 1), by omega⟩
    obtain ⟨r, rfl⟩ := exists_cubicalChainModuleLof_eq hr (q + m + 1) (by push_cast; omega)
    rw [cubicalChainModuleDifferential_lof_succ,
      cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff] at hdr
    obtain ⟨s, a, ha, v, hv⟩ := TopPair.exists_sub_sum_sub_boundary_mem_supportedIn (n := q + m)
      (cellReplacementPullbackHomologyEquiv p γ R q)
      (fun j a ↦ NormalizedCubicalChain.map R (cellAppendSection p C (m + 1) γ j) (q + (m + 1))
        (NormalizedCubicalChain.crossProduct (Fiber p b) (Fin (m + 1) → I) R q (m + 1) a
          (NormalizedCubicalChain.ofCube _ R (ContinuousMap.id _))))
      (isCubicalRepresentative_cellReplacementPullbackHomologyEquiv p γ R q) r hdr
    refine ⟨∑ j ∈ s, single j (cubicalChainModuleLof _ (MooreLoopSpace B b) R q (a j)),
      cubicalChainModuleLof _ H R (q + m + 1 + 1) v, ?_, ?_⟩
    · rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [mapRange.linearMap_apply, mapRange_single,
        (normalizedCubicalChainComplex_d_eq_zero_iff_cubicalChainModuleDifferential_lof
          (G := MooreLoopSpace B b) (a j)).1 (ha j), single_zero]
    · rw [cellAppendHom_sum_single, cubicalChainModuleDifferential_lof_succ, ← map_sub,
        ← map_sub]
      exact cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn hv

end Chains

section Model

open Finsupp

variable [T2Space B] {m : ℕ} (γ : ∀ j : cell C (m + 1), MoorePathBetween B b (map (m + 1) j 0))
  {H : Type*}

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
  -- Compose the quasi-isomorphism onto the relative chains of the pullback over the cells with
  -- the one onto the quotient of the filtration.
  rw [← cubicalChainModuleLinearMap_pullbackSnd_cellAppendHom] at hcw
  obtain ⟨c', w', hw', hc', hcw'⟩ := exists_relative_boundary_comp_of_homogeneous
    (𝒢 := rowFiniteTotalGrading (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R)
      fun _ : cell C (m + 1) ↦ ((m + 1 : ℕ) : ℤ))
    (Φ := cellAppendHom (H := H) γ)
    (π := cubicalChainModuleLinearMap R (pullbackSnd ⇑(sigmaCellMap C (m + 1)) ⇑(endpoint p)))
    (cubicalChainModuleDifferential_isHomogeneous _ H R)
    (cubicalChainModuleDifferential_isHomogeneous _ H R)
    (cubicalChainModuleLinearMap_isHomogeneous _)
    (fun _ _ hc ↦
      cellAppendHom_mem_cubicalChainModuleGrading γ ((mem_rowFiniteTotalGrading_iff _ _).1 hc))
    (isHomogeneous_cubicalChainModuleSupportedIn _) (isHomogeneous_cubicalChainModuleSupportedIn _)
    (isHomogeneous_cubicalChainModuleSupportedIn _)
    (fun _ hx ↦ cubicalChainModuleLinearMap_pullbackSnd_mem_of_mem hx)
    cubicalChainModuleLinearMap_pullbackSnd_mem_succ
    (fun _ ↦ cubicalChainModuleDifferential_linearMap _ _)
    (fun _ c _ ↦ differential_cellAppendHom_sub_mem γ c)
    (fun _ _ hx hw hxw ↦
      MooreReplacement.exists_add_differential_sub_mem_preimageSkeleton (n := m + 1) hx hw hxw)
    (fun _ _ hc _ hu hdc hcu ↦
      let ⟨c', hc', h⟩ := exists_mapRange_eq_of_cellAppendHom_sub_differential_mem γ
        ((mem_rowFiniteTotalGrading_iff _ _).1 hc) hdc hu hcu
      ⟨c', (mem_rowFiniteTotalGrading_iff _ _).2 hc', h⟩)
    (fun _ _ hr hdr ↦ exists_sub_cellAppendHom_sub_differential_mem γ hr hdr)
    ((mem_rowFiniteTotalGrading_iff _ _).2 hc) hdc hwi hw hcw
  exact ⟨c', w', hw', hc', by rwa [← cubicalChainModuleLinearMap_pullbackSnd_cellAppendHom]⟩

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
