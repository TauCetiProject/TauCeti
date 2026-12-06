/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.TwistedBaseChain
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.SemifreeModel

/-!
# Brown's model of a CW complex pushed to the base with local coefficients

Let `L` be a classical local system on a space `B` with a point `b`, and let `C` be a CW complex in
`B` containing the path component of `b`, with Moore paths `τ n j` from `b` to the centres of the
cells. The twisted base chain `e_x^a` of a generator `x` of a Brown model, with a coefficient
`a ∈ L_b` (`TauCeti.BrownModel.twistedBaseChain`), is the push-forward of the image of `x` in the
chains on the based path space along the end point map, with `a` transported along the end points
of the paths, and `∂ e_x^a = ∑_y e_y^{a · m_{x,y}}`
(`TauCeti.BrownModel.boundary_twistedBaseChain`). This file reads these twisted base chains in
Brown's model of the CW complex (`TauCeti.brownModel`). It is the local-coefficient form of
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.BaseChain`, where the coefficients are those of the
ground ring and the rows of the cocycle act through their augmentations.

The generator of an `n`-cell `j` of Brown's model goes to a chain over the `n`-skeleton, congruent
modulo the `(n - 1)`-skeleton to the chain `TauCeti.cellPathChain τ n j` of the cell, the cube of
the paths `τ n j` continued radially to the points of the disk of `j`. Read along the end point
map, that cube is the characteristic cube `χ_j` of `j` (`TauCeti.cellCube`), so the chain of `j`
pushes forward, with a coefficient `a`, to `χ_j` with `a` transported to its origin along the end
points of the paths from the constant path at `b` to the path at the origin of the cube of `j`
(`TauCeti.cellTransport`, `TauCeti.twistedEndpointPushforward_cellPathChain`). Hence:

* the twisted base chain of an `n`-cell `x` lies over the `n`-skeleton
  (`TauCeti.brownModel_twistedBaseChain_mem_supportedIn`);
* modulo the `(n - 1)`-skeleton, it is the characteristic cube `χ_x` with the coefficient
  transported to its origin (`TauCeti.brownModel_twistedBaseChain_sub_ofCube_mem_supportedIn`);
* for an `(n + 1)`-cell `x`, modulo the `(n - 1)`-skeleton, the boundary of `e_x^a` is the
  combination `∑_y [χ_y, a · m_{x,y}]` over the `n`-cells `y` in the row of `x`, each coefficient
  transported to the origin of `χ_y`
  (`TauCeti.brownModel_boundary_twistedBaseChain_sub_mem_supportedIn`). Only the `n`-cells
  contribute: a cell of lower dimension has no twisted base chain in dimension `n`, and the push
  forward of its chain lies over the `(n - 1)`-skeleton;
* for a `1`-cell `x`, since the `(-1)`-skeleton is empty, the boundary of `e_x^a` is exactly the
  combination `∑_y [χ_y, a · m_{x,y}]` of the `0`-cubes of the `0`-cells `y` in the row of `x`
  (`TauCeti.brownModel_boundary_twistedBaseChain_one`).

Read in the relative cubical homology of the pairs of skeleta with coefficients in `L`, these
congruences say that `e_x^a` represents the class of `χ_x` with the transported coefficient, and
that the cellular boundary of that class is the combination of the classes of the `χ_y` with the
coefficients `a · m_{x,y}`, where `m_{x,y}` acts on `L_b` through its degree-zero part, by
monodromy. This is the cellular reduction of Brown's twisting cocycle with local coefficients. Its
reading in relative homology, and the comparison of the transported classes with the cellular
chains with local coefficients `TauCeti.twistedCellularChainGroup`, are made for cells of every
positive dimension in `TauCeti.AlgebraicTopology.DGLocalSystem.Path.TwistedCellularComparison`:
for cells of dimension at least `2` in
`TauCeti.twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι`, and for `1`-cells in
`TauCeti.twistedCellularDifferential_zero_twistedCellularChainGroupIso_inv_ι`.

## Main definitions

* `TauCeti.cellOriginPath τ n j`: the Moore path at the origin of the cube of the cell `j` in the
  based path space.
* `TauCeti.cellTransport τ n j`: the transport from `b` to the origin of the characteristic cube of
  `j` along the end points of the paths from the constant path to `TauCeti.cellOriginPath τ n j`.

## Main results

* `TauCeti.twistedEndpointPushforward_cellPathChain`: the chain of a cell pushes forward to the
  characteristic cube of the cell with the transported coefficient.
* `TauCeti.brownModel_twistedBaseChain_mem_supportedIn`: the twisted base chain of an `n`-cell lies
  over the `n`-skeleton.
* `TauCeti.brownModel_twistedBaseChain_sub_ofCube_mem_supportedIn`: modulo the `(n - 1)`-skeleton,
  it is the characteristic cube with the transported coefficient.
* `TauCeti.brownModel_boundary_twistedBaseChain_sub_mem_supportedIn`: modulo the
  `(n - 1)`-skeleton, the boundary of the twisted base chain of an `(n + 1)`-cell is the
  combination of the characteristic cubes of the `n`-cells with the transported coefficients
  `a · m_{x,y}`.
* `TauCeti.brownModel_boundary_twistedBaseChain_one`: the boundary of the twisted base chain of a
  `1`-cell is exactly the combination of the `0`-cubes of the `0`-cells with the transported
  coefficients `a · m_{x,y}`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI (cellular
  chains with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex MulOpposite

universe w

namespace TauCeti

open LocalCoefficientSystem LocalCoefficientSystem.NormalizedTwistedCubicalChain

variable {X : TopCat.{0}} {b : X} {C : Set X} [CWComplex C]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween X b (map n j 0))

section Transport

/-- The Moore path at the origin of the cube of the cell `j` in the based path space: for a
`0`-cell the chosen path `τ 0 j`, and for a cell of positive dimension the radial continuation of
`τ n j` to the point of the disk of `j` at the origin of the cube. -/
def cellOriginPath : ∀ (n : ℕ), cell C n → MoorePathFrom X b
  | 0, q => MoorePathBetween.toMoorePathFrom b _ (τ 0 q)
  | m + 1, j => MoorePathPullback.toMoorePathFrom (cellSectionCube C (m + 1) (τ (m + 1)) j 0)

/-- The Moore path at the origin of the cube of a `0`-cell is the chosen path to it. -/
@[simp]
theorem cellOriginPath_zero (q : cell C 0) :
    cellOriginPath τ 0 q = MoorePathBetween.toMoorePathFrom b _ (τ 0 q) := (rfl)

/-- The Moore path at the origin of the cube of a cell of positive dimension is the origin of its
section cube. -/
@[simp]
theorem cellOriginPath_succ (m : ℕ) (j : cell C (m + 1)) :
    cellOriginPath τ (m + 1) j =
      MoorePathPullback.toMoorePathFrom (cellSectionCube C (m + 1) (τ (m + 1)) j 0) := (rfl)

/-- The Moore path at the origin of the cube of `j` ends at the origin of the characteristic cube
of `j`. -/
theorem endpoint_cellOriginPath (n : ℕ) (j : cell C n) :
    MoorePathFrom.endpoint X b (cellOriginPath τ n j) = cellCube C n j 0 := by
  cases n with
  | zero => simp [cellCube_zero]
  | succ m => exact DFunLike.congr_fun (endpoint_comp_cellSectionCube (τ (m + 1)) j) 0

/-- The **transport to the characteristic cube** of the cell `j`: from `b` to the origin of the
characteristic cube of `j`, along the end points of the paths in the based path space from the
constant path to the path `TauCeti.cellOriginPath τ n j` at the origin of the cube of `j`. The
based path space is simply connected, so this does not depend on a choice of such paths. -/
def cellTransport (n : ℕ) (j : cell C n) :
    FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk (cellCube C n j 0) :=
  eqToHom (congrArg FundamentalGroupoid.mk MoorePathFrom.endpoint_refl.symm) ≫
    (MoorePathFrom.endpoint X b).pathClass (MoorePathFrom.refl X b) (cellOriginPath τ n j) ≫
      eqToHom (congrArg FundamentalGroupoid.mk (endpoint_cellOriginPath τ n j))

/-- The transport to the characteristic cube of `j` is the end point image of the path class from
the constant path to `TauCeti.cellOriginPath τ n j`. -/
theorem cellTransport_def (n : ℕ) (j : cell C n) :
    cellTransport τ n j =
      eqToHom (congrArg FundamentalGroupoid.mk MoorePathFrom.endpoint_refl.symm) ≫
        (MoorePathFrom.endpoint X b).pathClass (MoorePathFrom.refl X b) (cellOriginPath τ n j) ≫
          eqToHom (congrArg FundamentalGroupoid.mk (endpoint_cellOriginPath τ n j)) :=
  (rfl)

end Transport

section Pushforward

variable {R : Type} [CommRing R] (L : LocalCoefficientSystem.{0, 0, w} R X) (H : Type*)

variable {L H}

/-- Pushing forward the chain of a cube `d` in a space over the based path space, along the end
point map, with the coefficient transported along the end points of paths to its origin, gives the
cube `c = endpoint ∘ f ∘ d` with the coefficient transported to the end point of any path `p` equal
to the origin of `f ∘ d`. -/
private theorem twistedEndpointPushforward_linearMap_lof_ofCube {Y : Type*} [TopologicalSpace Y]
    {G : Type*} (f : C(Y, MoorePathFrom X b)) {n : ℕ} {d : SingularCube Y n}
    {p : MoorePathFrom X b} (hp : f (d 0) = p) {c : SingularCube X n}
    (hc : (MoorePathFrom.endpoint X b).comp (f.comp d) = c)
    (he : MoorePathFrom.endpoint X b p = c 0) (a : L.obj (FundamentalGroupoid.mk b)) :
    twistedEndpointPushforward L H n (cubicalChainModuleLinearMap (G := G) (G' := H) R f
        (cubicalChainModuleLof Y G R n (NormalizedCubicalChain.ofCube Y R d))) a =
      ofCube L c (L.map (eqToHom (congrArg FundamentalGroupoid.mk
          MoorePathFrom.endpoint_refl.symm) ≫
        (MoorePathFrom.endpoint X b).pathClass (MoorePathFrom.refl X b) p ≫
          eqToHom (congrArg FundamentalGroupoid.mk he)) a) := by
  subst hp hc
  simp [cubicalChainModuleLinearMap_lof, NormalizedCubicalChain.map_ofCube,
    twistedEndpointPushforward_lof, scalarPushforward_ofCube]

/-- **The chain of a cell pushes forward to the transported characteristic cube**: the twisted end
point push-forward of the chain `TauCeti.cellPathChain τ n j` of the `n`-cell `j`, with coefficient
`a ∈ L_b`, is the class of the characteristic cube of `j` with `a` transported to its origin by
`TauCeti.cellTransport`. -/
@[simp]
theorem twistedEndpointPushforward_cellPathChain (n : ℕ) (j : cell C n)
    (a : L.obj (FundamentalGroupoid.mk b)) :
    twistedEndpointPushforward L H n (cellPathChain H R τ n j) a =
      ofCube L (cellCube C n j) (L.map (cellTransport τ n j) a) := by
  rw [cellTransport_def]
  cases n with
  | zero =>
    rw [cellPathChain_zero, pathChainPoint_def]
    refine twistedEndpointPushforward_linearMap_lof_ofCube _ (by simp) ?_
      (endpoint_cellOriginPath τ 0 j) a
    rw [cellCube_zero]
    ext d
    simp
  | succ m =>
    rw [cellPathChain_succ, cellSectionPathChain_def]
    exact twistedEndpointPushforward_linearMap_lof_ofCube _ rfl
      (endpoint_comp_cellSectionCube (τ (m + 1)) j) (endpoint_cellOriginPath τ (m + 1) j) a

end Pushforward

section Brown

variable [T2Space X] {R : Type} [CommRing R] {L : LocalCoefficientSystem.{0, 0, w} R X}
  {H : Type*} (hC : pathComponent b ⊆ C)

/-- A chain on the based path space in stage `q = k - 1` of the skeletal filtration is supported
over the preimage of `skeletonLT C k` under the end point map. -/
private theorem mem_cubicalChainModuleSupportedIn_of_mem_pathFromChainSkeleton {k : ℕ} {q : ℤ}
    (hq : q = k - 1) {x : cubicalChainModule (MoorePathFrom X b) H R}
    (hx : x ∈ pathFromChainSkeleton b C H R q) :
    x ∈ cubicalChainModuleSupportedIn H R
      (MoorePathFrom.endpoint X b ⁻¹' (skeletonLT C (k : ℕ∞) : Set X)) := by
  rw [← preimageSkeleton_eq_preimage_skeletonLT _ k q hq]
  exact mem_pathFromChainSkeleton.1 hx

/-- **In Brown's model of a CW complex, the twisted base chain of an `n`-cell lies over the
`n`-skeleton.** -/
theorem brownModel_twistedBaseChain_mem_supportedIn (x : Σ n, cell C n)
    (a : L.obj (FundamentalGroupoid.mk b)) :
    (brownModel H R τ hC).twistedBaseChain L x.1 x a ∈
      supportedIn L (skeletonLT C ((x.1 + 1 : ℕ) : ℕ∞) : Set X) x.1 := by
  rw [BrownModel.twistedBaseChain_def]
  exact twistedEndpointPushforward_mem_supportedIn _
    (mem_cubicalChainModuleSupportedIn_of_mem_pathFromChainSkeleton (k := x.1 + 1)
      (by push_cast; ring) (brownModel_comparison_mem_pathFromChainSkeleton τ hC x)) a

/-- In Brown's model of a CW complex, the twisted base chain of an `n`-cell is the push-forward of
the chain of the cell modulo the `(n - 1)`-skeleton. -/
private theorem brownModel_twistedBaseChain_sub_mem_supportedIn (x : Σ n, cell C n)
    (a : L.obj (FundamentalGroupoid.mk b)) :
    (brownModel H R τ hC).twistedBaseChain L x.1 x a -
        twistedEndpointPushforward L H x.1 (cellPathChain H R τ x.1 x.2) a ∈
      supportedIn L (skeletonLT C (x.1 : ℕ∞) : Set X) x.1 := by
  rw [BrownModel.twistedBaseChain_def, ← LinearMap.sub_apply, ← map_sub]
  exact twistedEndpointPushforward_mem_supportedIn _
    (mem_cubicalChainModuleSupportedIn_of_mem_pathFromChainSkeleton (k := x.1) rfl
      (brownModel_comparison_sub_cellPathChain_mem_pathFromChainSkeleton τ hC x)) a

/-- **In Brown's model of a CW complex, the twisted base chain of an `n`-cell is its characteristic
cube with the transported coefficient, modulo the `(n - 1)`-skeleton.** -/
theorem brownModel_twistedBaseChain_sub_ofCube_mem_supportedIn (x : Σ n, cell C n)
    (a : L.obj (FundamentalGroupoid.mk b)) :
    (brownModel H R τ hC).twistedBaseChain L x.1 x a -
        ofCube L (cellCube C x.1 x.2) (L.map (cellTransport τ x.1 x.2) a) ∈
      supportedIn L (skeletonLT C (x.1 : ℕ∞) : Set X) x.1 := by
  rw [← twistedEndpointPushforward_cellPathChain τ (H := H)]
  exact brownModel_twistedBaseChain_sub_mem_supportedIn τ hC x a

include hC in
/-- The twisted cell chain of a cell of dimension `k < n` lies over the `(n - 1)`-skeleton, in
every dimension. -/
private theorem twistedEndpointPushforward_cellPathChain_mem_supportedIn {n : ℕ}
    {y : Σ k, cell C k} (hy : y.1 < n) (m : ℕ) (a : L.obj (FundamentalGroupoid.mk b)) :
    twistedEndpointPushforward L H m (cellPathChain H R τ y.1 y.2) a ∈
      supportedIn L (skeletonLT C (n : ℕ∞) : Set X) m := by
  -- The chain of `y` is the image of the generator of `y`, over the `k`-skeleton, minus a chain
  -- over the `(k - 1)`-skeleton.
  have h := sub_mem (brownModel_comparison_mem_pathFromChainSkeleton (H := H) (R := R) τ hC y)
    (monotone_pathFromChainSkeleton b C H R (by omega)
      (brownModel_comparison_sub_cellPathChain_mem_pathFromChainSkeleton τ hC y))
  rw [sub_sub_cancel] at h
  exact supportedIn_mono (skeletonLT_mono (by exact_mod_cast hy)) m
    (twistedEndpointPushforward_mem_supportedIn _
      (mem_cubicalChainModuleSupportedIn_of_mem_pathFromChainSkeleton (k := y.1 + 1)
        (by push_cast; ring) h) a)

/-- In the row of an `(n + 1)`-cell `x` of Brown's model, the twisted cell chain of a cell `y` of
dimension other than `n` lies over the `(n - 1)`-skeleton in dimension `n`. -/
private theorem twistedEndpointPushforward_cellPathChain_mem_supportedIn_of_mem_support {n : ℕ}
    {x : cell C (n + 1)} {y : Σ k, cell C k}
    (hy : y ∈ ((brownModel H R τ hC).cocycle.m ⟨n + 1, x⟩).support) (hk : y.1 ≠ n)
    (a : L.obj (FundamentalGroupoid.mk b)) :
    twistedEndpointPushforward L H n (cellPathChain H R τ y.1 y.2) a ∈
      supportedIn L (skeletonLT C (n : ℕ∞) : Set X) n :=
  twistedEndpointPushforward_cellPathChain_mem_supportedIn τ hC
    (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (brownModel_cocycle_m_mem_supported τ hC _ hy)) hk) n a

/-- In Brown's model of a CW complex, the boundary of the twisted base chain `e_x^a` of an
`(n + 1)`-cell `x` is, modulo the chains over the `(n - 1)`-skeleton, the combination of the
push-forwards of the chains of the cells `y` in the row of `x` with the coefficients
`a · m_{x,y}`. -/
private theorem brownModel_boundary_twistedBaseChain_sub_finsuppSum_mem_supportedIn (n : ℕ)
    (x : cell C (n + 1)) (a : L.obj (FundamentalGroupoid.mk b)) :
    boundary L n ((brownModel H R τ hC).twistedBaseChain L (n + 1) ⟨n + 1, x⟩ a) -
        ((brownModel H R τ hC).cocycle.m ⟨n + 1, x⟩).sum (fun y α ↦
          twistedEndpointPushforward L H n (cellPathChain H R τ y.1 y.2) (op α • a)) ∈
      supportedIn L (skeletonLT C (n : ℕ∞) : Set X) n := by
  rw [BrownModel.boundary_twistedBaseChain, ← Finsupp.sum_sub]
  refine Submodule.finsuppSum_mem _ _ _ _ fun y hy ↦ ?_
  -- The row of an `(n + 1)`-cell only involves cells `y` of dimension `≤ n`.
  obtain ⟨k, y⟩ := y
  by_cases hk : k = n
  · subst hk
    exact brownModel_twistedBaseChain_sub_mem_supportedIn τ hC ⟨k, y⟩ _
  · -- A cell of dimension `k < n` has no twisted base chain in dimension `n`, and its twisted cell
    -- chain lies over the `k`-skeleton, inside the `(n - 1)`-skeleton.
    -- `omega` does not reduce the projection `⟨k, y⟩.1`, so the goal is restated with `k`.
    rw [(brownModel H R τ hC).twistedBaseChain_eq_zero (by change (n : ℤ) ≠ k; omega),
      LinearMap.zero_apply, zero_sub]
    exact neg_mem (twistedEndpointPushforward_cellPathChain_mem_supportedIn_of_mem_support τ hC
      (Finsupp.mem_support_iff.2 hy) hk _)

/-- **The twisted cellular boundary formula modulo the `(n - 1)`-skeleton.** In Brown's model of a
CW complex, the boundary of the twisted base chain `e_x^a` of an `(n + 1)`-cell `x` is, modulo the
chains over the `(n - 1)`-skeleton, the combination `∑_y [χ_y, a · m_{x,y}]` of the characteristic
cubes of the `n`-cells `y` in the row of `x`, each with the coefficient `a · m_{x,y}` transported
to its origin by `TauCeti.cellTransport`. With coefficients in the ground ring, the entries act
through their augmentations
(`brownModel_cubicalChainModuleDifferential_baseChain_sub_mem_cubicalChainModuleSupportedIn`). -/
theorem brownModel_boundary_twistedBaseChain_sub_mem_supportedIn (n : ℕ)
    (x : cell C (n + 1)) (a : L.obj (FundamentalGroupoid.mk b)) :
    boundary L n ((brownModel H R τ hC).twistedBaseChain L (n + 1) ⟨n + 1, x⟩ a) -
        ∑ y ∈ ((brownModel H R τ hC).cocycle.m ⟨n + 1, x⟩).support.preimage (Sigma.mk n)
          sigma_mk_injective.injOn,
          ofCube L (cellCube C n y) (L.map (cellTransport τ n y)
            (op ((brownModel H R τ hC).cocycle.m ⟨n + 1, x⟩ ⟨n, y⟩) • a)) ∈
      supportedIn L (skeletonLT C (n : ℕ∞) : Set X) n := by
  classical
  set row := (brownModel H R τ hC).cocycle.m ⟨n + 1, x⟩
  let f : (Σ k, cell C k) → L.NormalizedTwistedCubicalChain n := fun y ↦
    twistedEndpointPushforward L H n (cellPathChain H R τ y.1 y.2) (op (row y) • a)
  let u : (Σ k, cell C k) → L.NormalizedTwistedCubicalChain n := fun y ↦
    if y.1 = n then f y else 0
  -- The terms of the `n`-cells are the transported characteristic cubes.
  have hu : ∑ y ∈ row.support, u y = ∑ y ∈ row.support.preimage (Sigma.mk n)
      sigma_mk_injective.injOn, ofCube L (cellCube C n y)
        (L.map (cellTransport τ n y) (op (row ⟨n, y⟩) • a)) := by
    rw [← Finset.sum_preimage (Sigma.mk n) row.support sigma_mk_injective.injOn u
      fun ⟨k, j⟩ _ hy ↦ ?_]
    · exact Finset.sum_congr rfl fun y _ ↦ by
        simp only [u, f, ↓reduceIte]
        exact twistedEndpointPushforward_cellPathChain τ n y _
    by_cases hk : k = n
    · subst hk
      exact absurd ⟨j, rfl⟩ hy
    · simp [u, hk]
  -- The terms of the cells of lower dimension lie over the `(n - 1)`-skeleton.
  have hv : ∑ y ∈ row.support, (f y - u y) ∈ supportedIn L (skeletonLT C (n : ℕ∞) : Set X) n := by
    refine Submodule.sum_mem _ fun ⟨k, j⟩ hy ↦ ?_
    by_cases hk : k = n
    · simp [u, hk]
    · simp only [u, hk, ↓reduceIte, sub_zero]
      exact twistedEndpointPushforward_cellPathChain_mem_supportedIn_of_mem_support τ hC hy hk _
  have hsum : row.sum (fun y α ↦
      twistedEndpointPushforward L H n (cellPathChain H R τ y.1 y.2) (op α • a)) =
      ∑ y ∈ row.support, u y + ∑ y ∈ row.support, (f y - u y) := by
    rw [← Finset.sum_add_distrib, Finsupp.sum]
    exact Finset.sum_congr rfl fun y _ ↦ (add_sub_cancel _ _).symm
  have h := brownModel_boundary_twistedBaseChain_sub_finsuppSum_mem_supportedIn (H := H) τ hC n x a
  rw [hsum, hu, ← sub_sub] at h
  have h' := add_mem h hv
  rwa [sub_add_cancel] at h'

/-- **The boundary of the twisted base chain of a `1`-cell.** In Brown's model of a CW complex, the
boundary of the twisted base chain `e_x^a` of a `1`-cell `x` is the combination
`∑_y [χ_y, a · m_{x,y}]` of the `0`-cubes of the `0`-cells `y` in the row of `x`, each with the
coefficient `a · m_{x,y}` transported to its point by `TauCeti.cellTransport`. This is
`TauCeti.brownModel_boundary_twistedBaseChain_sub_mem_supportedIn` for `n = 0`, where the
`(n - 1)`-skeleton is empty. -/
theorem brownModel_boundary_twistedBaseChain_one (x : cell C 1)
    (a : L.obj (FundamentalGroupoid.mk b)) :
    boundary L 0 ((brownModel H R τ hC).twistedBaseChain L 1 ⟨1, x⟩ a) =
      ∑ y ∈ ((brownModel H R τ hC).cocycle.m ⟨1, x⟩).support.preimage (Sigma.mk 0)
          sigma_mk_injective.injOn,
        ofCube L (cellCube C 0 y) (L.map (cellTransport τ 0 y)
          (op ((brownModel H R τ hC).cocycle.m ⟨1, x⟩ ⟨0, y⟩) • a)) := by
  have h := brownModel_boundary_twistedBaseChain_sub_mem_supportedIn (H := H) τ hC 0 x a
  rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, supportedIn_empty,
    Submodule.mem_bot, sub_eq_zero] at h
  exact h

end Brown

end TauCeti
