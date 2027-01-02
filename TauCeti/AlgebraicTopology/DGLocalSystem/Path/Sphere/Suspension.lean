/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.CellularComparison
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Sphere.Basic
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Suspension
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# The homology suspension of the loops of a sphere

Let `Sⁿ`, `n = m + 2`, be the unit sphere of a Euclidean space, with its CW structure of one
`0`-cell, the pole `b`, and one `n`-cell, whose characteristic map read on the cube is
`TauCeti.sphereCubeMap`. It collapses the boundary of the cube to `b`, so it is a relative cycle
of `(Sⁿ, {b})` (`TauCeti.sphereCubeCycle`), and its class generates:
`r ↦ r • [χ]` is a bijection from `k` onto `Hₙ(Sⁿ, {b}; k)`
(`TauCeti.bijective_smul_homologyπ_sphereCubeCycle`). This is the basis of the cubical cellular
chains by characteristic cubes (`TauCeti.cellCubeBasis`), for the single top cell, read through the
identification of the pair of skeleta `(Xⁿ, Xⁿ⁻¹)` with `(Sⁿ, {b})`.

The attaching cycle `x` of the top cell (`TauCeti.sphereAttachingCycle`) is the boundary of the
path cube `σ` of Moore paths from `b` along the characteristic map, whose end points are the
characteristic cube. So the homology suspension
`s : H_{n-1}(Ω_b Sⁿ; k) ⟶ Hₙ(Sⁿ, {b}; k)` of the based path fibration
(`TauCeti.MoorePathFrom.cubicalHomologySuspension`) sends `[x]` to `[χ]`
(`TauCeti.cubicalHomologySuspension_homologyπ_sphereAttachingCycle`). Since `H_{n-1}(Ω_b Sⁿ; k)` is
free of rank one on `[x]` (`TauCeti.bijective_smul_homologyπ_sphereAttachingCycle`), the suspension
is bijective in this degree (`TauCeti.bijective_cubicalHomologySuspension_sphere`).

Every `(n - 1)`-cycle `z` of the loops is homologous to a multiple `a x` of the attaching cycle
(`TauCeti.exists_smul_sphereAttachingChain_add_cubicalChainDifferential_eq`). The suspension
computes the coefficient `a` geometrically: `[z] = a [x]` exactly when `s[z] = a [χ]`
(`TauCeti.homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff`), exactly when the sweep of
`z`, the chain of the points `ω d (t · length (ω d))` of the loops `ω d` of `z`, represents `a [χ]`
(`TauCeti.homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff_isCubicalRepresentative`). So `a` is
a unit of `k` exactly when the sweep of `z` represents a generator of `Hₙ(Sⁿ, {b}; k)`: a statement
about chains of the sphere alone, with no loops left in it.

For instance, the entry of the Barraud–Cornea cocycle of the height function on `Sⁿ`, evaluated
into the loops at the pole, is an `(n - 1)`-cycle of loops, and these results reduce the question
whether its coefficient on the attaching cycle is a unit to the class of its sweep in
`Hₙ(Sⁿ, {b}; k)`.

## Main definitions

* `TauCeti.sphereCubeCycle h k`: the relative cycle of the characteristic cube in `(Sⁿ, {b})`.

## Main results

* `TauCeti.bijective_smul_homologyπ_sphereCubeCycle`: `Hₙ(Sⁿ, {b}; k)` is free of rank one on the
  class of the characteristic cube.
* `TauCeti.cubicalHomologySuspension_homologyπ_sphereAttachingCycle`: the suspension of the
  attaching cycle is the class of the characteristic cube.
* `TauCeti.bijective_cubicalHomologySuspension_sphere`: the suspension
  `H_{n-1}(Ω_b Sⁿ; k) ⟶ Hₙ(Sⁿ, {b}; k)` is bijective.
* `TauCeti.homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff_isCubicalRepresentative`: the
  coefficient of a cycle of loops on the attaching cycle is the coordinate of its sweep.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  Chapter IV.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (DG local systems and Morse homology
  with DG coefficients) and proof of Proposition 6.18, equation (61) (the path-loop fibration of the
  sphere).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex HomologicalComplex
open scoped unitInterval

namespace TauCeti

variable {ι : Type} [Fintype ι] {m : ℕ} (h : Fintype.card ι = m + 3)

local notation "Sph" => sphere (0 : EuclideanSpace ℝ ι) 1

/-- The characteristic cube of the top cell sends the boundary of the cube to the pole. -/
theorem mapsTo_sphereCubeMap :
    MapsTo (sphereCubeMap h) (Cube.boundary (Fin (m + 2)))
      (range (TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).map) :=
  fun _ hd ↦ ⟨⟨spherePolePoint h, rfl⟩, (sphereCubeMap_of_mem_boundary h hd).symm⟩

variable (k : Type) [CommRing k]

/-- The relative cycle of the characteristic cube of the top cell of `Sⁿ` in the pair
`(Sⁿ, {b})`. -/
def sphereCubeCycle :
    ((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex k).cycles
      (m + 2) :=
  TopPair.cubicalCycleOfCube k (P := TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph)))
    (sphereCubeMap h) (mapsTo_sphereCubeMap h)

/-- The underlying chain of `TauCeti.sphereCubeCycle` is the characteristic cube. -/
@[simp]
theorem iCycles_sphereCubeCycle :
    (((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
      k).iCycles (m + 2)).hom (sphereCubeCycle h k) =
      TopPair.cubicalChainOfCube k (sphereCubeMap h) :=
  TopPair.iCycles_cubicalCycleOfCube ..

/-- The characteristic cube represents the class of `TauCeti.sphereCubeCycle`. -/
theorem isCubicalRepresentative_ofCube_sphereCubeMap :
    (TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).IsCubicalRepresentative k
      (NormalizedCubicalChain.ofCube Sph k (sphereCubeMap h))
      ((((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
        k).homologyπ (m + 2)).hom (sphereCubeCycle h k)) :=
  (TopPair.isCubicalRepresentative_iff _ _).2 ⟨sphereCubeCycle h k,
    (TopPair.cokernel_π_f_ofCube k (P := TopPair.ofSubset ({spherePolePoint h} :
      Set (TopCat.of Sph))) (sphereCubeMap h)).trans
        (TopPair.iCycles_cubicalCycleOfCube k _ (mapsTo_sphereCubeMap h)).symm, rfl⟩

/-- The pair `(Xⁿ, Xⁿ⁻¹)` of the two skeleta of the CW structure of `Sⁿ` is the pair `(Sⁿ, {b})`. -/
private def sphereSkeletonPairIso :
    letI := TopCat.sphereRelCWComplex h
    skeletonPair (univ : Set Sph) (m + 2) ≅
      TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph)) :=
  letI := TopCat.sphereRelCWComplex h
  TopPair.ofInclusionIsoOfSubset _
    (fun x ↦ by
      rw [TopCat.skeletonLT_succ_sphereRelCWComplex (n := m + 2) h]
      exact mem_univ x)
    (fun x ↦ by rw [TopCat.skeletonLT_sphereRelCWComplex (n := m + 2) h (by omega) le_rfl])

/-- The characteristic cube of the top cell, as a cube of the CW complex, is
`TauCeti.sphereCubeMap`. -/
private theorem cellCube_eq_sphereCubeMap :
    letI := TopCat.sphereRelCWComplex h
    letI := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
    cellCube (univ : Set Sph) (m + 2) default = sphereCubeMap h := by
  let := TopCat.sphereRelCWComplex h
  let := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  ext d
  rw [cellCube_apply, sphereCubeMap_apply, sigmaCellMap_apply]

/-- The map of pairs `(Xⁿ, Xⁿ⁻¹) ≅ (Sⁿ, {b})` carries the basis vector of the top cell to the class
of the characteristic cube. -/
private theorem homologyMap_sphereSkeletonPairIso_cellCubeBasis :
    letI := TopCat.sphereRelCWComplex h
    letI := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
    homologyMap (TopPair.cubicalChainComplexMap k (sphereSkeletonPairIso h).hom) (m + 1 + 1)
        (cellCubeBasis (univ : Set Sph) k (m + 1) default) =
      (((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
        k).homologyπ (m + 2)).hom (sphereCubeCycle h k) := by
  let := TopCat.sphereRelCWComplex h
  let := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  refine ((isCubicalRepresentative_ofCube_skeletonCellCube (univ : Set Sph) k (m + 1)
    default).map (sphereSkeletonPairIso h).hom).unique ?_
  -- The image of the characteristic cube of the skeleton is the characteristic cube of `Sⁿ`.
  have hcube : (TopPair.Hom.fst (sphereSkeletonPairIso h).hom).hom.comp
      (skeletonCellCube (univ : Set Sph) (m + 1 + 1) default) = sphereCubeMap h := by
    rw [← cellCube_eq_sphereCubeMap h, ← subtypeVal_comp_skeletonCellCube]
    ext d
    exact TopPair.ofInclusionIsoOfSubset_hom_fst_apply _ _ _
  rw [NormalizedCubicalChain.map_ofCube, hcube]
  exact isCubicalRepresentative_ofCube_sphereCubeMap h k

/-- **The relative homology `Hₙ(Sⁿ, {b}; k)` is free of rank one on the class of the characteristic
cube.** For the sphere `Sⁿ`, `n = m + 2`, and a commutative ring `k`, `r ↦ r • [χ]` is a bijection
from `k` onto the relative normalized cubical homology of `(Sⁿ, {b})`, where `χ` is the
characteristic cube of the top cell (`TauCeti.sphereCubeCycle`). -/
theorem bijective_smul_homologyπ_sphereCubeCycle :
    Function.Bijective fun r : k ↦ r • (((TopPair.ofSubset ({spherePolePoint h} :
      Set (TopCat.of Sph))).cubicalChainComplex k).homologyπ (m + 2)).hom
        (sphereCubeCycle h k) := by
  let := TopCat.sphereRelCWComplex h
  let := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  let B := cellCubeBasis (univ : Set Sph) k (m + 1)
  let e := (asIso (homologyMap (TopPair.cubicalChainComplexMap k (sphereSkeletonPairIso h).hom)
    (m + 1 + 1))).toLinearEquiv
  -- On the rank-one basis, `r ↦ r • B default` is bijective.
  have hB : Function.Bijective fun r : k ↦ r • B default :=
    (B.equivFun ≪≫ₗ LinearEquiv.funUnique _ k k).bijective_smul_of_isUnit_apply (by simp)
  have hfun : (fun r : k ↦ r • (((TopPair.ofSubset ({spherePolePoint h} :
      Set (TopCat.of Sph))).cubicalChainComplex k).homologyπ (m + 2)).hom (sphereCubeCycle h k)) =
        e ∘ fun r ↦ r • B default := by
    ext r
    rw [Function.comp_apply, map_smul]
    exact congrArg (r • ·) (homologyMap_sphereSkeletonPairIso_cellCubeBasis h k).symm
  rw [hfun]
  exact e.bijective.comp hB

/-- **The suspension of the attaching cycle is the class of the characteristic cube.** For the
sphere `Sⁿ`, `n = m + 2`, the homology suspension `H_{n-1}(Ω_b Sⁿ; k) ⟶ Hₙ(Sⁿ, {b}; k)` sends the
class of the attaching cycle `x` of the top cell (`TauCeti.sphereAttachingCycle`) to the class of
the characteristic cube (`TauCeti.sphereCubeCycle`): `x` bounds the path cube, whose end points are
the characteristic cube. -/
@[simp]
theorem cubicalHomologySuspension_homologyπ_sphereAttachingCycle :
    (MoorePathFrom.cubicalHomologySuspension Sph (spherePolePoint h) k m).hom
        ((((normalizedCubicalChainComplex k).obj
          (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom
            (sphereAttachingCycle h k)) =
      (((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
        k).homologyπ (m + 2)).hom (sphereCubeCycle h k) := by
  refine (MoorePathFrom.isCubicalRepresentative_cubicalHomologySuspension_of_boundary_eq
    (sphereAttachingCycle h k) (boundary_ofCube_spherePathCube h k)).unique ?_
  -- The end points of the path cube are the characteristic cube.
  have hcube : (MoorePathFrom.endpoint Sph (spherePolePoint h)).comp
      (spherePathCube h : C(Fin (m + 2) → I, MoorePathFrom Sph (spherePolePoint h))) =
        sphereCubeMap h :=
    ContinuousMap.ext fun d ↦ (MoorePathFrom.endpoint_apply _).trans
      ((congrArg MoorePath.target (toMoorePath_spherePathCube h d)).trans
        (target_sphereCubePaths h d))
  have heq := (NormalizedCubicalChain.map_ofCube k (MoorePathFrom.endpoint Sph (spherePolePoint h))
    (spherePathCube h)).trans (congrArg (NormalizedCubicalChain.ofCube Sph k) hcube)
  exact heq ▸ isCubicalRepresentative_ofCube_sphereCubeMap h k

/-- **The homology suspension of the loops of a sphere is bijective in degree `n - 1`.** For the
sphere `Sⁿ`, `n = m + 2`, the homology suspension `H_{n-1}(Ω_b Sⁿ; k) ⟶ Hₙ(Sⁿ, {b}; k)` is a
bijection: both sides are free of rank one, on the class of the attaching cycle and on the class of
the characteristic cube, and the suspension matches the two generators. -/
theorem bijective_cubicalHomologySuspension_sphere :
    Function.Bijective
      (MoorePathFrom.cubicalHomologySuspension Sph (spherePolePoint h) k m).hom := by
  have hcomp : (fun r : k ↦ r • (((TopPair.ofSubset ({spherePolePoint h} :
      Set (TopCat.of Sph))).cubicalChainComplex k).homologyπ (m + 2)).hom (sphereCubeCycle h k)) =
        (MoorePathFrom.cubicalHomologySuspension Sph (spherePolePoint h) k m).hom ∘
          fun r : k ↦ r • (((normalizedCubicalChainComplex k).obj
            (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom
              (sphereAttachingCycle h k) := by
    ext r
    rw [Function.comp_apply, map_smul, cubicalHomologySuspension_homologyπ_sphereAttachingCycle]
  have h₁ := bijective_smul_homologyπ_sphereAttachingCycle h k
  have h₂ := bijective_smul_homologyπ_sphereCubeCycle h k
  rw [hcomp] at h₂
  exact (Function.Bijective.of_comp_iff _ h₁).1 h₂

/-- **The coefficient on the attaching cycle is read off by the suspension.** For an
`(n - 1)`-cycle `z` of the Moore loops of `Sⁿ` at the pole and a scalar `a`, the class of `z` is `a`
times the class of the attaching cycle exactly when its suspension is `a` times the class of the
characteristic cube. -/
theorem homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff
    (z : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).cycles (m + 1)) (a : k) :
    (((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom z =
        a • (((normalizedCubicalChainComplex k).obj
          (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom
            (sphereAttachingCycle h k) ↔
      (MoorePathFrom.cubicalHomologySuspension Sph (spherePolePoint h) k m).hom
          ((((normalizedCubicalChainComplex k).obj
            (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom z) =
        a • (((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
          k).homologyπ (m + 2)).hom (sphereCubeCycle h k) := by
  rw [← cubicalHomologySuspension_homologyπ_sphereAttachingCycle,
    ← map_smul (MoorePathFrom.cubicalHomologySuspension Sph (spherePolePoint h) k m).hom]
  exact (bijective_cubicalHomologySuspension_sphere h k).1.eq_iff.symm

/-- **The coefficient on the attaching cycle is the coordinate of the sweep.** For an
`(n - 1)`-cycle `z` of the Moore loops of `Sⁿ` at the pole and a scalar `a`, the class of `z` is `a`
times the class of the attaching cycle exactly when the sweep of `z`, the end points of the
cone on `z` along the truncation of Moore paths (`TauCeti.MoorePathFrom.endpoint_cone_apply`),
represents `a` times the class of the characteristic cube in `Hₙ(Sⁿ, {b}; k)`. -/
theorem homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff_isCubicalRepresentative
    (z : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).cycles (m + 1)) (a : k) :
    (((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom z =
        a • (((normalizedCubicalChainComplex k).obj
          (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom
            (sphereAttachingCycle h k) ↔
      (TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).IsCubicalRepresentative k
        (NormalizedCubicalChain.map k (MoorePathFrom.endpoint Sph (spherePolePoint h)) (m + 2)
          (NormalizedCubicalChain.cone k MoorePathFrom.truncateHomotopy (m + 1)
            (NormalizedCubicalChain.map k
              (MooreLoopSpace.toMoorePathFrom (b := spherePolePoint h)) (m + 1)
              ((((normalizedCubicalChainComplex k).obj
                (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).iCycles (m + 1)).hom z))))
        (a • (((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
          k).homologyπ (m + 2)).hom (sphereCubeCycle h k)) := by
  have hz := MoorePathFrom.isCubicalRepresentative_cubicalHomologySuspension z
  rw [homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff]
  exact ⟨fun he ↦ he ▸ hz, fun he ↦ hz.unique he⟩

end TauCeti
