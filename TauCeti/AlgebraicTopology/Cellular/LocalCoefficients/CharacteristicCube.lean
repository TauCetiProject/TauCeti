/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.CharacteristicCube
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Coproduct
public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Comparison.Cube
import TauCeti.CategoryTheory.ConcreteCategory.Basic

/-!
# The characteristic cube of a cell with a coefficient

Let `C` be a relative CW complex with skeleta `Xⁿ` and `L` a local coefficient system on `C`. The
characteristic map of an `(m + 1)`-cell `j`, read on the cube, is the characteristic cube `χⱼ`
(`TauCeti.characteristicCube`). It sends the boundary of the cube into `Xᵐ`, so with a coefficient
`a` in the fibre of `L` over the image of the origin of the cube it is a relative cycle of the
cubical chains of `(Xᵐ⁺¹, Xᵐ)` with coefficients in `L` (`TopPair.twistedCubicalCycleOfCube`).

The cellular chain group with local coefficients `Hₘ₊₁(Xᵐ⁺¹, Xᵐ; L)` is the coproduct of the
fibres of `L` over the centres `χⱼ(0)` of the cells (`TauCeti.twistedCellularChainGroupIso`). Read
in relative singular homology with local coefficients, the class of `χⱼ` with coefficient `a` is
`(-1) ^ ((m + 1) choose 2)` times `a`, transported to the centre of the cell along the image of a
path of the cube (`TauCeti.characteristicCubeCenterPath`), in the summand of `j`
(`TauCeti.twistedCubicalSingularHomologyIso_hom_homologyπ_characteristicCube`).
This is the local-coefficient form of
`TauCeti.singularCubicalHomologyIso_inv_eq_neg_one_pow_smul_cellularChainBasis`, with the same
sign.

The proof pushes forward the computation on the cube pair
(`TauCeti.twistedCubicalSingularHomologyIso_hom_homologyπ_upCube`) along
the characteristic cube, read as a map of pairs. Composed with the identification of the
Euclidean disk pair with the cube pair, the characteristic cube is the characteristic map of the
cell (`TauCeti.diskBoundaryPairToCube_comp_cubeBoundaryPairHom`), through which the inverse of
`TauCeti.twistedCellularChainGroupIso` acts on the summand of `j`
(`TauCeti.ι_twistedCellularChainGroupIso_inv`).

So a cubical chain with local coefficients whose boundary lies over the lower skeleton, such as a
twisted base chain of Brown's model, can be read in the cellular chains with local coefficients
through its characteristic cubes.

## Main definitions

* `TauCeti.characteristicCubeCenterPath C n j`: the path class from the image of the origin of the
  characteristic cube of `j` to the centre of `j`.

## Main results

* `TauCeti.twistedCubicalSingularHomologyIso_hom_homologyπ_characteristicCube`:
  the characteristic cube with a coefficient is a signed cellular chain with local coefficients.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.2 (the cellular chain complex) and Section 3.H
  (local coefficients).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex TopPair TauCeti.LocalCoefficientSystem

universe u

namespace TauCeti

variable {R : Type u} [Ring R] {m : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X}
  {C : Set X} [RelCWComplex C D]

/-- The change of coefficients along `θ` of the class `TauCeti.twistedHomologyDiskBoundaryPairIso`
attaches to `x` is the class it attaches to `θ x`: the elementwise form of
`TauCeti.twistedHomologyDiskBoundaryPairIso_inv_naturality`, in the direction used below. -/
private lemma twistedHomologyCoefficientMap_twistedHomologyDiskBoundaryPairIso_inv_apply {n : ℕ}
    {K K' : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst} (θ : K ⟶ K')
    (x : K.obj (FundamentalGroupoid.mk (diskCenter n))) :
    (diskBoundaryPair.{u} n).twistedHomologyCoefficientMap θ n
        ((twistedHomologyDiskBoundaryPairIso n K).inv x) =
      (twistedHomologyDiskBoundaryPairIso n K').inv (θ.app _ x) := by
  have h := ConcreteCategory.congr_hom (twistedHomologyDiskBoundaryPairIso_inv_naturality n θ) x
  simp only [ConcreteCategory.comp_apply] at h
  exact h.symm

/-- The fibre of `L` over the image of the origin of the characteristic cube of `j`, read through
the characteristic cube as a map of pairs `(Iᵐ⁺¹, ∂Iᵐ⁺¹) ⟶ (Xᵐ⁺¹, Xᵐ)`. -/
private lemma skeletonSystem_obj_characteristicCube_eq (L : LocalCoefficientSystem.{u, u, u} R
    (TopCat.of C)) (j : cell C (m + 1)) :
    (skeletonSystem C L (m + 1 + 1)).obj
        (FundamentalGroupoid.mk (characteristicCube C (m + 1) j 0)) =
      ((LocalCoefficientSystem.pullback (Hom.fst (cubeBoundaryPairHom
        (characteristicCube C (m + 1) j) (mapsTo_characteristicCube_boundary (m + 1) j))).hom).obj
          (skeletonSystem C L (m + 1 + 1))).obj (FundamentalGroupoid.mk (upCube.{u} (m + 1) 0)) :=
  congrArg (fun z ↦ (skeletonSystem C L (m + 1 + 1)).obj (FundamentalGroupoid.mk z))
    (cubeBoundaryPairHom_fst_apply _ _ _).symm

/-- The class of the characteristic cube with a coefficient is the image along the characteristic
cube, read as a map of pairs, of the class of the identity cube with that coefficient. -/
private theorem twistedCubicalSingularHomologyIso_hom_characteristicCube_eq
    (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of C)) (j : cell C (m + 1))
    (a : (skeletonSystem C L (m + 1 + 1)).obj
      (FundamentalGroupoid.mk (characteristicCube C (m + 1) j 0)))
    (q : FundamentalGroupoid.mk (upCube.{u} (m + 1) 0) ⟶ FundamentalGroupoid.mk
      ((TopPair.Hom.fst (diskBoundaryPairToCube.{u} (m + 1))) (diskCenter (m + 1)))) :
    ((skeletonPair C (m + 1)).twistedCubicalSingularHomologyIso (skeletonSystem C L (m + 1 + 1))
      (m + 1)).hom (((skeletonPair C (m + 1)).twistedCubicalChainComplex _).homologyπ (m + 1)
        (twistedCubicalCycleOfCube (characteristicCube C (m + 1) j)
          (mapsTo_characteristicCube_boundary (m + 1) j) a)) =
      (-1 : R) ^ (m + 1).choose 2 •
        twistedHomologyMap (cubeBoundaryPairHom (characteristicCube C (m + 1) j)
            (mapsTo_characteristicCube_boundary (m + 1) j)) (skeletonSystem C L (m + 1 + 1)) (m + 1)
          (twistedHomologyMap (diskBoundaryPairToCube.{u} (m + 1)) _ (m + 1)
            ((twistedHomologyDiskBoundaryPairIso (m + 1) _).inv
              (((LocalCoefficientSystem.pullback (Hom.fst (cubeBoundaryPairHom
                (characteristicCube C (m + 1) j)
                (mapsTo_characteristicCube_boundary (m + 1) j))).hom).obj
                  (skeletonSystem C L (m + 1 + 1))).map q
                    (eqToHom (skeletonSystem_obj_characteristicCube_eq L j) a)))) := by
  -- The characteristic cube is the image of the identity cube under the map of pairs it defines.
  have hcid : (Hom.fst (cubeBoundaryPairHom (characteristicCube C (m + 1) j)
      (mapsTo_characteristicCube_boundary (m + 1) j))).hom.comp (upCube.{u} (m + 1)) =
        characteristicCube C (m + 1) j :=
    ContinuousMap.ext fun _ ↦ cubeBoundaryPairHom_fst_apply _ _ _
  have hcyc := (cyclesMap_twistedCubicalChainComplexMap_twistedCubicalCycleOfCube
    (cubeBoundaryPairHom (characteristicCube C (m + 1) j)
      (mapsTo_characteristicCube_boundary (m + 1) j)) (skeletonSystem C L (m + 1 + 1))
    (upCube.{u} (m + 1)) (mapsTo_upCube_boundary (m + 1))
    (by rw [hcid]; exact mapsTo_characteristicCube_boundary (m + 1) j)
    (eqToHom (skeletonSystem_obj_characteristicCube_eq L j) a)).trans
      (twistedCubicalCycleOfCube_congr (hc' := mapsTo_characteristicCube_boundary (m + 1) j) hcid
        (eqToHom_apply_heq _ a))
  refine (congrArg _ (congrArg _ hcyc.symm)).trans ?_
  have hπ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (twistedCubicalChainComplexMap (cubeBoundaryPairHom (characteristicCube C (m + 1) j)
      (mapsTo_characteristicCube_boundary (m + 1) j)) (skeletonSystem C L (m + 1 + 1))) (m + 1))
    (twistedCubicalCycleOfCube (upCube.{u} (m + 1)) (mapsTo_upCube_boundary (m + 1))
      (eqToHom (skeletonSystem_obj_characteristicCube_eq L j) a))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
  have hmap := ConcreteCategory.congr_hom
    (TopPair.twistedCubicalSingularHomologyIso_hom_naturality_map (cubeBoundaryPairHom
      (characteristicCube C (m + 1) j) (mapsTo_characteristicCube_boundary (m + 1) j))
      (skeletonSystem C L (m + 1 + 1)) (m + 1))
    (((cubeBoundaryPair.{u} (m + 1)).twistedCubicalChainComplex _).homologyπ (m + 1)
      (twistedCubicalCycleOfCube (upCube.{u} (m + 1)) (mapsTo_upCube_boundary (m + 1))
        (eqToHom (skeletonSystem_obj_characteristicCube_eq L j) a)))
  rw [← hπ, ← ConcreteCategory.comp_apply]
  refine hmap.trans ?_
  rw [ConcreteCategory.comp_apply]
  -- The cube is a cube of the model only up to unfolding the cube pair, so the computation on the
  -- cube pair is applied as a term.
  exact (congrArg (TopPair.twistedHomologyMap (cubeBoundaryPairHom
      (characteristicCube C (m + 1) j) (mapsTo_characteristicCube_boundary (m + 1) j))
      (skeletonSystem C L (m + 1 + 1)) (m + 1))
    (twistedCubicalSingularHomologyIso_hom_homologyπ_upCube
      ((LocalCoefficientSystem.pullback (Hom.fst (cubeBoundaryPairHom
      (characteristicCube C (m + 1) j) (mapsTo_characteristicCube_boundary (m + 1) j))).hom).obj
        (skeletonSystem C L (m + 1 + 1))) _ q)).trans (map_smul _ _ _)

/-- The image along the characteristic cube, read as a map of pairs, of the path class of the cube
from its origin to the point over the centre of the disk is the path class inside the
characteristic cube, up to the identification of their end points. -/
private lemma map_default_heq_pathClass_characteristicCube (j : cell C (m + 1)) :
    (FundamentalGroupoid.map (Hom.fst (cubeBoundaryPairHom
      (characteristicCube C (m + 1) j) (mapsTo_characteristicCube_boundary (m + 1) j))).hom).map
        (default : FundamentalGroupoid.mk (upCube.{u} (m + 1) 0) ⟶ FundamentalGroupoid.mk
          ((TopPair.Hom.fst (diskBoundaryPairToCube.{u} (m + 1))) (diskCenter (m + 1)))) ≍
      (characteristicCube C (m + 1) j).pathClass 0 (diskHomeomorphCube.{u} (m + 1)
        (diskCenter.{u} (m + 1))) := by
  let f := Hom.fst (cubeBoundaryPairHom (characteristicCube C (m + 1) j)
    (mapsTo_characteristicCube_boundary (m + 1) j))
  let c₀ := diskHomeomorphCube.{u} (m + 1) (diskCenter.{u} (m + 1))
  -- The disk centre lies over the point `c₀` of the cube.
  have hy : FundamentalGroupoid.mk ((TopPair.Hom.fst (diskBoundaryPairToCube.{u} (m + 1)))
      (diskCenter (m + 1))) = FundamentalGroupoid.mk (upCube.{u} (m + 1) c₀) :=
    congrArg FundamentalGroupoid.mk (ULift.ext (diskBoundaryPairToCube_fst_apply_down _))
  -- The cube is simply connected, and the characteristic cube is the image of the identity cube.
  have hthin {y y' : FundamentalGroupoid (cubeModel.{u} (m + 1))} (h : y = y')
      (p : FundamentalGroupoid.mk (upCube.{u} (m + 1) 0) ⟶ y)
      (p' : FundamentalGroupoid.mk (upCube.{u} (m + 1) 0) ⟶ y') :
      (FundamentalGroupoid.map f.hom).map p ≍ (FundamentalGroupoid.map f.hom).map p' := by
    subst h
    exact heq_of_eq (congrArg _ (Subsingleton.elim p p'))
  have hcid : f.hom.comp (upCube.{u} (m + 1)) = characteristicCube C (m + 1) j :=
    ContinuousMap.ext fun _ ↦ cubeBoundaryPairHom_fst_apply _ _ _
  have key (g : C(Fin (m + 1) → unitInterval, (skeletonPair C (m + 1)).fst))
      (hg : g = characteristicCube C (m + 1) j) :
      g.pathClass 0 c₀ ≍ (characteristicCube C (m + 1) j).pathClass 0 c₀ := by
    subst hg
    rfl
  exact (hthin hy default ((upCube.{u} (m + 1)).pathClass 0 c₀)).trans
    ((heq_of_eq (ContinuousMap.map_pathClass f.hom (upCube.{u} (m + 1)) 0 c₀)).trans (key _ hcid))

/-- Transporting a coefficient of the characteristic cube along the image of the path class of the
cube from its origin to the point over the centre of the disk is transporting it along the path
class inside the characteristic cube, up to the identification of their end points. -/
private lemma pullback_map_default_heq (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of C))
    (j : cell C (m + 1)) (a : (skeletonSystem C L (m + 1 + 1)).obj
      (FundamentalGroupoid.mk (characteristicCube C (m + 1) j 0))) :
    ((LocalCoefficientSystem.pullback (Hom.fst (cubeBoundaryPairHom
      (characteristicCube C (m + 1) j) (mapsTo_characteristicCube_boundary (m + 1) j))).hom).obj
        (skeletonSystem C L (m + 1 + 1))).map
      (default : FundamentalGroupoid.mk (upCube.{u} (m + 1) 0) ⟶ FundamentalGroupoid.mk
        ((TopPair.Hom.fst (diskBoundaryPairToCube.{u} (m + 1))) (diskCenter (m + 1))))
      (eqToHom (skeletonSystem_obj_characteristicCube_eq L j) a) ≍
    L.map ((FundamentalGroupoid.map (ContinuousMap.inclusion
      (skeletonLT C ((m + 1 + 1 : ℕ) : ℕ∞)).subset_complex)).map
        ((characteristicCube C (m + 1) j).pathClass 0
          (diskHomeomorphCube.{u} (m + 1) (diskCenter.{u} (m + 1))))) a := by
  -- Both paths are images of the same path class of the cube, between equal points.
  have hmap {x x' y y' : FundamentalGroupoid (skeletonPair C (m + 1)).fst} (hx : x = x')
      (hy : y = y') {p : x ⟶ y} {p' : x' ⟶ y'} (hp : p ≍ p') :
      (FundamentalGroupoid.map (ContinuousMap.inclusion
        (skeletonLT C ((m + 1 + 1 : ℕ) : ℕ∞)).subset_complex)).map p ≍
      (FundamentalGroupoid.map (ContinuousMap.inclusion
        (skeletonLT C ((m + 1 + 1 : ℕ) : ℕ∞)).subset_complex)).map p' := by
    subst hx hy
    cases hp
    rfl
  have happ {x x' y y' : FundamentalGroupoid (TopCat.of C)} (hx : x = x') (hy : y = y')
      {p : x ⟶ y} {p' : x' ⟶ y'} (hp : p ≍ p') {b : L.obj x} {b' : L.obj x'} (hb : b ≍ b') :
      L.map p b ≍ L.map p' b' := by
    subst hx hy
    cases hp
    cases hb
    rfl
  have hx : FundamentalGroupoid.mk ((Hom.fst (cubeBoundaryPairHom (characteristicCube C (m + 1) j)
      (mapsTo_characteristicCube_boundary (m + 1) j))) (upCube.{u} (m + 1) 0)) =
        FundamentalGroupoid.mk (characteristicCube C (m + 1) j 0) :=
    congrArg FundamentalGroupoid.mk (cubeBoundaryPairHom_fst_apply _ _ _)
  have hy : FundamentalGroupoid.mk ((Hom.fst (cubeBoundaryPairHom (characteristicCube C (m + 1) j)
      (mapsTo_characteristicCube_boundary (m + 1) j))) ((TopPair.Hom.fst
        (diskBoundaryPairToCube.{u} (m + 1))) (diskCenter (m + 1)))) =
      FundamentalGroupoid.mk (characteristicCube C (m + 1) j
        (diskHomeomorphCube.{u} (m + 1) (diskCenter.{u} (m + 1)))) :=
    congrArg FundamentalGroupoid.mk ((cubeBoundaryPairHom_fst_apply _ _ _).trans
      (congrArg (characteristicCube C (m + 1) j) (diskBoundaryPairToCube_fst_apply_down _)))
  exact happ (congrArg (FundamentalGroupoid.map (ContinuousMap.inclusion
      (skeletonLT C ((m + 1 + 1 : ℕ) : ℕ∞)).subset_complex)).obj hx)
    (congrArg (FundamentalGroupoid.map (ContinuousMap.inclusion
      (skeletonLT C ((m + 1 + 1 : ℕ) : ℕ∞)).subset_complex)).obj hy)
    (hmap hx hy (map_default_heq_pathClass_characteristicCube j)) (eqToHom_apply_heq _ a)

/-- The characteristic cube of a cell sends the point of the cube over the centre of the disk to
the centre `χⱼ(0)` of the cell. -/
lemma coe_characteristicCube_diskHomeomorphCube_diskCenter (n : ℕ) (j : cell C n) :
    (characteristicCube C n j (diskHomeomorphCube.{u} n (diskCenter.{u} n))).val = map n j 0 := by
  rw [coe_characteristicCube_apply, diskHomeomorphCube_apply, Homeomorph.apply_symm_apply,
    coe_diskHomeomorphClosedBall_diskCenter]

variable (C) in
/-- The **path class from the origin of the characteristic cube to the centre of the cell**: the
image in `C` of the path class of the cube `Iⁿ` from its origin to the point over the centre of
the disk, under the characteristic cube of the `n`-cell `j`. It transports a coefficient of the
characteristic cube, which lies over the image of the origin of the cube, to the fibre over the
centre `χⱼ(0)` of the cell, where `TauCeti.twistedCellularChainGroupIso` reads the cellular chains
with local coefficients. -/
def characteristicCubeCenterPath (n : ℕ) (j : cell C n) :
    (FundamentalGroupoid.map (ContinuousMap.inclusion
        (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex)).obj
      (FundamentalGroupoid.mk (characteristicCube C n j 0)) ⟶
    FundamentalGroupoid.mk (X := TopCat.of C)
      ⟨map n j 0, openCell_subset_complex n j (map_zero_mem_openCell n j)⟩ :=
  (FundamentalGroupoid.map (ContinuousMap.inclusion
      (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex)).map
    ((characteristicCube C n j).pathClass 0 (diskHomeomorphCube.{u} n (diskCenter.{u} n))) ≫
  eqToHom (congrArg FundamentalGroupoid.mk
    (Subtype.ext (coe_characteristicCube_diskHomeomorphCube_diskCenter n j)))

/-- **The characteristic cube with a coefficient is a signed cellular chain.** Let `L` be a local
coefficient system on a relative CW complex `C` and `a` a coefficient at the image of the origin
of the characteristic cube of an `(m + 1)`-cell `j`. Read in relative singular homology with local
coefficients, the class of the characteristic cube with coefficient `a` in
`Hₘ₊₁(Xᵐ⁺¹, Xᵐ; L)` is, under the decomposition `TauCeti.twistedCellularChainGroupIso` of the
cellular chain group into one fibre per cell, `(-1) ^ ((m + 1) choose 2)` times the coefficient
`a` transported to the centre of `j` (`TauCeti.characteristicCubeCenterPath`) in the summand of
`j`. -/
theorem twistedCubicalSingularHomologyIso_hom_homologyπ_characteristicCube
    (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of C)) (j : cell C (m + 1))
    (a : (skeletonSystem C L (m + 1 + 1)).obj
      (FundamentalGroupoid.mk (characteristicCube C (m + 1) j 0))) :
    ((skeletonPair C (m + 1)).twistedCubicalSingularHomologyIso (skeletonSystem C L (m + 1 + 1))
      (m + 1)).hom (((skeletonPair C (m + 1)).twistedCubicalChainComplex _).homologyπ (m + 1)
        (twistedCubicalCycleOfCube (characteristicCube C (m + 1) j)
          (mapsTo_characteristicCube_boundary (m + 1) j) a)) =
      (-1 : R) ^ (m + 1).choose 2 • (twistedCellularChainGroupIso C L (m + 1)).inv
        (Sigma.ι (fun j : cell C (m + 1) ↦ L.obj (FundamentalGroupoid.mk
          ⟨map (m + 1) j 0, openCell_subset_complex (m + 1) j (map_zero_mem_openCell (m + 1) j)⟩))
          j (L.map (characteristicCubeCenterPath C (m + 1) j) a)) := by
  rw [twistedCubicalSingularHomologyIso_hom_characteristicCube_eq L j a default]
  refine congrArg ((-1 : R) ^ (m + 1).choose 2 • ·) ?_
  -- Compose the maps of pairs on both sides into the characteristic map of the cell.
  have hL := ConcreteCategory.congr_hom (TopPair.twistedHomologyMap_comp_of_comp_eq
    (diskBoundaryPairToCube.{u} (m + 1)) (cubeBoundaryPairHom (characteristicCube C (m + 1) j)
      (mapsTo_characteristicCube_boundary (m + 1) j)) (skeletonSystem C L (m + 1 + 1))
    (diskBoundaryPairToCube_comp_cubeBoundaryPairHom (m + 1) j) (m + 1))
  have hR := ConcreteCategory.congr_hom (ι_twistedCellularChainGroupIso_inv C L (m + 1) j)
  simp only [ConcreteCategory.comp_apply] at hL hR
  rw [hL, hR]
  -- The three maps of pairs compose to the characteristic map of the cell.
  have hcc := TopPair.twistedHomologyMap_comp_comp
    (TopPair.sigmaι (fun _ : cell C (m + 1) ↦ diskBoundaryPair.{u} (m + 1)) j)
    (sigmaDiskBoundaryPairIso (cell C (m + 1)) (m + 1)).hom (characteristicPairMap C (m + 1))
    (characteristicCellPairMap_def C j).symm (skeletonSystem C L (m + 1 + 1)) (m + 1)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (congrArg (_ ≫ ·) hcc) _).symm
  refine congrArg (TopPair.twistedHomologyMap (characteristicCellPairMap C j)
    (skeletonSystem C L (m + 1 + 1)) (m + 1)) ?_
  -- Move both changes of coefficients past the disk identification.
  refine (twistedHomologyCoefficientMap_twistedHomologyDiskBoundaryPairIso_inv_apply _ _).trans
    (Eq.trans ?_
      (twistedHomologyCoefficientMap_twistedHomologyDiskBoundaryPairIso_inv_apply _ _).symm)
  refine congrArg (twistedHomologyDiskBoundaryPairIso (m + 1) _).inv ?_
  simp only [NatTrans.comp_app, eqToHom_app]
  -- Every remaining coefficient map is an identity or a transport `eqToHom` between fibres over
  -- equal points, so both sides are `a` transported along the image of the path in the cube.
  refine eq_of_heq ((heq_of_eq (ConcreteCategory.comp_apply _ _ _)).trans
    ((eqToHom_apply_heq _ _).trans ?_))
  refine HEq.trans (heq_of_eq (ConcreteCategory.congr_hom
    (TopPair.fstPullbackCompIso_inv_app _ _ _ _) _)) ?_
  refine (heq_of_eq (ConcreteCategory.id_apply _)).trans ?_
  refine HEq.trans ?_ ((heq_of_eq (ConcreteCategory.congr_hom (Category.assoc _ _ _).symm _)).trans
    (((heq_of_eq (ConcreteCategory.comp_apply _ _ _)).trans (eqToHom_apply_heq _ _)).trans
      (heq_of_eq (ConcreteCategory.comp_apply _ _ _)))).symm
  refine HEq.trans ?_ (heq_of_eq (ConcreteCategory.congr_hom
    (TopPair.fstPullbackCompIso_inv_app _ _ _ _) _)).symm
  refine HEq.trans ?_ (heq_of_eq (ConcreteCategory.id_apply _)).symm
  refine HEq.trans ?_ (heq_of_eq (ConcreteCategory.congr_hom
    (LocalCoefficientSystem.pullback_map_app _ _ _) _)).symm
  refine HEq.trans ?_ (heq_of_eq (ConcreteCategory.congr_hom
    (TopPair.fstPullbackCompIso_inv_app _ _ _ _) _)).symm
  refine HEq.trans ?_ (heq_of_eq (ConcreteCategory.id_apply _)).symm
  refine HEq.trans ?_ (eqToHom_apply_heq _ _).symm
  rw [characteristicCubeCenterPath, L.map_comp]
  refine HEq.trans ?_ ((heq_of_eq (ConcreteCategory.congr_hom
    (congrArg (_ ≫ ·) (eqToHom_map L _)) a)).trans
      ((heq_of_eq (ConcreteCategory.comp_apply _ _ _)).trans (eqToHom_apply_heq _ _))).symm
  exact pullback_map_default_heq L j a

end TauCeti
