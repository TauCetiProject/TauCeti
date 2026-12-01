/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Coproduct
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.EdgeIncidence

/-!
# The cellular differential of a `1`-cell as a transport difference

Let `C ⊆ X` be a relative CW complex with skeleta `Xⁿ` and let `L` be a local coefficient system
on `C`. For a `1`-cell `j` with end points `χⱼ(-1)` and `χⱼ(1)`, the cell is a path
`TauCeti.cellPathIn C j` in `C` from `χⱼ(-1)` to `χⱼ(1)`, along which `L` transports
coefficients by `τⱼ = L.map ⟦cellPathIn C j⟧`.

Read coefficients over the cell through its end point `χⱼ(-1)`: the map
`TauCeti.twistedOneCellChain C L j : L(χⱼ(-1)) ⟶ H₁(X¹, X⁰; L)` transports a coefficient back to
the centre of the cell and pushes it forward along the characteristic map. Then the cellular
differential sends it to the difference of its classes at the two end points,

`d (a ⊗ eⱼ) = [a at χⱼ(-1)] - [τⱼ a at χⱼ(1)]`

(`TauCeti.twistedOneCellChain_comp_twistedCellularDifferential_zero`), where the class in
`H₀(X⁰, X⁻¹; L)` of a coefficient over a point of the `0`-skeleton is
`TauCeti.twistedZeroCellChain`. With constant coefficients this is the boundary
`χⱼ(-1) - χⱼ(1)` of the cell. It restates
`TauCeti.twistedHomologyMap_characteristicCellPairMap_comp_twistedCellularDifferential_zero`,
whose transports are taken in the pulled-back system on the disk, in terms of `L` and the path of
the cell in `C`.

The maps `TauCeti.twistedOneCellChain C L j` exhibit `H₁(X¹, X⁰; L)` as the direct sum of the
fibres `L(χⱼ(-1))` over the `1`-cells (`TauCeti.isColimitCofanTwistedOneCellChain`). When the cell
is a loop, `χⱼ(-1) = χⱼ(1)`, the transport `τⱼ` is the monodromy of `L` around it and the
differential is `𝟙 - τⱼ`
(`TauCeti.eqToHom_comp_twistedOneCellChain_comp_twistedCellularDifferential_zero`); this gives the
cellular complex of the circle with local coefficients
(`TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.WedgeCircles`).

## Main definitions

* `TauCeti.cellPathIn C j`: the path of the `1`-cell `j` in `C`.
* `TauCeti.twistedZeroCellChain C L x hx`: the class in `H₀(X⁰, X⁻¹; L)` of a coefficient over a
  point `x` of the `0`-skeleton.
* `TauCeti.twistedOneCellChain C L j`: a coefficient over the end point `χⱼ(-1)`, read as a
  cellular `1`-chain on the cell `j`.
* `TauCeti.isColimitCofanTwistedOneCellChain`: the cellular `1`-chains are the direct sum of these
  fibres.

## Main results

* `TauCeti.twistedOneCellChain_comp_twistedCellularDifferential_zero`: the cellular differential
  of a `1`-cell is the transport difference along the cell.
* `TauCeti.eqToHom_comp_twistedOneCellChain_comp_twistedCellularDifferential_zero`: the cellular
  differential of a loop is `𝟙` minus the monodromy around it.
* `TauCeti.isIso_twistedZeroCellChain_zeroCellCenter`, `TauCeti.isIso_twistedOneCellChain`: with a
  single cell, the chain groups in degrees `0` and `1` are the fibres of `L`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H (homology with local coefficients).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

variable {R : Type u} [Ring R]

section Path

variable {X : Type w} [TopologicalSpace X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The points `χⱼ(c)`, `|c| ≤ 1`, of the closed `1`-cell `j` lie in `C`; among them are its end
points `χⱼ(∓1)`. -/
lemma map_const_mem_complex (j : cell C 1) (c : ℝ) (hc : |c| ≤ 1) :
    map 1 j (fun _ ↦ c) ∈ C :=
  closedCell_subset_complex 1 j ⟨_, by
    rwa [mem_closedBall_zero_iff, pi_norm_const, Real.norm_eq_abs], rfl⟩

/-- **The path of a `1`-cell in `C`**: the characteristic map of `j` read on `[-1, 1]`, from the end
point `χⱼ(-1)` to the end point `χⱼ(1)`. Its image in `X` is `TauCeti.cellPath C j`. -/
def cellPathIn (j : cell C 1) :
    Path (⟨map 1 j fun _ ↦ -1, map_const_mem_complex C j (-1) (by norm_num)⟩ : C)
      ⟨map 1 j fun _ ↦ 1, map_const_mem_complex C j 1 (by norm_num)⟩ where
  toFun t := ⟨map 1 j fun _ ↦ 2 * (t : ℝ) - 1,
    map_const_mem_complex C j _ (unitInterval.abs_two_mul_sub_one_le_one t)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [show (fun t : unitInterval ↦ map 1 j fun _ ↦ 2 * (t : ℝ) - 1) = cellPath C j from
      funext fun t ↦ (cellPath_apply j t).symm]
    exact (cellPath C j).continuous
  source' := Subtype.ext (by norm_num)
  target' := Subtype.ext (by norm_num)

@[simp]
lemma coe_cellPathIn_apply (j : cell C 1) (t : unitInterval) :
    (cellPathIn C j t : X) = cellPath C j t :=
  (cellPath_apply j t).symm

end Path

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C))

/-! ### The characteristic map of a `1`-cell into `C` -/

section CharacteristicMap

/-- The characteristic map of an `n`-cell, as a continuous map from the disk to `C`. -/
private def characteristicCellMapIn {n : ℕ} (j : cell C n) :
    C(TopCat.disk.{w} n, TopCat.of C) :=
  (ContinuousMap.inclusion (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex).comp
    (TopPair.Hom.fst (characteristicCellPairMap C j)).hom

/-- Along the characteristic map of a `1`-cell, the pulled-back local system acts by `L` on the
image path classes in `C`. -/
private lemma map_pullback_characteristicCellPairMap (j : cell C 1)
    {x y : FundamentalGroupoid (TopCat.disk.{w} 1)} (δ : x ⟶ y) :
    ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
        (skeletonSystem C L (1 + 1))).map δ =
      L.map ((FundamentalGroupoid.map (characteristicCellMapIn C j)).map δ) := by
  -- Both sides are transport along the same path of `C`, once the pullbacks are unfolded.
  induction δ using Path.Homotopic.Quotient.ind with | mk γ => rfl

/-- The characteristic map of a `1`-cell sends `-e₀` to the end point `χⱼ(-1)`. -/
private lemma characteristicCellMapIn_sphereMinus (j : cell C 1) :
    characteristicCellMapIn C j ((diskBoundaryPair.{w} 1).map sphereMinus) =
      ⟨map 1 j fun _ ↦ -1, map_const_mem_complex C j (-1) (by norm_num)⟩ :=
  Subtype.ext (characteristicCellMap_sphereMinus C j)

/-- The characteristic map of a `1`-cell sends `e₀` to the end point `χⱼ(1)`. -/
private lemma characteristicCellMapIn_spherePlus (j : cell C 1) :
    characteristicCellMapIn C j ((diskBoundaryPair.{w} 1).map spherePlus) =
      ⟨map 1 j fun _ ↦ 1, map_const_mem_complex C j 1 (by norm_num)⟩ :=
  Subtype.ext (characteristicCellMap_spherePlus C j)

/-- Through the characteristic map of a `1`-cell into `C`, a path class in `D¹` between the poles
is the class of the path of the cell. -/
private lemma map_characteristicCellMapIn_eq_cellPathIn (j : cell C 1)
    (δ : FundamentalGroupoid.mk ((diskBoundaryPair.{w} 1).map sphereMinus) ⟶
      FundamentalGroupoid.mk ((diskBoundaryPair.{w} 1).map spherePlus)) :
    (FundamentalGroupoid.map (characteristicCellMapIn C j)).map δ =
      eqToHom (congrArg FundamentalGroupoid.mk (characteristicCellMapIn_sphereMinus C j)) ≫
        (Path.Homotopic.Quotient.mk (cellPathIn C j) : FundamentalGroupoid.mk _ ⟶
          FundamentalGroupoid.mk _) ≫
        eqToHom
          (congrArg FundamentalGroupoid.mk (characteristicCellMapIn_spherePlus C j).symm) := by
  obtain rfl : δ = Path.Homotopic.Quotient.mk diskSegment :=
    Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _
  have hpath : diskSegment.map (characteristicCellMapIn C j).continuous =
      (cellPathIn C j).cast (characteristicCellMapIn_sphereMinus C j)
        (characteristicCellMapIn_spherePlus C j) := by
    ext t
    exact (characteristicCellMap_one_apply C j _).trans
      (congrArg (fun a ↦ map 1 j fun _ ↦ a) (diskSegment_coord t))
  exact (congrArg Path.Homotopic.Quotient.mk hpath).trans
    (FundamentalGroupoid.conj_eqToHom (p := Path.Homotopic.Quotient.mk (cellPathIn C j)) _ _).symm

/-- A path class in `D¹` from the centre to a point. -/
private def diskPathClass (x : TopCat.disk.{w} 1) :
    FundamentalGroupoid.mk (diskCenter.{w} 1) ⟶ FundamentalGroupoid.mk x :=
  Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)

/-- In `C`, transport from the image of the centre of `D¹` to `χⱼ(-1)`, followed by the path of
the cell, is transport from the image of the centre to `χⱼ(1)`. -/
private lemma map_diskPathClass_comp_cellPathIn (j : cell C 1) :
    (FundamentalGroupoid.map (characteristicCellMapIn C j)).map
        (diskPathClass ((diskBoundaryPair.{w} 1).map sphereMinus)) ≫
      eqToHom (congrArg FundamentalGroupoid.mk (characteristicCellMapIn_sphereMinus C j)) ≫
        (Path.Homotopic.Quotient.mk (cellPathIn C j) : FundamentalGroupoid.mk _ ⟶
          FundamentalGroupoid.mk _) =
      (FundamentalGroupoid.map (characteristicCellMapIn C j)).map
          (diskPathClass ((diskBoundaryPair.{w} 1).map spherePlus)) ≫
        eqToHom (congrArg FundamentalGroupoid.mk (characteristicCellMapIn_spherePlus C j)) := by
  -- In the simply connected `D¹`, the class from the centre to `e₀` passes through `-e₀`.
  have hδ : diskPathClass ((diskBoundaryPair.{w} 1).map spherePlus) =
      diskPathClass ((diskBoundaryPair.{w} 1).map sphereMinus) ≫
        Path.Homotopic.Quotient.mk diskSegment :=
    Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _
  rw [hδ, Functor.map_comp]
  -- The remaining identity is stated at points of `S⁰` read in `D¹`, which instance-level
  -- rewriting does not see through, so it is assembled by unification.
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.symm ?_)
  refine (congrArg (· ≫ eqToHom _) (map_characteristicCellMapIn_eq_cellPathIn C j
    (Path.Homotopic.Quotient.mk diskSegment))).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _))))

end CharacteristicMap

/-! ### The edge formula -/

section Edge

/-- **The class of a coefficient over a point `x` of the `0`-skeleton** in the cellular chain
group `H₀(X⁰, X⁻¹; L)`. -/
def twistedZeroCellChain (x : C) (hx : (x : X) ∈ (skeletonLT C ((1 : ℕ) : ℕ∞) : Set X)) :
    L.obj (FundamentalGroupoid.mk x) ⟶ twistedCellularChainGroup C L 0 :=
  LocalCoefficientSystem.ιTwistedHomology₀ (skeletonSystem C L 1) ⟨x, hx⟩ ≫
    (skeletonPair C 0).twistedHomologyπ (skeletonSystem C L (0 + 1)) 0

lemma twistedZeroCellChain_def (x : C) (hx : (x : X) ∈ (skeletonLT C ((1 : ℕ) : ℕ∞) : Set X)) :
    twistedZeroCellChain C L x hx =
      LocalCoefficientSystem.ιTwistedHomology₀ (skeletonSystem C L 1) ⟨x, hx⟩ ≫
        (skeletonPair C 0).twistedHomologyπ (skeletonSystem C L (0 + 1)) 0 :=
  (rfl)

/-- The identification of the fibre of the pulled-back local system at the centre of `D¹` with
the fibre of `L` over the end point `χⱼ(-1)` of a `1`-cell, by transport along the cell from the
centre to `-e₀`. -/
private def cellCentreIso (j : cell C 1) :
    ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
        (skeletonSystem C L (1 + 1))).obj (FundamentalGroupoid.mk (diskCenter.{w} 1)) ≅
      L.obj (FundamentalGroupoid.mk
        ⟨map 1 j fun _ ↦ -1, map_const_mem_complex C j (-1) (by norm_num)⟩) :=
  L.mapIso ((Groupoid.isoEquivHom _ _).symm
    ((FundamentalGroupoid.map (characteristicCellMapIn C j)).map
        (diskPathClass ((diskBoundaryPair.{w} 1).map sphereMinus)) ≫
      eqToHom (congrArg FundamentalGroupoid.mk (characteristicCellMapIn_sphereMinus C j))))

private lemma cellCentreIso_hom (j : cell C 1) :
    (cellCentreIso C L j).hom =
      L.map ((FundamentalGroupoid.map (characteristicCellMapIn C j)).map
          (diskPathClass ((diskBoundaryPair.{w} 1).map sphereMinus)) ≫
        eqToHom (congrArg FundamentalGroupoid.mk (characteristicCellMapIn_sphereMinus C j))) :=
  (rfl)

/-- **A coefficient over the end point `χⱼ(-1)` of a `1`-cell `j`, as a cellular `1`-chain.** It is
transported back along the cell to its centre and pushed forward along the characteristic map
`(D¹, S⁰) ⟶ (X¹, X⁰)`, through `H₁(D¹, S⁰; χⱼ*L) ≅ L(χⱼ(0))`. -/
def twistedOneCellChain (j : cell C 1) :
    L.obj (FundamentalGroupoid.mk
        ⟨map 1 j fun _ ↦ -1, map_const_mem_complex C j (-1) (by norm_num)⟩) ⟶
      twistedCellularChainGroup C L 1 :=
  (cellCentreIso C L j).inv ≫
    (twistedHomologyDiskBoundaryPairIso 1 ((LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
        (skeletonSystem C L (1 + 1)))).inv ≫
    TopPair.twistedHomologyMap (characteristicCellPairMap C j) (skeletonSystem C L (1 + 1)) 1

private lemma twistedOneCellChain_def (j : cell C 1) :
    twistedOneCellChain C L j =
      (cellCentreIso C L j).inv ≫
        (twistedHomologyDiskBoundaryPairIso 1 ((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
            (skeletonSystem C L (1 + 1)))).inv ≫
        TopPair.twistedHomologyMap (characteristicCellPairMap C j) (skeletonSystem C L (1 + 1)) 1 :=
  (rfl)

/-- **One end point of the edge formula.** A term of the cellular differential of a `1`-cell `j`,
at an end point `s` of `D¹` that the characteristic map sends to the point `y` of the
`0`-skeleton, is transport in `C` along the image of the path class from the centre, followed by
the class of the coefficient over `y`. -/
private lemma pullback_map_comp_ιTwistedHomology₀_eq (j : cell C 1) (s : TopCat.diskBoundary.{w} 1)
    (x : C) (hx : (x : X) ∈ (skeletonLT C ((1 : ℕ) : ℕ∞) : Set X))
    (hy : characteristicCellMapIn C j ((diskBoundaryPair.{w} 1).map s) = x)
    (δ : FundamentalGroupoid.mk (diskCenter.{w} 1) ⟶
      FundamentalGroupoid.mk ((diskBoundaryPair.{w} 1).map s)) :
    ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
          (skeletonSystem C L (1 + 1))).map δ ≫
        (TopPair.subspaceSystemPullbackIso (characteristicCellPairMap C j)
          (skeletonSystem C L (1 + 1))).hom.app (FundamentalGroupoid.mk s) ≫
        LocalCoefficientSystem.ιTwistedHomology₀ (skeletonSystem C L 1)
            (TopPair.Hom.snd (characteristicCellPairMap C j) s) ≫
          (skeletonPair C 0).twistedHomologyπ _ 0 =
      L.map ((FundamentalGroupoid.map (characteristicCellMapIn C j)).map δ ≫
          eqToHom (congrArg FundamentalGroupoid.mk hy)) ≫
        twistedZeroCellChain C L x hx := by
  have hs : TopPair.Hom.snd (characteristicCellPairMap C j) s = ⟨x, hx⟩ :=
    Subtype.ext ((congrArg Subtype.val
      (TopPair.Hom.w_apply (characteristicCellPairMap C j) s)).trans (congrArg Subtype.val hy))
  rw [map_pullback_characteristicCellPairMap, twistedZeroCellChain_def]
  -- The pulled-back systems on `D¹` and `S⁰` are presented on the spaces of the disk pair and the
  -- subspace system on the `0`-skeleton is `skeletonSystem C L 1` only up to unfolding, so the
  -- goal is not type-correct at reducible transparency and the fibrewise lemmas are matched by
  -- `erw`.
  erw [Functor.map_comp_assoc, eqToHom_map, TopPair.subspaceSystemPullbackIso_hom_app,
    ← LocalCoefficientSystem.eqToHom_comp_ιTwistedHomology₀ _ hs]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (eqToHom_trans_assoc _ _ _))

/-- **The cellular differential of a `1`-cell with local coefficients is the transport difference
along the cell.** A coefficient `a` over the end point `χⱼ(-1)` of the `1`-cell `j`, read as a
cellular `1`-chain, has boundary the class of `a` at `χⱼ(-1)` minus the class at `χⱼ(1)` of its
transport `τⱼ a` along the path of the cell. -/
theorem twistedOneCellChain_comp_twistedCellularDifferential_zero (j : cell C 1) :
    twistedOneCellChain C L j ≫ twistedCellularDifferential C L 0 =
      twistedZeroCellChain C L _ (map_mem_skeletonLT_one C j (by norm_num)) -
        L.map (Path.Homotopic.Quotient.mk (cellPathIn C j)) ≫
          twistedZeroCellChain C L _ (map_mem_skeletonLT_one C j (by norm_num)) := by
  rw [twistedOneCellChain_def, Category.assoc, Category.assoc,
    twistedHomologyMap_characteristicCellPairMap_comp_twistedCellularDifferential_zero C L j
      (diskPathClass _) (diskPathClass _),
    pullback_map_comp_ιTwistedHomology₀_eq C L j sphereMinus _
      (map_mem_skeletonLT_one C j (by norm_num)) (characteristicCellMapIn_sphereMinus C j),
    pullback_map_comp_ιTwistedHomology₀_eq C L j spherePlus _
      (map_mem_skeletonLT_one C j (by norm_num)) (characteristicCellMapIn_spherePlus C j),
    ← map_diskPathClass_comp_cellPathIn, ← Category.assoc, ← cellCentreIso_hom, Functor.map_comp,
    ← cellCentreIso_hom]
  -- The implicit objects of the goal still mention the pulled-back system on the disk pair, which
  -- is not type-correct at instance transparency, so `rw` cannot see the composites; `erw`
  -- rewrites at default transparency.
  erw [Preadditive.comp_sub, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id_assoc]

/-- The class of a coefficient depends only on the point: identifying the fibres over two equal
points does not change its class in `H₀(X⁰, X⁻¹; L)`. -/
@[reassoc]
lemma eqToHom_comp_twistedZeroCellChain {x y : C} (h : x = y)
    (hx : (x : X) ∈ (skeletonLT C ((1 : ℕ) : ℕ∞) : Set X))
    (hy : (y : X) ∈ (skeletonLT C ((1 : ℕ) : ℕ∞) : Set X)) :
    eqToHom (congrArg (fun z : C ↦ L.obj (FundamentalGroupoid.mk z)) h) ≫
        twistedZeroCellChain C L y hy =
      twistedZeroCellChain C L x hx := by
  subst h
  exact Category.id_comp _

/-- **The cellular differential of a loop.** If both end points of a `1`-cell `j` are the point
`x` of the `0`-skeleton, then a coefficient `a` over `x`, read as a cellular `1`-chain on `j`, has
boundary the class at `x` of `a - T a`, where `T` is the monodromy of `L` around the loop
`TauCeti.cellPathIn C j`. -/
theorem eqToHom_comp_twistedOneCellChain_comp_twistedCellularDifferential_zero (j : cell C 1)
    (x : C) (hx : (x : X) ∈ (skeletonLT C ((1 : ℕ) : ℕ∞) : Set X))
    (hm : map 1 j (fun _ ↦ -1) = (x : X)) (hp : map 1 j (fun _ ↦ 1) = (x : X)) :
    eqToHom (congrArg (fun z : C ↦ L.obj (FundamentalGroupoid.mk z)) (Subtype.ext hm).symm) ≫
        twistedOneCellChain C L j ≫ twistedCellularDifferential C L 0 =
      (𝟙 _ - L.map (Path.Homotopic.Quotient.mk ((cellPathIn C j).cast
          (Subtype.ext hm).symm (Subtype.ext hp).symm))) ≫
        twistedZeroCellChain C L x hx := by
  rw [twistedOneCellChain_comp_twistedCellularDifferential_zero, Preadditive.comp_sub,
    Preadditive.sub_comp, eqToHom_comp_twistedZeroCellChain C L (Subtype.ext hm).symm hx,
    Category.id_comp, ← eqToHom_comp_twistedZeroCellChain C L
      (Subtype.ext hp : (⟨_, map_const_mem_complex C j 1 (by norm_num)⟩ : C) = x) _ hx,
    Path.Homotopic.Quotient.mk_cast, ← FundamentalGroupoid.conj_eqToHom, Functor.map_comp,
    Functor.map_comp, eqToHom_map, eqToHom_map, Category.assoc, Category.assoc]

/-! ### Complexes with a single cell -/

/-- With a single `0`-cell `k`, the class of a coefficient over its centre is an isomorphism onto
`H₀(X⁰, X⁻¹; L)`. -/
instance isIso_twistedZeroCellChain_zeroCellCenter [Unique (cell C 0)] (k : cell C 0) :
    IsIso (twistedZeroCellChain C L (ContinuousMap.inclusion
      (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex (zeroCellCenter C k))
        (zeroCellCenter C k).property) :=
  (isColimitCofanιTwistedHomology₀ZeroCellCenter C L).isIso_ι_app_of_isTerminal ⟨k⟩
    (IsTerminal.ofUniqueHom (fun _ ↦ Discrete.eqToHom (Subsingleton.elim _ _))
      fun _ _ ↦ Subsingleton.elim _ _)

/-- **The cellular `1`-chains with local coefficients are the coproduct of the fibres over the
tails of the `1`-cells.** The maps `TauCeti.twistedOneCellChain C L j` exhibit `H₁(X¹, X⁰; L)` as
the coproduct of the fibres `L(χⱼ(-1))`. -/
def isColimitCofanTwistedOneCellChain :
    IsColimit (Cofan.mk (twistedCellularChainGroup C L 1) (twistedOneCellChain C L)) :=
  ((IsColimit.precomposeHomEquiv (Discrete.natIso fun j ↦ (cellCentreIso C L j.as).symm ≪≫
      (twistedHomologyDiskBoundaryPairIso 1 _).symm) _).symm
    (isColimitCofanTwistedHomologyMapCharacteristicCellPairMap C L 1)).ofIsoColimit
    (Cofan.ext (Iso.refl _) fun _ ↦ (Category.comp_id _).trans (Category.assoc _ _ _))

/-- With a single `1`-cell `j`, reading coefficients over `χⱼ(-1)` as cellular `1`-chains is an
isomorphism onto `H₁(X¹, X⁰; L)`. -/
instance isIso_twistedOneCellChain [Unique (cell C 1)] (j : cell C 1) :
    IsIso (twistedOneCellChain C L j) :=
  (isColimitCofanTwistedOneCellChain C L).isIso_ι_app_of_isTerminal ⟨j⟩
    (IsTerminal.ofUniqueHom (fun _ ↦ Discrete.eqToHom (Subsingleton.elim _ _))
      fun _ _ ↦ Subsingleton.elim _ _)

end Edge

end TauCeti
