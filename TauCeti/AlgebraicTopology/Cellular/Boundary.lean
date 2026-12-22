/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Coproduct
public import TauCeti.Topology.CWComplex.Classical.Skeleton.CellMap
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# The cellular boundary on a cell generator

The boundary of an `(n + 1)`-cell is the image of the fundamental class of its boundary sphere
under the attaching map, followed by the quotient to `Hₙ(Xⁿ, Xⁿ⁻¹)`.  The theorem
`TauCeti.ι_cellularChainGroupIso_inv_comp_cellularDifferential` expresses this formula using the
coproduct identification of cellular chains. Its first half,
`TauCeti.ι_cellularChainGroupIso_inv_comp_skeletonPairδ`, says that the connecting morphism
`Hₙ₊₁(Xⁿ⁺¹, Xⁿ) ⟶ Hₙ(Xⁿ)` sends a cell to the image of the sphere under its attaching
map.  Thus computing the differential reduces to computing the maps induced by the attaching
spheres, rather than choosing singular chains representing each cell.

The attaching maps here are restrictions of the characteristic maps, read on Euclidean disks
through the same radial rescaling as the cellular generators.  As a continuous map to `X`, the
characteristic map of one cell is `TauCeti.characteristicCellMap`, and as a map to the complex
`TauCeti.characteristicCellMapIn`; on the `1`-disk it reads a point through its coordinate
(`TauCeti.characteristicCellMap_one_apply`).  The sphere class uses reduced
homology: for a one-cell its boundary is the difference of the two endpoints, not their sum.
Coefficients are objects in an abelian category with coproducts; only the coproduct indexed by
the source cells needs to be exact.

The mathematical source is Hatcher, *Algebraic Topology*, Section 2.2, the cellular boundary
formula.  This file proves its factorization through the attaching map; no identification of
individual matrix entries with integer degrees is asserted here.

As a first consequence, if the boundary sphere of every `(n + 1)`-cell lies in the
`(n - 1)`-skeleton, its class comes from `Hₙ(Xⁿ⁻¹)` and so vanishes in `Hₙ(Xⁿ, Xⁿ⁻¹)`: the
cellular differential leaving degree `n + 1` is zero
(`TauCeti.cellularDifferential_eq_zero_of_cellFrontier_subset`). In particular, all cellular
differentials vanish when every cell is attached along the base
(`TauCeti.cellularChainComplex_d_eq_zero_of_cellFrontier_subset`).

With module coefficients, the same naturality shows that the connecting morphism
`Hₙ₊₁(Xⁿ⁺¹, Xⁿ) ⟶ Hₙ(Xⁿ)` of the skeletal pair takes values in the span of the images of the
attaching maps of the `(n + 1)`-cells (`TauCeti.skeletonPairδ_mem_iSup_range`).
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D]

/-- The characteristic map of one cell, as a map from the Euclidean disk pair to the pair of
consecutive skeleta.  The disk coordinates are rescaled to the sup-norm coordinates of the
classical CW structure. -/
def characteristicCellPairMap {n : ℕ} (j : cell C n) :
    diskBoundaryPair.{w} n ⟶ skeletonPair C n :=
  TopPair.sigmaι (fun _ : cell C n ↦ diskBoundaryPair.{w} n) j ≫
    (sigmaDiskBoundaryPairIso (cell C n) n).hom ≫ characteristicPairMap C n

/-- The characteristic map of one cell is the inclusion of its disk pair into the disjoint union of
the disk pairs of all `n`-cells, followed by the characteristic map of all `n`-cells. -/
lemma characteristicCellPairMap_def {n : ℕ} (j : cell C n) :
    characteristicCellPairMap C j =
      TopPair.sigmaι (fun _ : cell C n ↦ diskBoundaryPair.{w} n) j ≫
        (sigmaDiskBoundaryPairIso (cell C n) n).hom ≫ characteristicPairMap C n :=
  (rfl)

/-- The ambient component of the single-cell pair map is the characteristic map in rescaled
Euclidean coordinates. -/
@[simp]
lemma coe_characteristicCellPairMap_fst_apply {n : ℕ} (j : cell C n)
    (x : TopCat.disk.{w} n) :
    (ConcreteCategory.hom (X := TopCat.disk.{w} n)
      (Y := TopCat.of (skeletonLT C ((n + 1 : ℕ) : ℕ∞)))
      (TopPair.Hom.fst (characteristicCellPairMap C j)) x).val =
      map n j ((EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph x.down) := by
  -- Pair components use the skeletal subspace object, while the evaluation lemmas use its
  -- explicit `TopCat.of` presentation; `erw` identifies these before evaluating composites.
  unfold characteristicCellPairMap
  erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, characteristicPairMap_fst_apply,
    sigmaDiskBoundaryPairIso_hom_fst_apply, TopPair.sigmaι_fst_apply]
  rw [coe_diskHomeomorphClosedBall_apply]

/-- The ambient component of the single-cell pair map is the characteristic map of the cell in the
sup-norm coordinates `TauCeti.diskHomeomorphClosedBall` of the disk. -/
lemma coe_characteristicCellPairMap_fst_apply_eq_map_diskHomeomorphClosedBall {n : ℕ}
    (j : cell C n) (x : TopCat.disk.{w} n) :
    (ConcreteCategory.hom (X := TopCat.disk.{w} n)
      (Y := TopCat.of (skeletonLT C ((n + 1 : ℕ) : ℕ∞)))
      (TopPair.Hom.fst (characteristicCellPairMap C j)) x).val =
      map n j (diskHomeomorphClosedBall n x) :=
  (coe_characteristicCellPairMap_fst_apply C j x).trans
    (congrArg (map n j) (coe_diskHomeomorphClosedBall_apply x).symm)

/-- The ambient component of the single-cell pair map is the characteristic map
`TauCeti.cellDiskHom` of the cell. -/
lemma characteristicCellPairMap_fst {n : ℕ} (j : cell C n) :
    TopPair.Hom.fst (characteristicCellPairMap C j) = cellDiskHom j := by
  ext x
  exact Subtype.ext <|
    (coe_characteristicCellPairMap_fst_apply_eq_map_diskHomeomorphClosedBall C j x).trans
      (coe_cellDiskHom_apply j x).symm

/-- The characteristic map of a `0`-cell sends the centre of the disk to the centre of the cell. -/
lemma characteristicCellPairMap_fst_diskCenter (k : cell C 0) :
    TopPair.Hom.fst (characteristicCellPairMap C k) (diskCenter 0) = zeroCellCenter C k :=
  Subtype.ext ((coe_characteristicCellPairMap_fst_apply C k _).trans
    (congrArg (map 0 k) (Subsingleton.elim _ _)))

/-- The characteristic map of an `n`-cell `j` sends the centre of the disk to the centre `χⱼ(0)` of
the cell. -/
lemma coe_characteristicCellPairMap_fst_diskCenter {n : ℕ} (j : cell C n) :
    (ConcreteCategory.hom (X := TopCat.disk.{w} n)
      (Y := TopCat.of (skeletonLT C ((n + 1 : ℕ) : ℕ∞)))
      (TopPair.Hom.fst (characteristicCellPairMap C j)) (diskCenter n)).val = map n j 0 := by
  rw [coe_characteristicCellPairMap_fst_apply_eq_map_diskHomeomorphClosedBall,
    coe_diskHomeomorphClosedBall_diskCenter]

/-- The subspace component of the single-cell pair map is the attaching map
`TauCeti.cellAttachingMap` of the cell. -/
lemma characteristicCellPairMap_snd {n : ℕ} (j : cell C n) :
    TopPair.Hom.snd (characteristicCellPairMap C j) = cellAttachingMap j := by
  ext x
  exact Subtype.ext <| (congrArg Subtype.val (ConcreteCategory.congr_hom
    (TopPair.Hom.w (characteristicCellPairMap C j)) x)).trans <|
    (congrArg Subtype.val (ConcreteCategory.congr_hom (characteristicCellPairMap_fst C j)
      (TopCat.diskBoundaryInclusion n x))).trans <|
    (coe_cellDiskHom_apply j _).trans (coe_cellAttachingMap_apply j x).symm

/-- The characteristic map of one cell, as a continuous map from the Euclidean disk to `X`: the
ambient component `TauCeti.cellDiskHom` of `TauCeti.characteristicCellPairMap`, followed by the
inclusion of the skeleton. -/
@[expose] def characteristicCellMap {n : ℕ} (j : cell C n) : C(TopCat.disk.{w} n, X) :=
  ⟨fun x ↦ (ConcreteCategory.hom (X := TopCat.disk.{w} n)
      (Y := TopCat.of (skeletonLT C ((n + 1 : ℕ) : ℕ∞)))
      (TopPair.Hom.fst (characteristicCellPairMap C j)) x).val,
    continuous_subtypeVal.comp (TopPair.Hom.fst (characteristicCellPairMap C j)).hom.continuous⟩

/-- `TauCeti.characteristicCellMap` is the characteristic map of the cell in rescaled Euclidean
coordinates. -/
@[simp]
lemma characteristicCellMap_apply {n : ℕ} (j : cell C n) (x : TopCat.disk.{w} n) :
    characteristicCellMap C j x =
      map n j ((EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph x.down) :=
  coe_characteristicCellPairMap_fst_apply C j x

/-- In dimension one, the characteristic map of a cell reads a point of the disk through its
coordinate. -/
lemma characteristicCellMap_one_apply (j : cell C 1) (x : TopCat.disk.{w} 1) :
    characteristicCellMap C j x = map 1 j fun _ ↦ (x.down : EuclideanSpace ℝ (Fin 1)) 0 :=
  (characteristicCellMap_apply C j x).trans
    (congrArg (map 1 j) ((coe_diskHomeomorphClosedBall_apply x).symm.trans
      (coe_diskHomeomorphClosedBall_one_apply x)))

/-- The characteristic map of a `1`-cell sends the pole `-e₀` to the end point `χⱼ(-1)`. -/
lemma characteristicCellMap_sphereMinus (j : cell C 1) :
    characteristicCellMap C j ((diskBoundaryPair.{w} 1).map sphereMinus) = map 1 j fun _ ↦ -1 :=
  (characteristicCellMap_one_apply C j _).trans
    (congrArg (fun a ↦ map 1 j fun _ ↦ a) sphereMinus_coord)

/-- The characteristic map of a `1`-cell sends the pole `e₀` to the end point `χⱼ(1)`. -/
lemma characteristicCellMap_spherePlus (j : cell C 1) :
    characteristicCellMap C j ((diskBoundaryPair.{w} 1).map spherePlus) = map 1 j fun _ ↦ 1 :=
  (characteristicCellMap_one_apply C j _).trans
    (congrArg (fun a ↦ map 1 j fun _ ↦ a) spherePlus_coord)

/-- The characteristic map of one cell, as a continuous map from the Euclidean disk to the complex
`C`: the ambient component of `TauCeti.characteristicCellPairMap`, followed by the inclusion of the
skeleton into `C`. Its composite with the inclusion of `C` is `TauCeti.characteristicCellMap`
(`TauCeti.coe_characteristicCellMapIn_apply`). -/
@[expose] def characteristicCellMapIn {n : ℕ} (j : cell C n) :
    C(TopCat.disk.{w} n, TopCat.of C) :=
  (ContinuousMap.inclusion (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex).comp
    (TopPair.Hom.fst (characteristicCellPairMap C j)).hom

lemma characteristicCellMapIn_def {n : ℕ} (j : cell C n) :
    characteristicCellMapIn C j =
      (ContinuousMap.inclusion (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex).comp
        (TopPair.Hom.fst (characteristicCellPairMap C j)).hom :=
  (rfl)

/-- The characteristic map into `C`, read in the ambient space, is
`TauCeti.characteristicCellMap`. -/
@[simp]
lemma coe_characteristicCellMapIn_apply {n : ℕ} (j : cell C n) (x : TopCat.disk.{w} n) :
    (characteristicCellMapIn C j x : X) = characteristicCellMap C j x :=
  (rfl)

/-- The characteristic map of a `1`-cell into `C` sends the pole `-e₀` to the end point
`χⱼ(-1)`. -/
lemma characteristicCellMapIn_sphereMinus (j : cell C 1) :
    characteristicCellMapIn C j ((diskBoundaryPair.{w} 1).map sphereMinus) =
      ⟨map 1 j fun _ ↦ -1, map_const_mem_complex C j (-1) (by norm_num)⟩ :=
  Subtype.ext (characteristicCellMap_sphereMinus C j)

/-- The characteristic map of a `1`-cell into `C` sends the pole `e₀` to the end point `χⱼ(1)`. -/
lemma characteristicCellMapIn_spherePlus (j : cell C 1) :
    characteristicCellMapIn C j ((diskBoundaryPair.{w} 1).map spherePlus) =
      ⟨map 1 j fun _ ↦ 1, map_const_mem_complex C j 1 (by norm_num)⟩ :=
  Subtype.ext (characteristicCellMap_spherePlus C j)

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The inverse of `TauCeti.cellularChainGroupIso` on the summand of the cell `j` is the inverse of
`Hₙ(Dⁿ, Sⁿ⁻¹) ≅ R` followed by the map induced by the characteristic map of `j`. -/
@[reassoc]
lemma ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell C n)) A] (j : cell C n) :
    Sigma.ι (fun _ : cell C n ↦ R) j ≫ (cellularChainGroupIso C R n).inv =
      (singularHomologyDiskBoundaryPairIso R n).inv ≫
        TopPair.singularHomologyMap (characteristicCellPairMap C j) R n :=
  ι_cellularChainGroupIso_inv C R n j

/-- **The skeletal connecting morphism on a cell generator**: the connecting morphism
`Hₙ₊₁(Xⁿ⁺¹, Xⁿ) ⟶ Hₙ(Xⁿ)` sends the generator of an `(n + 1)`-cell to the image of the reduced
fundamental class of the boundary sphere, included in ordinary homology, under the attaching
map. -/
@[reassoc]
lemma ι_cellularChainGroupIso_inv_comp_skeletonPairδ (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell C (n + 1))) A] (j : cell C (n + 1)) :
    Sigma.ι (fun _ : cell C (n + 1) ↦ R) j ≫
        (cellularChainGroupIso C R (n + 1)).inv ≫ skeletonPairδ C R n =
      (reducedSingularHomologyTopCatSphereIso R n).inv ≫
        (reducedSingularHomologyι R n).app (TopCat.diskBoundary.{w} (n + 1)) ≫
          SSet.homologyMap (TopCat.toSSet.map (cellAttachingMap j)) R n := by
  rw [ι_cellularChainGroupIso_inv_assoc, ← characteristicCellPairMap_snd]
  -- The connecting morphism is natural for the single-cell characteristic pair map.
  have h := TopPair.singularHomologyδ_naturality R (characteristicCellPairMap C j) (n + 1) n
  -- The sphere is the disk boundary, and skeletal homology is singular homology presented
  -- through `TopCat.toSSet`; `erw` matches those object presentations beneath the functors.
  erw [← h, singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ_assoc,
    Category.assoc]
  rfl

/-- **The cellular boundary on a cell generator**: take the reduced fundamental class of the
boundary sphere, include it in ordinary homology, apply the attaching map, and pass to the
relative homology of consecutive skeleta.  This includes one-cells, whose reduced boundary
class gives the signed difference of their endpoints. -/
@[reassoc]
lemma ι_cellularChainGroupIso_inv_comp_cellularDifferential (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell C (n + 1))) A] (j : cell C (n + 1)) :
    Sigma.ι (fun _ : cell C (n + 1) ↦ R) j ≫
        (cellularChainGroupIso C R (n + 1)).inv ≫ cellularDifferential C R n =
      (reducedSingularHomologyTopCatSphereIso R n).inv ≫
        (reducedSingularHomologyι R n).app (TopCat.diskBoundary.{w} (n + 1)) ≫
          SSet.homologyMap (TopCat.toSSet.map (cellAttachingMap j)) R n ≫
            skeletonPairπ C R n := by
  rw [cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ]
  -- The sphere is the disk boundary only up to unfolding, so the generated reassociated lemma
  -- keeps one bracket, which `Category.assoc` removes.
  exact (ι_cellularChainGroupIso_inv_comp_skeletonPairδ_assoc C R n j _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- **The cellular differential vanishes on cells attached two skeleta down.** If the boundary
sphere of every `(n + 1)`-cell lies in the `(n - 1)`-skeleton `skeletonLT C n`, then the cellular
differential `Hₙ₊₁(Xⁿ⁺¹, Xⁿ) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹)` vanishes. -/
theorem cellularDifferential_eq_zero_of_cellFrontier_subset (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell C (n + 1))) A]
    (h : ∀ j : cell C (n + 1), cellFrontier (n + 1) j ⊆ skeletonLT C n) :
    cellularDifferential C R n = 0 := by
  rw [← cancel_epi (cellularChainGroupIso C R (n + 1)).inv, comp_zero]
  refine Sigma.hom_ext _ _ fun j ↦ ?_
  -- The attaching map of `j` factors through the inclusion of the `(n - 1)`-skeleton into the
  -- `n`-skeleton, and the homology of that inclusion dies in the relative homology of the pair.
  let g : TopCat.diskBoundary.{w} (n + 1) ⟶ (skeletonPair C n).snd :=
    TopCat.ofHom ⟨fun z ↦ ⟨cellAttachingMap j z, h j <| by
        rw [← range_cellAttachingMap]
        exact Set.mem_range_self z⟩,
      (continuous_subtypeVal.comp (cellAttachingMap j).hom.continuous).subtype_mk _⟩
  have hzero : SSet.homologyMap (TopCat.toSSet.map (g ≫ (skeletonPair C n).map)) R n ≫
      (skeletonPair C n).singularHomologyπ R n = 0 := by
    rw [Functor.map_comp, SSet.homologyMap_comp]
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
      ((skeletonPair C n).homologyMap_comp_singularHomologyπ R n)).trans comp_zero
  rw [ι_cellularChainGroupIso_inv_comp_cellularDifferential, comp_zero]
  -- `g ≫ (skeletonPair C n).map` is the attaching map of `j` by definition, but the boundary
  -- formula presents its spaces through `skeletonObj` and `TopCat.sphere`, so the vanishing is
  -- transported along `congrArg` rather than by rewriting.
  exact (congrArg (fun t ↦ (reducedSingularHomologyTopCatSphereIso R n).inv ≫
    (reducedSingularHomologyι R n).app (TopCat.diskBoundary.{w} (n + 1)) ≫ t) hzero).trans
      ((congrArg (_ ≫ ·) comp_zero).trans comp_zero)

/-- **The cellular differentials of a complex attached along its base vanish.** If the boundary
sphere of every cell lies in the base `D`, then every differential of the cellular chain complex
is zero. -/
theorem cellularChainComplex_d_eq_zero_of_cellFrontier_subset
    [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A]
    (h : ∀ m (j : cell C m), cellFrontier m j ⊆ D) (i j : ℕ) :
    (cellularChainComplex C R).d i j = 0 := by
  by_cases hij : i = j + 1
  · subst hij
    rw [cellularChainComplex_d, cellularDifferential_eq_zero_of_cellFrontier_subset C R j
      fun c ↦ (h _ c).trans ((skeletonLT_zero_eq_base (C := C)).symm.subset.trans
        (skeletonLT_mono zero_le)), zero_comp, comp_zero]
  · exact (cellularChainComplex C R).shape i j fun h' ↦ hij h'.symm

section Module

variable {k : Type w} [Ring k] (M : ModuleCat.{w} k)

/-- **The connecting morphism of a skeletal pair lands in the span of the attaching maps.** For
module coefficients `M`, every class in the image of the connecting morphism
`Hₙ₊₁(Xⁿ⁺¹, Xⁿ; M) ⟶ Hₙ(Xⁿ; M)` is a sum of images of classes of the boundary spheres of the
`(n + 1)`-cells under their attaching maps. -/
theorem skeletonPairδ_mem_iSup_range (n : ℕ)
    (a : cellularChainGroup (A := ModuleCat.{w} k) C M (n + 1)) :
    (skeletonPairδ C M n).hom a ∈
      ⨆ j : cell C (n + 1),
        LinearMap.range (SSet.homologyMap (TopCat.toSSet.map (cellAttachingMap j)) M n).hom := by
  -- The coproduct of the cell summands is spanned by the summands.
  set T := ⨆ j : cell C (n + 1), LinearMap.range (Sigma.ι (fun _ : cell C (n + 1) ↦ M) j).hom
  have hT : ModuleCat.ofHom T.mkQ = 0 := Sigma.hom_ext _ _ fun j ↦ by
    ext r
    simpa [Submodule.Quotient.mk_eq_zero] using
      Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ r)
  have hmem : (cellularChainGroupIso C M (n + 1)).hom a ∈ T := by
    simpa [Submodule.Quotient.mk_eq_zero] using
      ConcreteCategory.congr_hom hT ((cellularChainGroupIso C M (n + 1)).hom a)
  -- It suffices to treat one cell summand at a time.
  have hle : T ≤ (⨆ j : cell C (n + 1), LinearMap.range
      (SSet.homologyMap (TopCat.toSSet.map (cellAttachingMap j)) M n).hom).comap
        ((skeletonPairδ C M n).hom ∘ₗ
          (cellularChainGroupIso C M (n + 1)).inv.hom) := by
    refine iSup_le fun j ↦ ?_
    rintro _ ⟨r, rfl⟩
    -- On a cell summand, the connecting morphism is the attaching map applied to the boundary
    -- sphere, by naturality for the characteristic map of the cell.
    have e₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap C M (n + 1) j))
      r
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₁
    have e₂ : (SSet.homologyMap (TopCat.toSSet.map (cellAttachingMap j)) M n).hom
        (((diskBoundaryPair (n + 1)).singularHomologyδ M (n + 1) n).hom
          ((singularHomologyDiskBoundaryPairIso M (n + 1)).inv.hom r)) =
        (skeletonPairδ C M n).hom
          ((TopPair.singularHomologyMap (characteristicCellPairMap C j) M (n + 1)).hom
            ((singularHomologyDiskBoundaryPairIso M (n + 1)).inv.hom r)) := by
      rw [← characteristicCellPairMap_snd]
      -- Both sides apply a composite. The connecting morphism of a pair `P` lands in the
      -- homology of `(TopPair.toSSetPair.obj P).left`, which is `TopCat.toSSet.obj P.snd` by
      -- definition (`TopPair.toSSetPair_obj_left`), so `ModuleCat.hom_comp` cannot split the
      -- composites syntactically.
      exact ConcreteCategory.congr_hom
        (TopPair.singularHomologyδ_naturality M (characteristicCellPairMap C j) (n + 1) n) _
    rw [Submodule.mem_comap, LinearMap.comp_apply, e₁, ← e₂]
    exact Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _)
  simpa using hle hmem

end Module

end TauCeti
