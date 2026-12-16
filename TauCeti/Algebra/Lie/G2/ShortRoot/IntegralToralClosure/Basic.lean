/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.G2.ShortRoot.AdmissibleLattice
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.CubeZeroMatrix
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Points
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Weyl
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.KostantForm
import TauCeti.Algebra.Lie.Matrix.IntegralCast
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Relations
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Rigidity
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Torus

/-!
# The integral toral closure of the short-root type-G2 representation

This file feeds the explicit seven-dimensional representation of type `G₂`, its admissible
coordinate lattice, and its weights, the six short roots and zero, into the Kostant toral-closure
construction. The result is an affine group scheme over `ℤ`, explicitly cut out inside `GL₇` by
the largest Hopf ideal killed by all represented simple-root and weight-torus coordinate maps.
Because the short roots generate the root lattice of `G₂`, which is its weight lattice, the
weights of this module span the full character lattice, and the weight torus is a closed rank-two
split torus in the integral toral closure.

The construction exposes the positive and negative numbered simple root subgroups, the closed
weight torus, matrix-valued points over every commutative ring, and the scheme-level pinning
equation. The two short-root generators are cube-zero and their subgroup matrices are quadratic,
`x(t) = 1 + t X + t² Y`; the two long-root subgroup matrices are linear. Every ingredient is
explicit data from
`TauCeti.Algebra.Lie.G2.ShortRoot.AdmissibleLattice`; no group scheme is selected from an
existence theorem.

Nothing here asserts reductivity, identifies the root datum of the integral toral closure, or
constructs root subgroups for nonsimple roots. In particular this construction is not identified
with the pinned simply connected group scheme of type `G₂`, and constructions on it transfer to
that scheme only along such an identification. It is also distinct from the designated
characteristic-three carrier generated over the prime field; no identification with a base change
of this integral toral closure is claimed.

## Main definitions

* `TauCeti.G2ShortRoot.IntegralToralClosure.groupScheme`: the short-root integral toral closure
  in `GL₇`.
* `TauCeti.G2ShortRoot.IntegralToralClosure.rootSubgroup`: its four numbered simple root
  subgroups.
* `TauCeti.G2ShortRoot.IntegralToralClosure.weightTorus`: its rank-two split weight torus.
* `TauCeti.G2ShortRoot.IntegralToralClosure.points`: its matrix-valued points over a commutative
  ring.

## Main results

* `TauCeti.G2ShortRoot.IntegralToralClosure.isClosedImmersion_rootSubgroup`: each numbered root
  subgroup is a closed copy of the additive group.
* `TauCeti.G2ShortRoot.IntegralToralClosure.isClosedImmersion_weightTorus`: the weights make the
  split torus a closed subgroup of the integral toral closure.
* `TauCeti.G2ShortRoot.IntegralToralClosure.coe_rootSubgroupPoints`: the numbered simple-root
  matrices `1 + t X + t² Y` in the weight basis, written out one index at a time in
  `TauCeti.G2ShortRoot.IntegralToralClosure.coe_rootSubgroupPoints_inl_zero` and its three siblings.
* `TauCeti.G2ShortRoot.IntegralToralClosure.coe_weightTorusPoints_eq_diagonal`: a point of the
  split weight torus is the diagonal matrix of the weight characters at that point.
* `TauCeti.G2ShortRoot.IntegralToralClosure.weightTorus_conj_rootSubgroup`: the scheme-level
  pinning equation.
* `TauCeti.G2ShortRoot.IntegralToralClosure.weightTorusPoints_conj_rootSubgroupPoints`: the same
  equation on matrix-valued points.

## References

The Kostant toral-closure construction is motivated by the Chevalley--Demazure construction on
the seven-dimensional module; see J. E. Humphreys, *Linear Algebraic Groups*, §26, and R. W.
Carter, *Simple Groups of Lie Type*, §§4.4 and 7.1. The representation and weight conventions
follow N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate IX, and J. C. Jantzen,
*Representations of Algebraic Groups*, II.2. The formal carrier interface follows
`TauCeti.Algebra.Lie.F4.ShortRoot.Carrier` and `TauCeti.Algebra.Lie.E7.Minuscule.Carrier`.
-/

public section

open scoped Matrix

universe v

namespace TauCeti.G2ShortRoot

open AlgebraicGeometry CategoryTheory
open TauCeti.DynkinType
open scoped CategoryTheory.MonObj TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] Algebra.toModule

/-- The type-`G₂` Cartan matrix for the integral short-root construction. -/
local notation "CM" => CartanMatrix.G₂
/-- The numbered Serre root generators for the type-`G₂` Cartan matrix. -/
local notation "rootGen" => TauCeti.serreRootGenerator CM
/-- The rational Cartan generators for the type-`G₂` Serre Lie algebra. -/
local notation "cartanGen" => TauCeti.serreH ℚ CM
/-- The characters of the numbered type-`G₂` root generators. -/
local notation "rootWeight" => DynkinType.G2.rootGeneratorWeight DynkinType.valid_G2

/-- The coordinate lattice is stable under the generic Kostant form generated by the Serre
generators. This is the form required by the toral-closure construction. -/
theorem rep_kostantForm_mem_lattice
    (u : _root_.UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ CM))
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.kostantForm rootGen cartanGen)
    (v : Fin 7 → ℚ) (hv : v ∈ lattice.toAddSubgroup) :
    rep u v ∈ lattice.toAddSubgroup := by
  apply rep_serreKostantForm_apply_mem_lattice (v := v) _ hv
  rw [TauCeti.serreKostantForm_def]
  exact hu

/-! ## Root characters and the unit root steps -/

/-- The Cartan generators act on the numbered simple root generators through their root
characters: the character of the `i`-th raising generator is the `i`-th row of the Bourbaki
Cartan matrix of type `G₂`, and that of the `i`-th lowering generator is its negative. -/
theorem lie_cartanGenerator_rootGenerator (k : Fin 2 ⊕ Fin 2) (j : Fin 2) :
    ⁅cartanGen j, rootGen k⁆ = ((rootWeight k j : ℤ) : ℚ) • rootGen k := by
  cases k with
  | inl i =>
      have hweight : rootWeight (.inl i) j = CM j i := by
        simpa only [DynkinType.rank_G2, DynkinType.cartanMatrix_G2, Matrix.transpose_apply] using
          (DynkinType.rootGeneratorWeight_inl (t := DynkinType.G2)
            (ht := DynkinType.valid_G2) i j)
      calc
        ⁅cartanGen j, rootGen (.inl i)⁆ =
            ((CM j i : ℤ) : ℚ) • rootGen (.inl i) := by
          rw [TauCeti.serreRootGenerator_inl, TauCeti.lie_serreH_serreE]
          simp only [Int.cast_smul_eq_zsmul]
        _ = ((rootWeight (.inl i) j : ℤ) : ℚ) • rootGen (.inl i) :=
          congrArg (fun z : ℤ => ((z : ℚ) • rootGen (.inl i))) hweight.symm
  | inr i =>
      have hweight : rootWeight (.inr i) j = -CM j i := by
        simpa only [DynkinType.rank_G2, DynkinType.cartanMatrix_G2, Matrix.transpose_apply] using
          (DynkinType.rootGeneratorWeight_inr (t := DynkinType.G2)
            (ht := DynkinType.valid_G2) i j)
      calc
        ⁅cartanGen j, rootGen (.inr i)⁆ =
            ((-CM j i : ℤ) : ℚ) • rootGen (.inr i) := by
          rw [TauCeti.serreRootGenerator_inr, TauCeti.lie_serreH_serreF]
          simp only [Int.cast_neg, neg_smul, Int.cast_smul_eq_zsmul]
        _ = ((rootWeight (.inr i) j : ℤ) : ℚ) • rootGen (.inr i) :=
          congrArg (fun z : ℤ => ((z : ℚ) • rootGen (.inr i))) hweight.symm

/-- The positive simple-root generator has the character of the named Bourbaki simple root. -/
theorem lie_cartanGenerator_rootGenerator_inl_eq_root_simpleIndex (i j : Fin 2) :
    ⁅cartanGen j, rootGen (.inl i)⁆ =
      (((G2.simplyConnectedRootDatum valid_G2).root (G2.simpleIndex valid_G2 i) j : ℤ) : ℚ) •
        rootGen (.inl i) := by
  rw [← G2.rootGeneratorWeight_inl_eq_root_simpleIndex valid_G2 i]
  exact lie_cartanGenerator_rootGenerator (.inl i) j

/-- The negative simple-root generator has the negative of the named simple-root character. -/
theorem lie_cartanGenerator_rootGenerator_inr_eq_neg_root_simpleIndex (i j : Fin 2) :
    ⁅cartanGen j, rootGen (.inr i)⁆ =
      -((((G2.simplyConnectedRootDatum valid_G2).root (G2.simpleIndex valid_G2 i) j : ℤ) : ℚ) •
        rootGen (.inr i)) := by
  have h := lie_cartanGenerator_rootGenerator (.inr i) j
  have hweight := G2.rootGeneratorWeight_inr_eq_neg_root_simpleIndex valid_G2 i
  -- Normalize the character's rank-indexed domain to the represented generators' `Fin 2`.
  dsimp (config := { instances := true }) only [DynkinType.rank] at h hweight ⊢
  rw [hweight, Pi.neg_apply, Int.cast_neg, neg_smul] at h
  exact h

/-- The coordinate on which a numbered simple root generator makes its distinguished unit step:
the raising generators step from the second and third weights, the lowering ones from the first
and second. -/
private def rootSource : Fin 2 ⊕ Fin 2 → Fin 7
  | .inl i => ![1, 2] i
  | .inr i => ![0, 1] i

/-- The target of the distinguished unit step of a numbered simple root generator. -/
private def rootTarget : Fin 2 ⊕ Fin 2 → Fin 7
  | .inl i => ![0, 1] i
  | .inr i => ![1, 2] i

/-- The distinguished step of a numbered root generator has coefficient one. -/
private theorem rootMatrix_rootTarget_rootSource (k : Fin 2 ⊕ Fin 2) :
    rootMatrix k (rootTarget k) (rootSource k) = 1 := by
  rcases k with i | i <;> fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, rootMatrix_inl, rootMatrix_inr,
      raisingMatrix, loweringMatrix, rootSource,
      rootTarget] <;> decide

/-- The distinguished source coordinate is carried to the target and nowhere else. -/
private theorem rootMatrix_rootSource_eq_zero (k : Fin 2 ⊕ Fin 2) (r : Fin 7)
    (hr : r ≠ rootTarget k) : rootMatrix k r (rootSource k) = 0 := by
  revert r
  rcases k with i | i <;> fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, rootMatrix_inl, rootMatrix_inr,
      raisingMatrix, loweringMatrix, rootSource,
      rootTarget] <;> decide

/-- The distinguished target coordinate is annihilated by the generator. -/
private theorem rootMatrix_rootTarget_eq_zero (k : Fin 2 ⊕ Fin 2) (r : Fin 7) :
    rootMatrix k r (rootTarget k) = 0 := by
  revert r
  rcases k with i | i <;> fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, rootMatrix_inl, rootMatrix_inr,
      raisingMatrix, loweringMatrix,
      rootTarget] <;> decide

/-- A numbered simple root generator acts on a lattice basis vector by the corresponding column
of its integral matrix. -/
private theorem rep_rootGenerator_latticeBasis_eq_sum (k : Fin 2 ⊕ Fin 2) (s : Fin 7) :
    rep (_root_.UniversalEnvelopingAlgebra.ι ℚ (rootGen k))
        ((latticeBasis s : lattice) : Fin 7 → ℚ) =
      ∑ r, rootMatrix k r s • ((latticeBasis r : lattice) : Fin 7 → ℚ) := by
  rw [rep_serreRootGenerator_apply]
  simpa only [coe_latticeBasis, TauCeti.coe_coordinateLatticeBasis, Pi.basisFun_apply] using
    Matrix.intCast_mulVec_coordinateLatticeBasis_eq_sum (rootMatrix k) s

/-- The divided square of a numbered simple root generator acts on a lattice basis vector by the
corresponding column of the integral matrix of its divided square. -/
private theorem dividedPower_two_rep_rootGenerator_latticeBasis_eq_sum (k : Fin 2 ⊕ Fin 2)
    (s : Fin 7) :
    Associative.dividedPower 2 (rep (_root_.UniversalEnvelopingAlgebra.ι ℚ (rootGen k)))
        ((latticeBasis s : lattice) : Fin 7 → ℚ) =
      ∑ r, rootDividedSquareMatrix k r s • ((latticeBasis r : lattice) : Fin 7 → ℚ) := by
  rw [dividedPower_two_rep_serreRootGenerator_apply]
  simpa only [coe_latticeBasis, TauCeti.coe_coordinateLatticeBasis, Pi.basisFun_apply] using
    Matrix.intCast_mulVec_coordinateLatticeBasis_eq_sum (rootDividedSquareMatrix k) s

/-- A numbered simple root generator sends its distinguished source basis vector to its target
with coefficient one. -/
private theorem rep_rootGenerator_latticeBasis (k : Fin 2 ⊕ Fin 2) :
    rep (_root_.UniversalEnvelopingAlgebra.ι ℚ (rootGen k))
        ((latticeBasis (rootSource k) : lattice) : Fin 7 → ℚ) =
      (1 : ℤ) • ((latticeBasis (rootTarget k) : lattice) : Fin 7 → ℚ) := by
  rw [rep_rootGenerator_latticeBasis_eq_sum, Finset.sum_eq_single (rootTarget k),
    rootMatrix_rootTarget_rootSource]
  · intro r _ hr
    rw [rootMatrix_rootSource_eq_zero k r hr, zero_smul]
  · simp

/-- Applying a numbered simple root generator twice to its distinguished source basis vector gives
zero. -/
private theorem rep_rootGenerator_rep_rootGenerator_eq_zero (k : Fin 2 ⊕ Fin 2) :
    rep (_root_.UniversalEnvelopingAlgebra.ι ℚ (rootGen k))
        (rep (_root_.UniversalEnvelopingAlgebra.ι ℚ (rootGen k))
          ((latticeBasis (rootSource k) : lattice) : Fin 7 → ℚ)) = 0 := by
  rw [rep_rootGenerator_latticeBasis, one_smul, rep_rootGenerator_latticeBasis_eq_sum]
  simp [rootMatrix_rootTarget_eq_zero]

namespace IntegralToralClosure

/-! ## The integral toral closure -/

/-- The Hopf ideal cutting out the integral toral closure inside `GL₇`. -/
noncomputable def definingIdeal :
    HopfIdeal ℤ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℤ 7) :=
  TauCeti.UniversalEnvelopingAlgebra.kostantToralDefiningIdeal rootGen cartanGen rep
    lattice.toAddSubgroup rep_kostantForm_mem_lattice
    isNilpotent_rep_serreRootGenerator latticeBasis weight

/-- The defining ideal is the one supplied by the generic Kostant toral-closure construction. -/
theorem definingIdeal_def :
    definingIdeal =
      TauCeti.UniversalEnvelopingAlgebra.kostantToralDefiningIdeal rootGen cartanGen rep
        lattice.toAddSubgroup rep_kostantForm_mem_lattice
        isNilpotent_rep_serreRootGenerator latticeBasis weight := by
  rw [definingIdeal]

/-- A Hopf ideal is contained in the defining ideal exactly when every represented simple-root
subgroup and the weight torus kill it. -/
theorem le_definingIdeal_iff
    (J : HopfIdeal ℤ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℤ 7)) :
    J ≤ definingIdeal ↔
      (∀ k, J.toIdeal ≤ RingHom.ker
        (TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupCoordinateMap
          rootGen cartanGen rep lattice.toAddSubgroup rep_kostantForm_mem_lattice k
          (isNilpotent_rep_serreRootGenerator k)
          latticeBasis).hom.toAlgHom.toRingHom) ∧
      J.toIdeal ≤ RingHom.ker
        (TauCeti.GeneralLinear.weightTorusCoordinateMap weight).hom.toAlgHom.toRingHom := by
  rw [definingIdeal,
    TauCeti.UniversalEnvelopingAlgebra.le_kostantToralDefiningIdeal_iff]

/-- The integral toral closure: the smallest closed subgroup scheme of `GL₇` containing the
represented simple root subgroups and the weight torus of the seven-dimensional module. -/
noncomputable abbrev groupScheme : Grp (Over (Spec (CommRingCat.of ℤ))) :=
  TauCeti.UniversalEnvelopingAlgebra.kostantToralGroupScheme rootGen cartanGen rep
    lattice.toAddSubgroup rep_kostantForm_mem_lattice
    isNilpotent_rep_serreRootGenerator latticeBasis weight

/-- The quotient-spectrum presentation of the integral toral closure. -/
theorem groupScheme_def :
    groupScheme = CommHopfAlgCat.quotientSpec
      (TauCeti.GeneralLinear.coordinateHopfAlgebra ℤ 7) definingIdeal := by
  rw [groupScheme, definingIdeal]

/-- The canonical inclusion of the integral toral closure into `GL₇`. -/
noncomputable def carrierι : groupScheme ⟶ TauCeti.GeneralLinear.groupScheme ℤ 7 :=
  TauCeti.UniversalEnvelopingAlgebra.kostantToralGroupSchemeι rootGen cartanGen rep
    lattice.toAddSubgroup rep_kostantForm_mem_lattice
    isNilpotent_rep_serreRootGenerator latticeBasis weight

/-- The ambient inclusion is the generic Kostant toral-closure inclusion. -/
theorem carrierι_def :
    carrierι = TauCeti.UniversalEnvelopingAlgebra.kostantToralGroupSchemeι
      rootGen cartanGen rep lattice.toAddSubgroup
      rep_kostantForm_mem_lattice
      isNilpotent_rep_serreRootGenerator latticeBasis weight := by
  rw [carrierι]

/-- The integral toral closure is a closed subgroup scheme of `GL₇`. -/
instance isClosedImmersion_carrierι : IsClosedImmersion carrierι.hom.hom.left := by
  rw [carrierι]
  exact TauCeti.UniversalEnvelopingAlgebra.isClosedImmersion_kostantToralGroupSchemeι
    rootGen cartanGen rep lattice.toAddSubgroup
    rep_kostantForm_mem_lattice
    isNilpotent_rep_serreRootGenerator latticeBasis weight

/-- A positive or negative numbered simple root subgroup of the integral toral closure. -/
noncomputable def rootSubgroup (k : Fin 2 ⊕ Fin 2) :
    AdditiveGroup.groupScheme ℤ ⟶ groupScheme :=
  TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupToToral rootGen cartanGen rep
    lattice.toAddSubgroup rep_kostantForm_mem_lattice
    isNilpotent_rep_serreRootGenerator latticeBasis weight k

/-- The numbered root subgroup is the one supplied by the generic Kostant toral-closure
construction. -/
theorem rootSubgroup_def (k : Fin 2 ⊕ Fin 2) :
    rootSubgroup k =
      TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupToToral rootGen cartanGen rep
        lattice.toAddSubgroup rep_kostantForm_mem_lattice
        isNilpotent_rep_serreRootGenerator latticeBasis weight k := by
  rw [rootSubgroup]

/-- Including a numbered root subgroup into `GL₇` recovers its represented Kostant root
subgroup. -/
@[simp]
theorem rootSubgroup_comp_carrierι (k : Fin 2 ⊕ Fin 2) :
    rootSubgroup k ≫ carrierι =
      TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroup rootGen cartanGen rep
        lattice.toAddSubgroup rep_kostantForm_mem_lattice k
        (isNilpotent_rep_serreRootGenerator k) latticeBasis := by
  rw [rootSubgroup, carrierι]
  exact TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupToToral_comp_ι
    rootGen cartanGen rep lattice.toAddSubgroup
    rep_kostantForm_mem_lattice
    isNilpotent_rep_serreRootGenerator latticeBasis weight k

/-- The rank-two split weight torus in the integral toral closure. -/
noncomputable def weightTorus : SplitTorus.groupScheme ℤ (Fin 2) ⟶ groupScheme :=
  TauCeti.UniversalEnvelopingAlgebra.kostantWeightTorusToToral rootGen cartanGen rep
    lattice.toAddSubgroup rep_kostantForm_mem_lattice
    isNilpotent_rep_serreRootGenerator latticeBasis weight

/-- The weight torus is the one supplied by the generic Kostant toral-closure construction. -/
theorem weightTorus_def :
    weightTorus =
      TauCeti.UniversalEnvelopingAlgebra.kostantWeightTorusToToral rootGen cartanGen rep
        lattice.toAddSubgroup rep_kostantForm_mem_lattice
        isNilpotent_rep_serreRootGenerator latticeBasis weight := by
  rw [weightTorus]

/-- Including the split weight torus into `GL₇` recovers the diagonal torus of the weights. -/
@[simp]
theorem weightTorus_comp_carrierι :
    weightTorus ≫ carrierι = TauCeti.GeneralLinear.weightTorus (R := ℤ) weight := by
  rw [weightTorus, carrierι]
  exact TauCeti.UniversalEnvelopingAlgebra.kostantWeightTorusToToral_comp_ι
    rootGen cartanGen rep lattice.toAddSubgroup
    rep_kostantForm_mem_lattice
    isNilpotent_rep_serreRootGenerator latticeBasis weight

/-- Two morphisms out of the integral toral closure agree when they agree on every numbered
simple root subgroup and on the split weight torus. -/
@[ext]
theorem groupScheme_hom_ext {Y : _root_.CommHopfAlgCat.{0} ℤ}
    (f g : groupScheme ⟶
      (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).obj (Opposite.op Y))
    (hroot : ∀ k, rootSubgroup k ≫ f = rootSubgroup k ≫ g)
    (htorus : weightTorus ≫ f = weightTorus ≫ g) : f = g := by
  exact TauCeti.UniversalEnvelopingAlgebra.kostantToralGroupScheme_hom_ext
    rootGen cartanGen rep lattice.toAddSubgroup
    rep_kostantForm_mem_lattice
    isNilpotent_rep_serreRootGenerator latticeBasis weight f g hroot htorus

/-! ## Matrix-valued points -/

/-- The matrix-valued points of the integral toral closure. -/
noncomputable def points (A : Type v) [CommRing A] :
    Subgroup (_root_.Matrix.GeneralLinearGroup (Fin 7) A) :=
  TauCeti.UniversalEnvelopingAlgebra.kostantToralPointsSubgroup rootGen cartanGen rep
    lattice.toAddSubgroup rep_kostantForm_mem_lattice
    isNilpotent_rep_serreRootGenerator latticeBasis weight A

/-- The points of the integral toral closure are cut out by its defining Hopf ideal. -/
theorem points_def (A : Type v) [CommRing A] :
    points A = TauCeti.GeneralLinear.hopfIdealPointsSubgroup 7 definingIdeal A := by
  rw [points, definingIdeal]
  exact TauCeti.UniversalEnvelopingAlgebra.kostantToralPointsSubgroup_def
    _ _ _ _ _ _ _ _ A

/-- The integral Hopf-ideal presentation of the short-root carrier's matrix points, used to
change the coefficient ring. -/
noncomputable abbrev pointsPresentation (A : Type v) [CommRing A] :
    TauCeti.GeneralLinear.IntegralPointsPresentation 7 definingIdeal A :=
  ⟨points A, points_def A⟩

/-- A matrix is a point of the integral toral closure exactly when its associated convolution
point kills the defining Hopf ideal. -/
-- Not `@[simp]`: rewriting membership into this raw condition defeats the membership lemmas.
theorem mem_points_iff (A : Type v) [CommRing A]
    (g : _root_.Matrix.GeneralLinearGroup (Fin 7) A) :
    g ∈ points A ↔ ∀ x ∈ definingIdeal,
      ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℤ) 7).symm g).ofConv x = 0 := by
  rw [points, definingIdeal]
  exact TauCeti.UniversalEnvelopingAlgebra.mem_kostantToralPointsSubgroup_iff
    _ _ _ _ _ _ _ _ A g

/-- The parametrized numbered simple root subgroup inside the integral toral closure
points. -/
noncomputable def rootSubgroupPoints (k : Fin 2 ⊕ Fin 2) (A : Type v) [CommRing A] :
    Multiplicative A →* points A :=
  TauCeti.UniversalEnvelopingAlgebra.kostantToralRootSubgroupPoints rootGen cartanGen rep
    lattice.toAddSubgroup rep_kostantForm_mem_lattice isNilpotent_rep_serreRootGenerator
    latticeBasis weight k A

/-- A numbered simple-root point is the corresponding divided-power exponential matrix. -/
theorem coe_rootSubgroupPoints_eq_kostantRootSubgroupMatrix (k : Fin 2 ⊕ Fin 2) (A : Type v)
    [CommRing A] (u : Multiplicative A) :
    (rootSubgroupPoints k A u : _root_.Matrix.GeneralLinearGroup (Fin 7) A) =
      TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupMatrix rootGen cartanGen rep
        lattice.toAddSubgroup rep_kostantForm_mem_lattice k
        (isNilpotent_rep_serreRootGenerator k) latticeBasis
        ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm u) :=
  TauCeti.UniversalEnvelopingAlgebra.coe_kostantToralRootSubgroupPoints _ _ _ _ _ _ _ _ k A u

/-- The rank-one word `x_{-αⱼ}(1) x_{αⱼ}(-1) x_{-αⱼ}(1)` in the integral toral closure. -/
noncomputable def rankOneWordPoints (j : Fin 2) (A : Type v) [CommRing A] : points A :=
  rootSubgroupPoints (.inr j) A (Multiplicative.ofAdd 1) *
    rootSubgroupPoints (.inl j) A (Multiplicative.ofAdd (-1)) *
      rootSubgroupPoints (.inr j) A (Multiplicative.ofAdd 1)

/-- The rank-one word is the generic Kostant toral Weyl representative in the weight basis. -/
theorem coe_rankOneWordPoints (j : Fin 2) (A : Type v) [CommRing A] :
    (rankOneWordPoints j A : Matrix.GeneralLinearGroup (Fin 7) A) =
      (UniversalEnvelopingAlgebra.kostantToralWeylPoint
        (serreRootGenerator CartanMatrix.G₂)
        (serreH ℚ CartanMatrix.G₂) rep lattice.toAddSubgroup
        rep_kostantForm_mem_lattice isNilpotent_rep_serreRootGenerator latticeBasis weight
        (.inr j) (.inl j) A : Matrix.GeneralLinearGroup (Fin 7) A) := by
  simp only [rankOneWordPoints, UniversalEnvelopingAlgebra.kostantToralWeylPoint_def,
    Subgroup.coe_mul, coe_rootSubgroupPoints_eq_kostantRootSubgroupMatrix,
    UniversalEnvelopingAlgebra.coe_kostantToralRootSubgroupPoints]

private theorem nilpotencyClass_rep_rootGenerator_le_three (k : Fin 2 ⊕ Fin 2) :
    nilpotencyClass (rep (_root_.UniversalEnvelopingAlgebra.ι ℚ (rootGen k))) ≤ 3 := by
  exact nilpotencyClass_le_of_pow_eq_zero (pow_three_rep_serreRootGenerator_eq_zero k)

/-- **A numbered simple-root point is `1 + t X + t² Y`** in the weight basis, for `X` the
integral matrix of the generator and `Y` that of its divided square; `Y` vanishes at the two
long-root indices. -/
@[simp]
theorem coe_rootSubgroupPoints (k : Fin 2 ⊕ Fin 2) (A : Type v) [CommRing A]
    (u : Multiplicative A) :
    ((rootSubgroupPoints k A u : Matrix.GeneralLinearGroup (Fin 7) A) :
        Matrix (Fin 7) (Fin 7) A) =
      1 + Multiplicative.toAdd u • (rootMatrix k).map (Int.cast : ℤ → A) +
        Multiplicative.toAdd u ^ 2 • (rootDividedSquareMatrix k).map (Int.cast : ℤ → A) := by
  rw [coe_rootSubgroupPoints_eq_kostantRootSubgroupMatrix]
  simpa only [MulEquiv.apply_symm_apply] using
    (TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupMatrix_eq_one_add_smul_add_smul
      rootGen cartanGen rep lattice.toAddSubgroup
      rep_kostantForm_mem_lattice k (isNilpotent_rep_serreRootGenerator k)
      latticeBasis (rootMatrix k) (rootDividedSquareMatrix k)
      (nilpotencyClass_rep_rootGenerator_le_three k)
      (rep_rootGenerator_latticeBasis_eq_sum k)
      (dividedPower_two_rep_rootGenerator_latticeBasis_eq_sum k)
      ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm u))

/-- The split weight torus inside the integral toral-closure points. -/
noncomputable def weightTorusPoints (A : Type v) [CommRing A] :
    (Fin 2 → Aˣ) →* points A :=
  TauCeti.UniversalEnvelopingAlgebra.kostantToralWeightTorusPoints rootGen cartanGen rep
    lattice.toAddSubgroup rep_kostantForm_mem_lattice isNilpotent_rep_serreRootGenerator
    latticeBasis weight A

/-- A split-torus point is the diagonal matrix whose entries are the weight characters. -/
@[simp]
theorem coe_weightTorusPoints (A : Type v) [CommRing A] (s : Fin 2 → Aˣ) :
    (weightTorusPoints A s : _root_.Matrix.GeneralLinearGroup (Fin 7) A) =
      TauCeti.UniversalEnvelopingAlgebra.kostantTorusMatrix
        lattice.toAddSubgroup latticeBasis weight s :=
  TauCeti.UniversalEnvelopingAlgebra.coe_kostantToralWeightTorusPoints _ _ _ _ _ _ _ _ A s

/-- The short positive simple-root point `x_{α₁}(t)`, written out. -/
theorem coe_rootSubgroupPoints_inl_zero (A : Type v) [CommRing A] (t : A) :
    ((rootSubgroupPoints (.inl 0) A (Multiplicative.ofAdd t) :
        _root_.Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A) =
      !![1, t, 0, 0, 0, 0, 0;
         0, 1, 0, 0, 0, 0, 0;
         0, 0, 1, 2 * t, t ^ 2, 0, 0;
         0, 0, 0, 1, t, 0, 0;
         0, 0, 0, 0, 1, 0, 0;
         0, 0, 0, 0, 0, 1, t;
         0, 0, 0, 0, 0, 0, 1] := by
  rw [coe_rootSubgroupPoints, toAdd_ofAdd, rootMatrix_inl, rootDividedSquareMatrix_inl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [raisingMatrix, Matrix.single, mul_comm]

/-- The long positive simple-root point `x_{α₂}(t)`, written out. -/
theorem coe_rootSubgroupPoints_inl_one (A : Type v) [CommRing A] (t : A) :
    ((rootSubgroupPoints (.inl 1) A (Multiplicative.ofAdd t) :
        _root_.Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A) =
      !![1, 0, 0, 0, 0, 0, 0;
         0, 1, t, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0;
         0, 0, 0, 1, 0, 0, 0;
         0, 0, 0, 0, 1, t, 0;
         0, 0, 0, 0, 0, 1, 0;
         0, 0, 0, 0, 0, 0, 1] := by
  rw [coe_rootSubgroupPoints, toAdd_ofAdd, rootMatrix_inl, rootDividedSquareMatrix_inl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [raisingMatrix]

/-- The short negative simple-root point `x_{-α₁}(t)`, written out. -/
theorem coe_rootSubgroupPoints_inr_zero (A : Type v) [CommRing A] (t : A) :
    ((rootSubgroupPoints (.inr 0) A (Multiplicative.ofAdd t) :
        _root_.Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A) =
      !![1, 0, 0, 0, 0, 0, 0;
         t, 1, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0;
         0, 0, t, 1, 0, 0, 0;
         0, 0, t ^ 2, 2 * t, 1, 0, 0;
         0, 0, 0, 0, 0, 1, 0;
         0, 0, 0, 0, 0, t, 1] := by
  rw [coe_rootSubgroupPoints, toAdd_ofAdd, rootMatrix_inr, rootDividedSquareMatrix_inr]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [loweringMatrix, Matrix.single, mul_comm]

/-- The long negative simple-root point `x_{-α₂}(t)`, written out. -/
theorem coe_rootSubgroupPoints_inr_one (A : Type v) [CommRing A] (t : A) :
    ((rootSubgroupPoints (.inr 1) A (Multiplicative.ofAdd t) :
        _root_.Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A) =
      !![1, 0, 0, 0, 0, 0, 0;
         0, 1, 0, 0, 0, 0, 0;
         0, t, 1, 0, 0, 0, 0;
         0, 0, 0, 1, 0, 0, 0;
         0, 0, 0, 0, 1, 0, 0;
         0, 0, 0, 0, t, 1, 0;
         0, 0, 0, 0, 0, 0, 1] := by
  rw [coe_rootSubgroupPoints, toAdd_ofAdd, rootMatrix_inr, rootDividedSquareMatrix_inr]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [loweringMatrix]

/-- The matrix of a point of the integral toral closure's split weight torus is the diagonal
matrix of the weight characters at that point. -/
theorem coe_weightTorusPoints_eq_diagonal (A : Type v) [CommRing A] (s : Fin 2 → Aˣ) :
    ((weightTorusPoints A s : _root_.Matrix.GeneralLinearGroup (Fin 7) A) :
        Matrix (Fin 7) (Fin 7) A) =
      Matrix.diagonal fun a => (torusCharacter s (weight a) : A) := by
  rw [coe_weightTorusPoints, TauCeti.UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
    Matrix.GeneralLinearGroup.coe_diagonal_apply]

/-! ## Closed subgroups and the pinning equation -/

/-- The represented integral root-subgroup coordinate map into the additive group is surjective. -/
theorem representedRootSubgroupCoordinateMap_surjective (k : Fin 2 ⊕ Fin 2) :
    Function.Surjective
      (TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupCoordinateMap rootGen cartanGen rep
        lattice.toAddSubgroup rep_kostantForm_mem_lattice k
        (isNilpotent_rep_serreRootGenerator k) latticeBasis).hom :=
  TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupCoordinateMap_surjective
    _ _ _ _ _ _ _ _ isUnit_one (rep_rootGenerator_latticeBasis k)
    (rep_rootGenerator_rep_rootGenerator_eq_zero k)

/-- The root-subgroup coordinate map remains surjective after adjoining the weight torus. -/
theorem rootSubgroupCoordinateMap_surjective (k : Fin 2 ⊕ Fin 2) :
    Function.Surjective
      (TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupToralCoordinateMap
        rootGen cartanGen rep lattice.toAddSubgroup
        rep_kostantForm_mem_lattice
        isNilpotent_rep_serreRootGenerator latticeBasis weight k).hom :=
  TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupToralCoordinateMap_surjective_of_surjective
    _ _ _ _ _ _ _ _ k (representedRootSubgroupCoordinateMap_surjective k)

/-- Every numbered simple root subgroup is a closed copy of the additive group. -/
instance isClosedImmersion_rootSubgroup (k : Fin 2 ⊕ Fin 2) :
    IsClosedImmersion (rootSubgroup k).hom.hom.left :=
  TauCeti.UniversalEnvelopingAlgebra.isClosedImmersion_kostantRootSubgroupToToral_of_surjective
    rootGen cartanGen rep lattice.toAddSubgroup
    rep_kostantForm_mem_lattice
    isNilpotent_rep_serreRootGenerator latticeBasis weight k
    (rootSubgroupCoordinateMap_surjective k)

/-- The weights make the rank-two split weight torus a closed immersion into the integral toral
closure. -/
instance isClosedImmersion_weightTorus : IsClosedImmersion weightTorus.hom.hom.left :=
  TauCeti.UniversalEnvelopingAlgebra.isClosedImmersion_kostantWeightTorusToToral
    _ _ _ _ _ _ _ _ span_range_weight_eq_top

/-- The scheme-level pinning equation: conjugation by the weight torus acts on each numbered
simple root subgroup through the corresponding type-`G₂` root character. -/
-- Not `@[simp]`: `simp` does not match its left-hand side, even with the lemma alone; use `rw`.
theorem weightTorus_conj_rootSubgroup (k : Fin 2 ⊕ Fin 2)
    (A : Type) [CommRing A]
    (s : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (SplitTorus.groupScheme ℤ (Fin 2)).X)
    (u : A) :
    (s ≫ weightTorus.hom.hom) *
        ((AdditiveGroup.groupSchemePointMulEquiv A)
            ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
              (Multiplicative.ofAdd u)) ≫ (rootSubgroup k).hom.hom) *
        (s ≫ weightTorus.hom.hom)⁻¹ =
      (AdditiveGroup.schemePointsMulEquiv A).symm
          (Multiplicative.ofAdd
            ((TauCeti.torusCharacter
              (SplitTorus.schemePointsMulEquiv (R := ℤ) (A := A) s)
                (rootWeight k) : A) * u)) ≫
        (rootSubgroup k).hom.hom :=
  TauCeti.UniversalEnvelopingAlgebra.kostantWeightTorusToToral_conj_kostantRootSubgroupToToralParam
    _ _ _ _ _ _ _ isCartanWeightVector_latticeBasis
    isNilpotent_rep_serreRootGenerator A (lie_cartanGenerator_rootGenerator k) s u

/-- The pinning equation on matrix-valued points: conjugation by a point `s` of the weight torus
rescales the parameter of each numbered simple root subgroup by the corresponding type-`G₂` root
character evaluated at `s`. -/
@[simp]
theorem weightTorusPoints_conj_rootSubgroupPoints (k : Fin 2 ⊕ Fin 2) (A : Type v) [CommRing A]
    (s : Fin 2 → Aˣ) (u : Multiplicative A) :
    weightTorusPoints A s * rootSubgroupPoints k A u * (weightTorusPoints A s)⁻¹ =
      rootSubgroupPoints k A
        (Multiplicative.ofAdd
          ((TauCeti.torusCharacter s (rootWeight k) : A) * Multiplicative.toAdd u)) :=
  TauCeti.UniversalEnvelopingAlgebra.kostantToralWeightTorusPoints_conj_rootSubgroupPoints
    rootGen cartanGen rep lattice.toAddSubgroup rep_kostantForm_mem_lattice
    isNilpotent_rep_serreRootGenerator latticeBasis weight
    isCartanWeightVector_latticeBasis (lie_cartanGenerator_rootGenerator k) A s u

end IntegralToralClosure

end TauCeti.G2ShortRoot
