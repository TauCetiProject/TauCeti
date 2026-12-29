/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import TauCeti.AlgebraicTopology.Singular.DiskSphere
public import TauCeti.Topology.CWComplex.Abstract.AttachCells
import TauCeti.AlgebraicTopology.Cellular.Boundary
import TauCeti.AlgebraicTopology.Cellular.Homology

/-!
# The relative homology of a cell attachment

Let `Y` be a Hausdorff space obtained from `X` by attaching `n`-disks along `f : X ⟶ Y`, in the
sense of Mathlib's `HomotopicalAlgebra.AttachCells`. This file computes the singular homology of the
pair `(Y, X)` with coefficients in an object `R` of an abelian category: it vanishes outside degree
`n`, and in degree `n` the characteristic maps of the cells, read as maps of pairs
`(Dⁿ, Sⁿ⁻¹) ⟶ (Y, X)`, induce an isomorphism `∐ᵢ Hₙ(Dⁿ, Sⁿ⁻¹; R) ≅ Hₙ(Y, X; R)`.

The attachment is a relative CW complex with cells of dimension `n` only, whose pair of consecutive
skeleta in dimension `n` is `(Y, X)`, so these are the statements about cellular chain groups
`TauCeti.isZero_singularHomology_skeletonPair_of_ne` and
`TauCeti.ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap`.

## Main results

* `HomotopicalAlgebra.AttachCells.isZero_singularHomology_topPairOf_of_ne`:
  `Hₖ(Y, X; R) = 0` for `k ≠ n`.
* `HomotopicalAlgebra.AttachCells.isIso_sigmaDesc_singularHomologyMap`: the characteristic maps
  induce an isomorphism from the coproduct of the homology of the disk pairs onto `Hₙ(Y, X; R)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Lemma 2.34.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex TauCeti

universe w v u

namespace HomotopicalAlgebra.AttachCells

variable {X Y : TopCat.{w}} {f : X ⟶ Y} {n : ℕ}
  (c : AttachCells.{w} (TopCat.RelativeCWComplex.basicCell n) f)

/-- The classical relative CW structure of a cell attachment, relative to the old space. -/
@[instance_reducible]
private def relCWComplex : RelCWComplex (univ : Set Y) (range f) :=
  c.toRelativeCWComplex.toRelCWComplex

/-- Exactness of coproducts indexed by the attached cells, read on the cells of the classical
relative CW structure. -/
private lemma hasExactColimitsOfShape_cell {A : Type u} [Category.{v} A] [HasCoproducts.{w} A]
    {ι : Type w} (e : ι ≃ c.ι) [HasExactColimitsOfShape (Discrete ι) A] :
    letI := c.relCWComplex
    HasExactColimitsOfShape (Discrete (RelCWComplex.cell (univ : Set Y) n)) A :=
  letI := c.relCWComplex
  .of_domain_equivalence A (Discrete.equivalence (e.trans c.cellToRelCWComplexEquiv.symm))

variable [T2Space Y] (hf : IsEmbedding f)

/-- The map from the pair of consecutive skeleta in the dimension of the cells to the pair
`(Y, X)`, through the identification of `Y` with the larger skeleton and of `X` with the smaller
one. -/
private def skeletonPairHom :
    letI := c.relCWComplex
    skeletonPair (univ : Set Y) n ⟶ TopPair.of f hf :=
  letI := c.relCWComplex
  let u := skeletonObjIsoOfEqUniv (c.skeletonLT_toRelCWComplex_eq_univ n.lt_succ_self)
  let r := skeletonObjIsoOfRangeEq (f := f.hom) hf (c.skeletonLT_toRelCWComplex le_rfl).symm
  TopPair.ofHom u.hom r.inv (by
    rw [← cancel_epi r.hom, ← Category.assoc, ← Category.assoc, r.hom_inv_id]
    -- The map of the pair `(Y, X)` is `f`, which is `TopCat.ofHom f.hom`, by definition.
    exact (Category.id_comp f).trans
      (skeletonObjIsoOfRangeEq_hom_comp_map_comp (f := f.hom) hf _ _).symm)

private lemma skeletonPairHom_fst :
    letI := c.relCWComplex
    TopPair.Hom.fst (c.skeletonPairHom hf) =
      (skeletonObjIsoOfEqUniv (c.skeletonLT_toRelCWComplex_eq_univ n.lt_succ_self)).hom :=
  rfl

private lemma skeletonPairHom_snd :
    letI := c.relCWComplex
    TopPair.Hom.snd (c.skeletonPairHom hf) =
      (skeletonObjIsoOfRangeEq (f := f.hom) hf (c.skeletonLT_toRelCWComplex le_rfl).symm).inv :=
  rfl

/-- On ambient spaces, `skeletonPairHom` is the inclusion of the skeleton. -/
private lemma skeletonPairHom_fst_apply :
    letI := c.relCWComplex
    ∀ y, TopPair.Hom.fst (c.skeletonPairHom hf) y = y.val := by
  let := c.relCWComplex
  intro y
  rw [skeletonPairHom_fst]
  exact skeletonObjIsoOfEqUniv_hom_apply _ y

private lemma isIso_skeletonPairHom :
    letI := c.relCWComplex
    IsIso (c.skeletonPairHom hf) := by
  let := c.relCWComplex
  have : IsIso (TopPair.Hom.fst (c.skeletonPairHom hf)) := by
    rw [skeletonPairHom_fst]
    infer_instance
  have : IsIso (TopPair.Hom.snd (c.skeletonPairHom hf)) := by
    rw [skeletonPairHom_snd]
    infer_instance
  exact TopPair.isIso_of_isIso_fst_of_surjective_snd _
    (ConcreteCategory.bijective_of_isIso (TopPair.Hom.snd (c.skeletonPairHom hf))).2

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- **Attaching `n`-cells creates relative homology only in degree `n`**: if the Hausdorff space
`Y` is obtained from `X` by attaching `n`-disks along `f`, then `Hₖ(Y, X; R) = 0` for `k ≠ n`.
Coproducts indexed by the cells, or by a type `ι` in bijection `e` with them, must be exact in the
coefficient category. -/
theorem isZero_singularHomology_topPairOf_of_ne {ι : Type w} (e : ι ≃ c.ι)
    [HasExactColimitsOfShape (Discrete ι) A] {k : ℕ} (hk : k ≠ n) :
    IsZero ((TopPair.of f hf).singularHomology R k) := by
  let := c.relCWComplex
  have := c.hasExactColimitsOfShape_cell (A := A) e
  have := c.isIso_skeletonPairHom hf
  exact (isZero_singularHomology_skeletonPair_of_ne (univ : Set Y) R hk).of_iso
    (asIso (TopPair.singularHomologyMap (c.skeletonPairHom hf) R k)).symm

/-- **The relative homology of a cell attachment is the coproduct of that of its cells.** Let the
Hausdorff space `Y` be obtained from `X` by attaching `n`-disks along `f`, and let
`χ i : (Dⁿ, Sⁿ⁻¹) ⟶ (Y, X)` be the maps of pairs which on the disks are the inclusions of the cells,
indexed by `ι` through `e`. Then the `χ i` induce an isomorphism
`∐ᵢ Hₙ(Dⁿ, Sⁿ⁻¹; R) ≅ Hₙ(Y, X; R)`. Coproducts indexed by the cells must be exact in the
coefficient category. -/
theorem isIso_sigmaDesc_singularHomologyMap {ι : Type w} (e : ι ≃ c.ι)
    [HasExactColimitsOfShape (Discrete ι) A] (χ : ι → (diskBoundaryPair.{w} n ⟶ TopPair.of f hf))
    (hχ : ∀ i, TopPair.Hom.fst (χ i) = c.cell (e i)) :
    IsIso (Sigma.desc fun i ↦ TopPair.singularHomologyMap (χ i) R n) := by
  let := c.relCWComplex
  have := c.hasExactColimitsOfShape_cell (A := A) e
  have := c.isIso_skeletonPairHom hf
  let e' := e.trans c.cellToRelCWComplexEquiv.symm
  -- The `χ i` are the characteristic maps of the classical structure.
  have hcomp (i : ι) :
      characteristicCellPairMap (univ : Set Y) (e' i) ≫ c.skeletonPairHom hf = χ i := by
    refine TopPair.hom_ext_of_fst _ ?_
    ext z
    rw [hχ, TopPair.Hom.fst_comp]
    -- The ambient spaces of the disk pair and of the skeletal pair are `TopCat.disk n` and the
    -- skeleton only up to unfolding, so the equations are composed as terms.
    refine (c.skeletonPairHom_fst_apply hf _).trans ?_
    refine (coe_characteristicCellPairMap_fst_apply_eq_map_diskHomeomorphClosedBall
      (univ : Set Y) (e' i) z).trans ?_
    refine (c.map_cellToRelCWComplexEquiv_symm (e i) _).trans ?_
    rw [Homeomorph.symm_apply_apply]
  -- So the map in question is the inverse of the isomorphism of the cellular chain group.
  have hfac : (Sigma.desc fun i ↦ TopPair.singularHomologyMap (χ i) R n) =
      (Sigma.whiskerEquiv e' fun _ ↦ (singularHomologyDiskBoundaryPairIso R n).symm).hom ≫
        (cellularChainGroupIso (univ : Set Y) R n).inv ≫
          TopPair.singularHomologyMap (c.skeletonPairHom hf) R n := by
    ext i
    simp [ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap_assoc,
      ← hcomp, TopPair.singularHomologyMap_comp]
  rw [hfac]
  infer_instance

end HomotopicalAlgebra.AttachCells
