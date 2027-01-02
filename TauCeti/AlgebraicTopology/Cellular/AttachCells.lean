/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import TauCeti.AlgebraicTopology.Cellular.Chains
public import TauCeti.AlgebraicTopology.Singular.DiskSphere
public import TauCeti.AlgebraicTopology.Singular.Triple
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
skeleta in dimension `n` is `(Y, X)` (`HomotopicalAlgebra.AttachCells.skeletonPairIso`), so these
are the statements about cellular chain groups
`TauCeti.isZero_singularHomology_skeletonPair_of_ne` and
`TauCeti.ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap`.

## Main definitions

* `HomotopicalAlgebra.AttachCells.skeletonPairIso`: the pair of consecutive skeleta in dimension
  `n` is isomorphic to `(Y, X)`.

## Main results

* `HomotopicalAlgebra.AttachCells.isZero_singularHomology_topPairOf_of_ne`:
  `Hₖ(Y, X; R) = 0` for `k ≠ n`.
* `HomotopicalAlgebra.AttachCells.isIso_sigmaDesc_singularHomologyMap`: the characteristic maps
  induce an isomorphism from the coproduct of the homology of the disk pairs onto `Hₙ(Y, X; R)`.
* `HomotopicalAlgebra.AttachCells.isZero_singularHomology_totalPair_of_isIso_singularHomologyδ`: if
  `Y` is obtained from `X` by attaching `n`-disks and the Hausdorff space `Z` from `Y` by attaching
  `(n + 1)`-disks, coproducts indexed by the cells are exact, and the connecting morphism
  `Hₙ₊₁(Z, Y; R) ⟶ Hₙ(Y, X; R)` is an isomorphism, then the homology of `(Z, X)` vanishes.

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

/-- Exactness of coproducts indexed by the attached cells, read on the cells of the classical
relative CW structure. -/
private lemma hasExactColimitsOfShape_cell {A : Type u} [Category.{v} A] [HasCoproducts.{w} A]
    {ι : Type w} (e : ι ≃ c.ι) [HasExactColimitsOfShape (Discrete ι) A] :
    letI := c.toRelativeCWComplex.toRelCWComplex
    HasExactColimitsOfShape (Discrete (RelCWComplex.cell (univ : Set Y) n)) A :=
  letI := c.toRelativeCWComplex.toRelCWComplex
  .of_domain_equivalence A (Discrete.equivalence (e.trans c.cellToRelCWComplexEquiv.symm))

variable [T2Space Y] (hf : IsEmbedding f)

/-- **A cell attachment as a skeletal pair**: the pair of consecutive skeleta in the dimension of
the cells is isomorphic to the pair `(Y, X)`, the larger skeleton being `Y` and the smaller one the
range of `f`. -/
def skeletonPairIso :
    letI := c.toRelativeCWComplex.toRelCWComplex
    skeletonPair (univ : Set Y) n ≅ TopPair.of f hf :=
  letI := c.toRelativeCWComplex.toRelCWComplex
  let u := skeletonObjIsoOfEqUniv (c.skeletonLT_toRelCWComplex_eq_univ n.lt_succ_self)
  let r := skeletonObjIsoOfRangeEq (f := f.hom) hf (c.skeletonLT_toRelCWComplex le_rfl).symm
  MorphismProperty.Comma.isoMk r.symm u (by
    rw [← cancel_epi r.hom]
    -- The functors of the comma category are identities, and the map of the pair `(Y, X)` is `f`,
    -- which is `TopCat.ofHom f.hom`, by definition.
    exact (r.hom_inv_id_assoc f).trans
      (skeletonObjIsoOfRangeEq_hom_comp_map_comp (f := f.hom) hf _ _).symm)

/-- On ambient spaces, `skeletonPairIso` is the inclusion of the skeleton. -/
lemma skeletonPairIso_hom_fst_apply :
    letI := c.toRelativeCWComplex.toRelCWComplex
    ∀ y, TopPair.Hom.fst (c.skeletonPairIso hf).hom y = y.val :=
  -- The first component of `skeletonPairIso` is `skeletonObjIsoOfEqUniv` by definition.
  letI := c.toRelativeCWComplex.toRelCWComplex
  skeletonObjIsoOfEqUniv_hom_apply _

/-- On subspaces, `skeletonPairIso` followed by `f` is the inclusion of the skeleton. -/
lemma map_skeletonPairIso_hom_snd_apply :
    letI := c.toRelativeCWComplex.toRelCWComplex
    ∀ y, f (TopPair.Hom.snd (c.skeletonPairIso hf).hom y) = y.val := by
  let := c.toRelativeCWComplex.toRelCWComplex
  intro y
  -- The map of the pair `(Y, X)` is `f`, and that of the skeletal pair is an inclusion.
  exact (TopPair.Hom.w_apply (c.skeletonPairIso hf).hom y).trans
    (c.skeletonPairIso_hom_fst_apply hf _)

/-- On ambient spaces, the inverse of `skeletonPairIso` does not change the points. -/
lemma skeletonPairIso_inv_fst_apply :
    letI := c.toRelativeCWComplex.toRelCWComplex
    ∀ y, (TopPair.Hom.fst (c.skeletonPairIso hf).inv y).val = y := by
  let := c.toRelativeCWComplex.toRelCWComplex
  intro y
  exact (c.skeletonPairIso_hom_fst_apply hf _).symm.trans <|
    ConcreteCategory.congr_hom (congrArg TopPair.Hom.fst (c.skeletonPairIso hf).inv_hom_id) y

/-- On subspaces, the inverse of `skeletonPairIso` is `f`. -/
lemma skeletonPairIso_inv_snd_apply :
    letI := c.toRelativeCWComplex.toRelCWComplex
    ∀ x, (TopPair.Hom.snd (c.skeletonPairIso hf).inv x).val = f x := by
  let := c.toRelativeCWComplex.toRelCWComplex
  intro x
  exact (c.map_skeletonPairIso_hom_snd_apply hf _).symm.trans <| congrArg f <|
    ConcreteCategory.congr_hom (congrArg TopPair.Hom.snd (c.skeletonPairIso hf).inv_hom_id) x

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- **Attaching `n`-cells creates relative homology only in degree `n`**: if the Hausdorff space
`Y` is obtained from `X` by attaching `n`-disks along `f`, then `Hₖ(Y, X; R) = 0` for `k ≠ n`.
Coproducts indexed by the cells, or by a type `ι` in bijection `e` with them, must be exact in the
coefficient category. -/
theorem isZero_singularHomology_topPairOf_of_ne {ι : Type w} (e : ι ≃ c.ι)
    [HasExactColimitsOfShape (Discrete ι) A] {k : ℕ} (hk : k ≠ n) :
    IsZero ((TopPair.of f hf).singularHomology R k) := by
  let := c.toRelativeCWComplex.toRelCWComplex
  have := c.hasExactColimitsOfShape_cell (A := A) e
  exact (isZero_singularHomology_skeletonPair_of_ne (univ : Set Y) R hk).of_iso
    (TopPair.singularHomologyMapIso R (c.skeletonPairIso hf) k).symm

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
  let := c.toRelativeCWComplex.toRelCWComplex
  have := c.hasExactColimitsOfShape_cell (A := A) e
  let e' := e.trans c.cellToRelCWComplexEquiv.symm
  -- The `χ i` are the characteristic maps of the classical structure.
  have hcomp (i : ι) :
      characteristicCellPairMap (univ : Set Y) (e' i) ≫ (c.skeletonPairIso hf).hom = χ i := by
    refine TopPair.hom_ext_of_fst _ ?_
    ext z
    rw [hχ, TopPair.Hom.fst_comp]
    -- The ambient spaces of the disk pair and of the skeletal pair are `TopCat.disk n` and the
    -- skeleton only up to unfolding, so the equations are composed as terms.
    refine (c.skeletonPairIso_hom_fst_apply hf _).trans ?_
    refine (coe_characteristicCellPairMap_fst_apply_eq_map_diskHomeomorphClosedBall
      (univ : Set Y) (e' i) z).trans ?_
    refine (c.map_cellToRelCWComplexEquiv_symm (e i) _).trans ?_
    rw [Homeomorph.symm_apply_apply]
  -- So the map in question is the inverse of the isomorphism of the cellular chain group.
  have hfac : (Sigma.desc fun i ↦ TopPair.singularHomologyMap (χ i) R n) =
      (Sigma.whiskerEquiv e' fun _ ↦ (singularHomologyDiskBoundaryPairIso R n).symm).hom ≫
        (cellularChainGroupIso (univ : Set Y) R n).inv ≫
          (TopPair.singularHomologyMapIso R (c.skeletonPairIso hf) n).hom := by
    ext i
    simp [ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap_assoc,
      ← hcomp, TopPair.singularHomologyMap_comp]
  rw [hfac]
  infer_instance

/-- **Cells of adjacent dimensions that cancel create no relative homology.** Let `Y` be
obtained from `X` by attaching `m`-disks and the Hausdorff space `Z` from `Y` by attaching
`(m + 1)`-disks, and suppose that coproducts indexed by the cells are exact in the coefficient
category. Then the homology of `(Z, X)` vanishes as soon as the connecting morphism
`Hₘ₊₁(Z, Y; R) ⟶ Hₘ(Y, X; R)` is an isomorphism. -/
theorem isZero_singularHomology_totalPair_of_isIso_singularHomologyδ {T : TopTriple.{w}}
    [T2Space T.fst] {m : ℕ}
    (c₁ : AttachCells.{w} (TopCat.RelativeCWComplex.basicCell m) T.innerMap)
    (c₂ : AttachCells.{w} (TopCat.RelativeCWComplex.basicCell (m + 1)) T.outerMap)
    [HasExactColimitsOfShape (Discrete c₁.ι) A] [HasExactColimitsOfShape (Discrete c₂.ι) A]
    (hδ : IsIso (T.singularHomologyδ R (m + 1) m rfl)) (n : ℕ) :
    IsZero ((TopTriple.totalPair.obj T).singularHomology R n) := by
  have : T2Space T.snd := T.isEmbedding_outerMap.t2Space
  have h {k : ℕ} (hk : k ≠ m) : IsZero ((TopTriple.innerPair.obj T).singularHomology R k) :=
    c₁.isZero_singularHomology_topPairOf_of_ne T.isEmbedding_innerMap R (Equiv.refl _) hk
  have h' {k : ℕ} (hk : k ≠ m + 1) :
      IsZero ((TopTriple.outerPair.obj T).singularHomology R k) :=
    c₂.isZero_singularHomology_topPairOf_of_ne T.isEmbedding_outerMap R (Equiv.refl _) hk
  refine (T.singularHomology_exact_total R n).isZero_X₂ ?_ ?_
  · obtain rfl | hn := eq_or_ne n m
    · exact (cancel_epi (T.singularHomologyδ R (n + 1) n rfl)).1
        ((T.singularHomologyδ_comp R (n + 1) n rfl).trans comp_zero.symm)
    · exact (h hn).eq_of_src _ _
  · obtain rfl | hn := eq_or_ne n (m + 1)
    · exact (cancel_mono (T.singularHomologyδ R (m + 1) m rfl)).1
        ((T.comp_singularHomologyδ R (m + 1) m rfl).trans zero_comp.symm)
    · exact (h' hn).eq_of_tgt _ _

end HomotopicalAlgebra.AttachCells
