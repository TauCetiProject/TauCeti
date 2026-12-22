/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Permutation
public import TauCeti.AlgebraicTopology.Cellular.Equivariant
public import TauCeti.RepresentationTheory.FreeOfBasis
public import TauCeti.Topology.CWComplex.Classical.Covering
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RepresentationTheory.Rep.Iso

import TauCeti.RepresentationTheory.Rep.Free

/-!
# The cellular chains of a lifted CW structure are free over the group ring

Let `p : E → B` be the quotient covering map of a free action of a group `G` on `E`
(`IsQuotientCoveringMap p G`), and let `C` be a CW complex in the Hausdorff space `B`. Then
`p ⁻¹' C` carries the lifted CW structure `TauCeti.cwComplexPreimage`, and `G` permutes its
cells freely, with one orbit over each cell of `C`, translating characteristic maps
(`TauCeti.map_smul_cellPreimage`).

Translation by `g` is therefore cellular (`TauCeti.isCellular_preimageSMul`) and sends the
cellular basis vector of a lifted cell to that of its translate. With coefficients in a ring `R`,
this makes each cellular chain group of `p ⁻¹' C`, the relative homology of consecutive skeleta of
`p ⁻¹' C` with coefficients in `R`, a representation of `G`
(`TauCeti.cellularChainRepresentation`), on which `g` acts by the chain map of the translation.
The cellular differentials are `G`-equivariant, so the cellular chain complex of `p ⁻¹' C` is a
chain complex of representations (`TauCeti.cellularChainComplexRep`), whose underlying chain
complex of `R`-modules is the cellular chain complex of `p ⁻¹' C`
(`TauCeti.cellularChainComplexRepForget₂Iso`).

Over a commutative ring `R`, each of its terms is free over `R[G]`, with basis one chosen lift of
each cell of `C` (`TauCeti.cellularChainRepIsoFree`): for a choice `s` of lifts, the basis vector of
the lifted cell `g • s i` corresponds to the generator `single i (single g 1)` of
`Rep.free R G (cell C n)`. So the coefficient of `g` in the coordinate at `i` of a chain is its
cellular coefficient on the lifted cell `g • s i`
(`TauCeti.coeff_cellularChainRepIsoFree_hom_hom_apply`). In each dimension in which `C` has finitely
many cells, the term is therefore finitely generated over `R[G]`
(`TauCeti.finite_cellularChainComplexRep_X`).

## Main definitions

* `TauCeti.cellularChainRepresentation`: the action of `G` on a cellular chain group of the lift.
* `TauCeti.cellularChainComplexRep`: the cellular chain complex of the lift, as a chain complex
  of representations of `G`.
* `TauCeti.cellularChainComplexRepForget₂Iso`: forgetting the action, it is the cellular chain
  complex of the lift.
* `TauCeti.cellularChainRepIsoFree`: each of its terms is the free representation on the cells
  of `C`.
* `TauCeti.cellularChainComplexRepXIsoFree`: the same, for the terms of the chain complex of
  representations, given lifts of the cells in every dimension.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Section I.4, free `G`-complexes
  and their cellular chains.
* T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Section II.1.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex

universe w

namespace TauCeti

variable {E B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  (C : Set B) {G : Type w} [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G)

variable [T2Space B] [CWComplex C]

section ChainComplex

variable (R : Type w) [Ring R]

/-- Translation by `g` sends the cellular basis vector of a lifted cell to that of its translate;
this is `TauCeti.cellularChainRepresentation_cellularChainBasis` before the representation is
assembled. -/
private lemma cellularChainGroupMap_preimageSMul_cellularChainBasis (g : G) {n : ℕ}
    (c : letI := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n) :
    letI := cwComplexPreimage C hG.isCoveringMap
    letI := cellPreimageMulAction C hG n
    haveI := hG.isCoveringMap.t2Space
    cellularChainGroupMap _ _ (isCellular_preimageSMul C hG g) (ModuleCat.of R R) n
        (cellularChainBasis (p ⁻¹' C) R n c) =
      cellularChainBasis (p ⁻¹' C) R n (g • c) := by
  let := cwComplexPreimage C hG.isCoveringMap
  let := cellPreimageMulAction C hG n
  have := hG.isCoveringMap.t2Space
  exact cellularChainGroupMap_cellularChainBasis _ _ _ R fun x _ _ ↦
    (coe_preimageSMul_apply C hG g _).trans (map_smul_cellPreimage C hG g c x).symm

/-- The action of `G` on the `n`-th cellular chain group of the lift `p ⁻¹' C` of `C`, in which
`g` acts by the chain map of translation by `g`. -/
def cellularChainRepresentation (n : ℕ) :
    letI := cwComplexPreimage C hG.isCoveringMap
    haveI := hG.isCoveringMap.t2Space
    Representation R G (cellularChainGroup (p ⁻¹' C) (ModuleCat.of R R) n : ModuleCat R) :=
  letI := cwComplexPreimage C hG.isCoveringMap
  haveI := hG.isCoveringMap.t2Space
  cellularActionRepresentation (p ⁻¹' C) (preimageSMul C hG)
    (isCellular_preimageSMul C hG) (preimageSMul_one C hG) (preimageSMul_mul C hG)
    (ModuleCat.of R R) n

/-- `TauCeti.cellularChainRepresentation` is `TauCeti.cellularActionRepresentation` specialized to
the covering translations `TauCeti.preimageSMul`. -/
theorem cellularChainRepresentation_eq_cellularActionRepresentation (n : ℕ) :
    letI := cwComplexPreimage C hG.isCoveringMap
    haveI := hG.isCoveringMap.t2Space
    cellularChainRepresentation C hG R n =
      cellularActionRepresentation (p ⁻¹' C) (preimageSMul C hG)
        (isCellular_preimageSMul C hG) (preimageSMul_one C hG) (preimageSMul_mul C hG) R n :=
  (rfl)

/-- An element `g` acts on the cellular chains of the lift by the chain map of translation by
`g`. -/
@[simp]
lemma cellularChainRepresentation_apply (n : ℕ) (g : G) :
    letI := cwComplexPreimage C hG.isCoveringMap
    haveI := hG.isCoveringMap.t2Space
    cellularChainRepresentation C hG R n g =
      (cellularChainGroupMap _ _ (isCellular_preimageSMul C hG g) (ModuleCat.of R R) n).hom := by
  let := cwComplexPreimage C hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  unfold cellularChainRepresentation
  exact cellularActionRepresentation_apply _ _ _ _ _ _ _ _

/-- An element `g` sends the cellular basis vector of a lifted cell to that of its translate.
This is not a `simp` lemma: `simp` unfolds `TauCeti.cellularChainBasis` by
`TauCeti.cellularChainBasis_apply` first. -/
lemma cellularChainRepresentation_cellularChainBasis {n : ℕ} (g : G)
    (c : letI := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n) :
    letI := cwComplexPreimage C hG.isCoveringMap
    letI := cellPreimageMulAction C hG n
    haveI := hG.isCoveringMap.t2Space
    cellularChainRepresentation C hG R n g (cellularChainBasis (p ⁻¹' C) R n c) =
      cellularChainBasis (p ⁻¹' C) R n (g • c) :=
  by
    let := cwComplexPreimage C hG.isCoveringMap
    have := hG.isCoveringMap.t2Space
    rw [cellularChainRepresentation_apply]
    exact cellularChainGroupMap_preimageSMul_cellularChainBasis C hG R g c

/-- The cellular differential of the lift is `G`-equivariant, so it is a morphism of
representations. -/
def cellularDifferentialRep (n : ℕ) :
    Rep.of (cellularChainRepresentation C hG R (n + 1)) ⟶
      Rep.of (cellularChainRepresentation C hG R n) :=
  letI := cwComplexPreimage C hG.isCoveringMap
  haveI := hG.isCoveringMap.t2Space
  cellularActionDifferential (p ⁻¹' C) (preimageSMul C hG)
    (isCellular_preimageSMul C hG) (preimageSMul_one C hG) (preimageSMul_mul C hG)
    (ModuleCat.of R R) n

/-- `TauCeti.cellularDifferentialRep` is `TauCeti.cellularActionDifferential` specialized to
`TauCeti.preimageSMul`, transported along
`TauCeti.cellularChainRepresentation_eq_cellularActionRepresentation`. -/
theorem cellularDifferentialRep_eq_cellularActionDifferential (n : ℕ) :
    letI := cwComplexPreimage C hG.isCoveringMap
    haveI := hG.isCoveringMap.t2Space
    cellularDifferentialRep C hG R n =
      eqToHom (congrArg Rep.of
          (cellularChainRepresentation_eq_cellularActionRepresentation C hG R (n + 1))) ≫
        cellularActionDifferential (p ⁻¹' C) (preimageSMul C hG)
          (isCellular_preimageSMul C hG) (preimageSMul_one C hG) (preimageSMul_mul C hG) R n ≫
        eqToHom (congrArg Rep.of
          (cellularChainRepresentation_eq_cellularActionRepresentation C hG R n)).symm := by
  let := cwComplexPreimage C hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The underlying linear map of `TauCeti.cellularDifferentialRep` is the cellular
differential. -/
@[simp]
lemma cellularDifferentialRep_hom_toLinearMap (n : ℕ) :
    letI := cwComplexPreimage C hG.isCoveringMap
    haveI := hG.isCoveringMap.t2Space
    (cellularDifferentialRep C hG R n).hom.toLinearMap =
      (cellularDifferential (p ⁻¹' C) (ModuleCat.of R R) n).hom := by
  let := cwComplexPreimage C hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  unfold cellularDifferentialRep
  exact cellularActionDifferential_hom_toLinearMap _ _ _ _ _ _ _

/-- **The cellular chain complex of the lift is a chain complex of representations of `G`**: its
terms are the representations `TauCeti.cellularChainRepresentation` and its differentials are the
cellular differentials. -/
def cellularChainComplexRep : ChainComplex (Rep.{w} R G) ℕ :=
  letI := cwComplexPreimage C hG.isCoveringMap
  haveI := hG.isCoveringMap.t2Space
  cellularActionComplex (p ⁻¹' C) (preimageSMul C hG)
    (isCellular_preimageSMul C hG) (preimageSMul_one C hG) (preimageSMul_mul C hG)
    (ModuleCat.of R R)

/-- `TauCeti.cellularChainComplexRep` is `TauCeti.cellularActionComplex` specialized to
`TauCeti.preimageSMul`. -/
theorem cellularChainComplexRep_eq_cellularActionComplex :
    letI := cwComplexPreimage C hG.isCoveringMap
    haveI := hG.isCoveringMap.t2Space
    cellularChainComplexRep C hG R =
      cellularActionComplex (p ⁻¹' C) (preimageSMul C hG)
        (isCellular_preimageSMul C hG) (preimageSMul_one C hG) (preimageSMul_mul C hG) R :=
  (rfl)

/-- The objects of `TauCeti.cellularChainComplexRep` are the representations
`TauCeti.cellularChainRepresentation`. -/
@[simp]
lemma cellularChainComplexRep_X (n : ℕ) :
    (cellularChainComplexRep C hG R).X n = Rep.of (cellularChainRepresentation C hG R n) := by
  let := cwComplexPreimage C hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  unfold cellularChainComplexRep cellularChainRepresentation
  exact cellularActionComplex_X _ _ _ _ _ _ _

/-- The differentials of `TauCeti.cellularChainComplexRep` are the equivariant cellular
differentials, transported across `TauCeti.cellularChainComplexRep_X`. -/
@[simp]
lemma cellularChainComplexRep_d (n : ℕ) :
    (cellularChainComplexRep C hG R).d (n + 1) n =
      eqToHom (cellularChainComplexRep_X C hG R (n + 1)) ≫ cellularDifferentialRep C hG R n ≫
        eqToHom (cellularChainComplexRep_X C hG R n).symm := by
  let := cwComplexPreimage C hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  unfold cellularChainComplexRep cellularDifferentialRep
  exact cellularActionComplex_d _ _ _ _ _ _ n

/-- **Forgetting the action of `G`, `TauCeti.cellularChainComplexRep` is the cellular chain
complex of the lift**: the components of this isomorphism are transports along equalities of
objects that hold by definition. -/
def cellularChainComplexRepForget₂Iso :
    letI := cwComplexPreimage C hG.isCoveringMap
    haveI := hG.isCoveringMap.t2Space
    ((forget₂ (Rep.{w} R G) (ModuleCat.{w} R)).mapHomologicalComplex _).obj
        (cellularChainComplexRep C hG R) ≅
      cellularChainComplex (p ⁻¹' C) (ModuleCat.of R R) :=
  letI := cwComplexPreimage C hG.isCoveringMap
  haveI := hG.isCoveringMap.t2Space
  (cellularActionComplexForget₂Iso (p ⁻¹' C) (preimageSMul C hG)
    (isCellular_preimageSMul C hG) (preimageSMul_one C hG) (preimageSMul_mul C hG)
    (ModuleCat.of R R)).symm

/-- The components of `TauCeti.cellularChainComplexRepForget₂Iso` are the transports along the
equalities of objects that hold by definition. -/
@[simp]
lemma cellularChainComplexRepForget₂Iso_hom_f (n : ℕ) :
    letI := cwComplexPreimage C hG.isCoveringMap
    haveI := hG.isCoveringMap.t2Space
    (cellularChainComplexRepForget₂Iso C hG R).hom.f n = eqToHom (by
      rw [Functor.mapHomologicalComplex_obj_X, cellularChainComplex_X, cellularChainComplexRep_X]
      rfl) := by
  let := cwComplexPreimage C hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  unfold cellularChainComplexRepForget₂Iso
  exact cellularActionComplexForget₂Iso_inv_f _ _ _ _ _ _ _

end ChainComplex

section Free

variable (R : Type w) [CommRing R] {n : ℕ}
  (s : cell C n → letI := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n)
  (hs : ∀ i, (cellPreimageEquiv C hG.isCoveringMap n (s i)).1 = i)

/-- Translation by `g` sends the cellular basis vector of the lifted cell `h • s i` to that of
`(g * h) • s i`. -/
private lemma cellularChainRepresentation_sigmaSMulLiftEquiv (g h : G) (i : cell C n) :
    letI := cwComplexPreimage C hG.isCoveringMap
    letI := cellPreimageMulAction C hG n
    haveI := hG.isCoveringMap.t2Space
    cellularChainRepresentation C hG R n g
        (cellularChainBasis (p ⁻¹' C) R n (sigmaSMulLiftEquiv C hG s hs ⟨i, h⟩)) =
      cellularChainBasis (p ⁻¹' C) R n (sigmaSMulLiftEquiv C hG s hs ⟨i, g * h⟩) := by
  let := cwComplexPreimage C hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  simp only [sigmaSMulLiftEquiv_apply, cellularChainRepresentation_cellularChainBasis, mul_smul]

/-- The isomorphism of `TauCeti.cellularChainRepIsoFree`, as an equivalence of
representations from the free representation. -/
private def freeEquivCellularChainRepresentation :
    (Representation.free R G (cell C n)).Equiv (cellularChainRepresentation C hG R n) :=
  letI := cwComplexPreimage C hG.isCoveringMap
  letI := cellPreimageMulAction C hG n
  haveI := hG.isCoveringMap.t2Space
  (cellularChainRepresentation C hG R n).freeEquivOfBasis (cellularChainBasis (p ⁻¹' C) R n)
    (sigmaSMulLiftEquiv C hG s hs) (cellularChainRepresentation_sigmaSMulLiftEquiv C hG R s hs)

/-- **The cellular chains of the lift are free over the group ring**, with basis one chosen lift
of each cell of `C`: given a lift `s i` of each `n`-cell `i` of `C`, the `n`-th cellular chain
group of `p ⁻¹' C` is isomorphic, as a representation of `G`, to the free representation on the
`n`-cells of `C`, the generator `single i (single g 1)` corresponding to the cellular basis vector
of the lifted cell `g • s i`. -/
def cellularChainRepIsoFree :
    Rep.of (cellularChainRepresentation C hG R n) ≅ Rep.free R G (cell C n) :=
  (Rep.mkIso (freeEquivCellularChainRepresentation C hG R s hs)).symm

/-- The generator `single i (single g 1)` of the free representation corresponds to the cellular
basis vector of the lifted cell `g • s i`. -/
@[simp]
lemma cellularChainRepIsoFree_inv_hom_single (i : cell C n) (g : G) :
    letI := cwComplexPreimage C hG.isCoveringMap
    letI := cellPreimageMulAction C hG n
    haveI := hG.isCoveringMap.t2Space
    (cellularChainRepIsoFree C hG R s hs).inv.hom (Finsupp.single i (MonoidAlgebra.single g 1)) =
      cellularChainBasis (p ⁻¹' C) R n (g • s i) := by
  let := cwComplexPreimage C hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  let := cellPreimageMulAction C hG n
  rw [cellularChainRepIsoFree, Iso.symm_inv, Rep.mkIso_hom_hom_apply]
  exact (Representation.freeEquivOfBasis_single (cellularChainRepresentation C hG R n)
    (cellularChainBasis (p ⁻¹' C) R n) (sigmaSMulLiftEquiv C hG s hs)
    (cellularChainRepresentation_sigmaSMulLiftEquiv C hG R s hs) i g 1).trans
      (by rw [one_smul, sigmaSMulLiftEquiv_apply])

/-- The cellular basis vector of the lifted cell `g • s i` corresponds to the generator
`single i (single g 1)` of the free representation. This is not a `simp` lemma: `simp` unfolds
`TauCeti.cellularChainBasis` by `TauCeti.cellularChainBasis_apply` first. -/
lemma cellularChainRepIsoFree_hom_hom_cellularChainBasis (i : cell C n) (g : G) :
    letI := cwComplexPreimage C hG.isCoveringMap
    letI := cellPreimageMulAction C hG n
    haveI := hG.isCoveringMap.t2Space
    (cellularChainRepIsoFree C hG R s hs).hom.hom (cellularChainBasis (p ⁻¹' C) R n (g • s i)) =
      Finsupp.single i (MonoidAlgebra.single g 1) := by
  rw [← cellularChainRepIsoFree_inv_hom_single C hG R s hs, Rep.hom_inv_apply]

/-- **The coordinates over the group ring are the cellular coefficients of the lifts**: the
coefficient of `g` in the coordinate at `i` of the image of a cellular chain `x` in the free
representation is the coefficient of `x` on the lifted cell `g • s i`. -/
@[simp]
lemma coeff_cellularChainRepIsoFree_hom_hom_apply
    (x : letI := cwComplexPreimage C hG.isCoveringMap
      haveI := hG.isCoveringMap.t2Space
      (cellularChainGroup (p ⁻¹' C) (ModuleCat.of R R) n : ModuleCat R)) (i : cell C n) (g : G) :
    letI := cwComplexPreimage C hG.isCoveringMap
    letI := cellPreimageMulAction C hG n
    haveI := hG.isCoveringMap.t2Space
    ((cellularChainRepIsoFree C hG R s hs).hom.hom x i).coeff g =
      (cellularChainBasis (p ⁻¹' C) R n).repr x (g • s i) := by
  let := cwComplexPreimage C hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  let := cellPreimageMulAction C hG n
  rw [cellularChainRepIsoFree, Iso.symm_hom, Rep.mkIso_inv_hom_apply]
  exact (Representation.coeff_freeEquivOfBasis_symm_apply _ _ _ _ x i g).trans
    (by rw [sigmaSMulLiftEquiv_apply])

end Free

section Complex

variable (R : Type w) [CommRing R]
  (s : ∀ n, cell C n → letI := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n)
  (hs : ∀ n i, (cellPreimageEquiv C hG.isCoveringMap n (s n i)).1 = i)

/-- The term of degree `n` of the equivariant cellular chain complex, as the free representation
on the `n`-cells of `C`, the generator at `i` corresponding to the lifted cell `s n i`. -/
def cellularChainComplexRepXIsoFree (n : ℕ) :
    (cellularChainComplexRep C hG R).X n ≅ Rep.free R G (cell C n) :=
  eqToIso (cellularChainComplexRep_X C hG R n) ≪≫ cellularChainRepIsoFree C hG R (s n) (hs n)

/-- `TauCeti.cellularChainComplexRepXIsoFree` is `TauCeti.cellularChainRepIsoFree`, transported
across `TauCeti.cellularChainComplexRep_X`. -/
@[simp]
lemma cellularChainComplexRepXIsoFree_hom (n : ℕ) :
    (cellularChainComplexRepXIsoFree C hG R s hs n).hom =
      eqToHom (cellularChainComplexRep_X C hG R n) ≫
        (cellularChainRepIsoFree C hG R (s n) (hs n)).hom := by
  simp [cellularChainComplexRepXIsoFree]

/-- The inverse of `TauCeti.cellularChainComplexRepXIsoFree` is that of
`TauCeti.cellularChainRepIsoFree`, transported across `TauCeti.cellularChainComplexRep_X`. -/
@[simp]
lemma cellularChainComplexRepXIsoFree_inv (n : ℕ) :
    (cellularChainComplexRepXIsoFree C hG R s hs n).inv =
      (cellularChainRepIsoFree C hG R (s n) (hs n)).inv ≫
        eqToHom (cellularChainComplexRep_X C hG R n).symm := by
  simp [cellularChainComplexRepXIsoFree]

end Complex

section Finite

variable (R : Type w) [CommRing R]

/-- The terms of the lifted cellular chain complex in the dimensions in which `C` has finitely many
cells are finitely generated modules over the group ring: each is free over the group ring, with
basis one chosen lift of each cell of `C`. -/
instance finite_cellularChainComplexRep_X (n : ℕ) [Finite (cell C n)] :
    Module.Finite (MonoidAlgebra R G)
      (Rep.toModuleMonoidAlgebra.obj ((cellularChainComplexRep C hG R).X n)) := by
  let := cwComplexPreimage C hG.isCoveringMap
  choose s hs using fun m i ↦
    exists_cellPreimageEquiv_fst_eq C hG.isCoveringMap hG.surjective (n := m) i
  exact .of_basis (Rep.asModuleBasisOfIsoFree (cellularChainComplexRepXIsoFree C hG R s hs n))

end Finite

end TauCeti
