/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.D4.Tripled.Datum
public import TauCeti.Algebra.Lie.D4.Tripled.Frobenius
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Subgroup
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.OperatorCongr

/-!
# Realization of the tripled D₄ Chevalley datum

The full-weight Chevalley datum `TauCeti.D4Tripled.chevalleyDatum` on the pinned rational
D₄ Lie algebra and the represented twenty-four-dimensional tripled carrier
`TauCeti.D4Tripled.groupScheme`, built on `V(ϖ₁) ⊕ V(ϖ₃) ⊕ V(ϖ₄)`, define the same closed
subgroup scheme of `GL₂₄` over `ℤ`. Their Lie-algebra inputs differ: the datum acts through the
pinned Lie algebra and `TauCeti.DynkinType.serreLiftEquiv`, the carrier through the Serre
presentation of the tripled weight table. Their eight signed simple root operators on the integral
coordinate lattice agree, so their root-subgroup coordinate maps, and hence their defining Hopf
ideals, agree. The torus uses the same twenty-four tripled weights, in the same fundamental-weight
coordinates, in both constructions.

`TauCeti.D4Tripled.chevalleyDatumPointsEquiv` identifies their points over every commutative
ring without changing any matrix. It matches both signs of the simple root subgroups with the
same node and parameter and the entire torus with the same parameter, is natural in the value
ring, and intertwines the independently defined Frobenius maps. This is a realization of this
particular datum; it does not compare the datum with the simply connected datum
`TauCeti.DynkinType.scChevalleyDatum`, and it asserts no generation of all points by root
subgroups. The triality automorphism of the carrier is not transported here.

## Main definitions

* `TauCeti.D4Tripled.chevalleyDatumPointsEquiv`: the matrix-preserving isomorphism between
  the points of the datum and of the carrier over every commutative ring.

## Main results

* `TauCeti.D4Tripled.kostantToralDefiningIdeal_chevalleyDatum`,
  `TauCeti.D4Tripled.chevalleyDatum_groupScheme` and
  `TauCeti.D4Tripled.chevalleyDatum_points`: equality of the integral defining Hopf ideals, of
  the group schemes over `ℤ` and of the matrix point subgroups over every commutative ring.
* `TauCeti.D4Tripled.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex`,
  `TauCeti.D4Tripled.chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex` and
  `TauCeti.D4Tripled.chevalleyDatumPointsEquiv_torusPoints`, with their inverse forms: the
  transport equations on simple root subgroups and torus points.
* `TauCeti.D4Tripled.chevalleyDatumPointsEquiv_map` and
  `TauCeti.D4Tripled.chevalleyDatumPointsEquiv_frobenius`: naturality in the value ring and
  intertwining of the Frobenius maps.

The organization follows `TauCeti.Algebra.Lie.E6.Minuscule.Realization`, the realization of the
minuscule E₆ datum.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Corollary 5 to Theorem 4′.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1–2.
* R. W. Carter, *Simple Groups of Lie Type*, §12.2.
-/

public section

open scoped Matrix
open CategoryTheory

namespace TauCeti.D4Tripled

open DynkinType _root_.TauCeti.UniversalEnvelopingAlgebra

noncomputable section

universe v v'

/-- The datum and represented actions of each signed simple root generator agree. -/
private theorem rootAction_eq (k : Fin (DynkinType.D 4).rank ⊕ Fin (DynkinType.D 4).rank) :
    chevalleyDatum.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ
      (((DynkinType.D 4).lieBasis (by decide)).rootGenerator k)) =
    rep (_root_.UniversalEnvelopingAlgebra.ι ℚ
      (serreRootGenerator weightTable.cartanMatrix k)) := by
  rw [chevalleyDatum_representation, rep_def]
  exact weightTable.pinnedRepresentation_ι_rootGenerator (t := .D 4) _ _ k

/-- A statement about the carrier's coordinate lattice and its basis holds for the datum's lattice
and basis. The two agree, but only propositionally: the carrier's lattice is a separate
definition. -/
private theorem lattice_transport
    (P : ∀ M : AddSubgroup (Fin 24 → ℚ), Module.Basis (Fin 24) ℤ M → Prop)
    (h : P lattice.toAddSubgroup latticeBasis) :
    P chevalleyDatum.lattice chevalleyDatum.basis := by
  have key : ∀ (M : Submodule ℤ (Fin 24 → ℚ)) (b : Module.Basis (Fin 24) ℤ M), M = lattice →
      (∀ a, (b a : Fin 24 → ℚ) = Pi.single a 1) → P M.toAddSubgroup b := by
    rintro M b rfl hb
    obtain rfl : b = latticeBasis :=
      Module.Basis.eq_of_apply_eq fun a => Subtype.ext ((hb a).trans (coe_latticeBasis a).symm)
    exact h
  exact key (coordinateLattice (Fin 24)) (coordinateLatticeBasis (Fin 24)) lattice_def.symm
    fun a => (coe_coordinateLatticeBasis (Fin 24) a).trans (Pi.basisFun_apply ℚ (Fin 24) a)

/-- The pinned tripled datum and the represented carrier have the same integral Hopf ideal in
`GL₂₄`. -/
theorem kostantToralDefiningIdeal_chevalleyDatum :
    kostantToralDefiningIdeal ((DynkinType.D 4).lieBasis (by decide)).rootGenerator
      ((DynkinType.D 4).lieBasis (by decide)).h chevalleyDatum.representation
      chevalleyDatum.lattice chevalleyDatum.representation_mem_lattice
      chevalleyDatum.isNilpotent_representation_rootGenerator chevalleyDatum.basis
      chevalleyDatum.coordinateWeight = definingIdeal := by
  rw [chevalleyDatum_coordinateWeight]
  refine lattice_transport (fun M b => ∀ (hM : ∀ u ∈ kostantForm
      ((DynkinType.D 4).lieBasis _).rootGenerator ((DynkinType.D 4).lieBasis _).h, ∀ m ∈ M,
        chevalleyDatum.representation u m ∈ M), kostantToralDefiningIdeal
    ((DynkinType.D 4).lieBasis _).rootGenerator
    ((DynkinType.D 4).lieBasis _).h chevalleyDatum.representation M hM
    chevalleyDatum.isNilpotent_representation_rootGenerator b d4TripledWeight = definingIdeal)
    (fun hM => ?_) chevalleyDatum.representation_mem_lattice
  rw [definingIdeal_def]
  exact kostantToralDefiningIdeal_eq_of_operator_eq (κ := Fin 4) _ _ _ lattice.toAddSubgroup hM
    latticeBasis _ _ _ _ _ _ _ rootAction_eq

/-- The group scheme of the pinned tripled datum is the represented carrier over `ℤ`. -/
theorem chevalleyDatum_groupScheme : chevalleyDatum.groupScheme = groupScheme := by
  rw [ChevalleyDatum.groupScheme, kostantToralGroupScheme, kostantToralDefiningIdeal_chevalleyDatum,
    groupScheme_def]
  -- Both quotient presentations use the same dimension, the datum's twenty-four coordinates.
  rfl

/-- Transporting the datum scheme to the represented carrier preserves its ambient inclusion. -/
@[simp↓]
theorem eqToHom_chevalleyDatum_groupScheme_comp_carrierι :
    eqToHom chevalleyDatum_groupScheme ≫ carrierι = chevalleyDatum.groupSchemeι := by
  rw [carrierι_def, ChevalleyDatum.groupSchemeι_def,
    kostantToralGroupSchemeι_def, kostantToralGroupSchemeι_def, ← Category.assoc]
  have hideal := kostantToralDefiningIdeal_chevalleyDatum
  rw [definingIdeal_def] at hideal
  -- The quotient transport has the same endpoints after reading the datum dimension.
  exact congrArg (fun f => f ≫ eqToHom (GeneralLinear.groupScheme_def ℤ 24).symm)
    (CommHopfAlgCat.eqToHom_comp_quotientSpecι _ hideal)

/-- Scheme realization identifies the full torus in the same fundamental-weight coordinates. -/
@[simp↓]
theorem chevalleyDatum_torus_comp_eqToHom_groupScheme :
    chevalleyDatum.torus ≫ eqToHom chevalleyDatum_groupScheme = weightTorus := by
  apply (cancel_mono carrierι).1
  rw [Category.assoc, eqToHom_chevalleyDatum_groupScheme_comp_carrierι]
  -- The ambient dimensions are definitionally equal after reading the datum's fields.
  erw [ChevalleyDatum.torus_comp_groupSchemeι, weightTorus_comp_carrierι,
    chevalleyDatum_coordinateWeight]
  rfl

/-- The datum and the carrier have the same Kostant root subgroup at each signed simple root. -/
private theorem kostantRootSubgroup_chevalleyDatum
    (k : Fin (DynkinType.D 4).rank ⊕ Fin (DynkinType.D 4).rank) :
    kostantRootSubgroup ((DynkinType.D 4).lieBasis _).rootGenerator
        ((DynkinType.D 4).lieBasis _).h chevalleyDatum.representation
        chevalleyDatum.lattice chevalleyDatum.representation_mem_lattice k
        (chevalleyDatum.isNilpotent_representation_rootGenerator k) chevalleyDatum.basis =
      kostantRootSubgroup (serreRootGenerator weightTable.cartanMatrix)
        (serreH ℚ weightTable.cartanMatrix) rep lattice.toAddSubgroup
        rep_kostantForm_mem_lattice k (isNilpotent_rep_serreRootGenerator k) latticeBasis := by
  refine lattice_transport (fun M b => ∀ (hM : ∀ u ∈ kostantForm
      ((DynkinType.D 4).lieBasis _).rootGenerator ((DynkinType.D 4).lieBasis _).h, ∀ m ∈ M,
        chevalleyDatum.representation u m ∈ M), kostantRootSubgroup
    ((DynkinType.D 4).lieBasis _).rootGenerator
    ((DynkinType.D 4).lieBasis _).h chevalleyDatum.representation M hM k
    (chevalleyDatum.isNilpotent_representation_rootGenerator k) b = _)
    (fun hM => ?_) chevalleyDatum.representation_mem_lattice
  exact kostantRootSubgroup_eq_of_operator_eq _ _ _ _ hM _ _ _ _ rep_kostantForm_mem_lattice
    k k _ _ (rootAction_eq k)

/-- The datum and the carrier have the same Kostant root matrices at each signed simple root. -/
private theorem kostantRootSubgroupMatrix_chevalleyDatum
    (k : Fin (DynkinType.D 4).rank ⊕ Fin (DynkinType.D 4).rank) {A : Type v} [CommRing A]
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra ℤ →ₐ[ℤ] A)) :
    kostantRootSubgroupMatrix ((DynkinType.D 4).lieBasis _).rootGenerator
        ((DynkinType.D 4).lieBasis _).h chevalleyDatum.representation
        chevalleyDatum.lattice chevalleyDatum.representation_mem_lattice k
        (chevalleyDatum.isNilpotent_representation_rootGenerator k) chevalleyDatum.basis q =
      kostantRootSubgroupMatrix (serreRootGenerator weightTable.cartanMatrix)
        (serreH ℚ weightTable.cartanMatrix) rep lattice.toAddSubgroup
        rep_kostantForm_mem_lattice k (isNilpotent_rep_serreRootGenerator k) latticeBasis q := by
  refine lattice_transport (fun M b => ∀ (hM : ∀ u ∈ kostantForm
      ((DynkinType.D 4).lieBasis _).rootGenerator ((DynkinType.D 4).lieBasis _).h, ∀ m ∈ M,
        chevalleyDatum.representation u m ∈ M), kostantRootSubgroupMatrix
    ((DynkinType.D 4).lieBasis _).rootGenerator
    ((DynkinType.D 4).lieBasis _).h chevalleyDatum.representation M hM k
    (chevalleyDatum.isNilpotent_representation_rootGenerator k) b q = _)
    (fun hM => ?_) chevalleyDatum.representation_mem_lattice
  exact kostantRootSubgroupMatrix_eq_of_operator_eq _ _ _ _ hM _ _ _ _ rep_kostantForm_mem_lattice
    k k _ _ (rootAction_eq k) q

/-- Scheme realization matches the positive simple root subgroups. -/
@[simp↓]
theorem chevalleyDatum_rootSubgroup_simpleIndex_comp_eqToHom_groupScheme
    (i : Fin (DynkinType.D 4).rank) :
    chevalleyDatum.rootSubgroup ((DynkinType.D 4).simpleIndex (by decide) i) ≫
      eqToHom chevalleyDatum_groupScheme = rootSubgroup (.inl i) := by
  apply (cancel_mono carrierι).1
  rw [Category.assoc, eqToHom_chevalleyDatum_groupScheme_comp_carrierι]
  -- The ambient `GL` dimension is `chevalleyDatum.dim`, definitionally `24`.
  erw [ChevalleyDatum.rootSubgroup_simpleIndex_comp_groupSchemeι, rootSubgroup_comp_carrierι]
  exact kostantRootSubgroup_chevalleyDatum (.inl i)

/-- Scheme realization matches the negative simple root subgroups. -/
@[simp↓]
theorem chevalleyDatum_rootSubgroup_neg_simpleIndex_comp_eqToHom_groupScheme
    (i : Fin (DynkinType.D 4).rank) :
    chevalleyDatum.rootSubgroup
        (((DynkinType.D 4).simplyConnectedRootDatum (by decide)).reflectionPerm
          ((DynkinType.D 4).simpleIndex (by decide) i)
          ((DynkinType.D 4).simpleIndex (by decide) i)) ≫
      eqToHom chevalleyDatum_groupScheme = rootSubgroup (.inr i) := by
  apply (cancel_mono carrierι).1
  rw [Category.assoc, eqToHom_chevalleyDatum_groupScheme_comp_carrierι]
  -- The ambient `GL` dimension is `chevalleyDatum.dim`, definitionally `24`.
  erw [ChevalleyDatum.rootSubgroup_reflectionPerm_simpleIndex_comp_groupSchemeι,
    rootSubgroup_comp_carrierι]
  exact kostantRootSubgroup_chevalleyDatum (.inr i)

/-- The datum and the represented tripled carrier cut out the same matrix subgroup over every
commutative ring, including nonreduced rings. -/
theorem chevalleyDatum_points (A : Type v) [CommRing A] :
    chevalleyDatum.points A = points A := by
  rw [ChevalleyDatum.points_def, kostantToralDefiningIdeal_chevalleyDatum, points_def]
  -- The only remaining difference is the dimension read through the datum.
  rfl

/-- The matrix-preserving realization of the tripled D₄ Chevalley datum. -/
def chevalleyDatumPointsEquiv (A : Type v) [CommRing A] :
    chevalleyDatum.points A ≃* points A :=
  MulEquiv.subgroupCongr (chevalleyDatum_points A)

/-- Realization preserves the underlying matrix. -/
-- Here and below, `simp↓` matches before the datum dimension rewrites the implicit matrix size.
@[simp↓]
theorem coe_chevalleyDatumPointsEquiv (A : Type v) [CommRing A]
    (g : chevalleyDatum.points A) :
    (chevalleyDatumPointsEquiv A g : Matrix.GeneralLinearGroup (Fin 24) A) =
      (g : Matrix.GeneralLinearGroup (Fin chevalleyDatum.dim) A) := (rfl)

/-- Inverse realization preserves the underlying matrix. -/
@[simp↓]
theorem coe_chevalleyDatumPointsEquiv_symm (A : Type v) [CommRing A] (g : points A) :
    ((chevalleyDatumPointsEquiv A).symm g : Matrix.GeneralLinearGroup (Fin chevalleyDatum.dim) A) =
      (g : Matrix.GeneralLinearGroup (Fin 24) A) := (rfl)

/-- Realization matches the positive simple root elements with their original additive
parameters. -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex
    (i : Fin (DynkinType.D 4).rank) (A : Type v) [CommRing A] (u : Multiplicative A) :
    chevalleyDatumPointsEquiv A
      (chevalleyDatum.rootSubgroupPoints ((DynkinType.D 4).simpleIndex (by decide) i) A u) =
      rootSubgroupPoints (.inl i) A u := by
  apply Subtype.ext
  rw [coe_chevalleyDatumPointsEquiv, ChevalleyDatum.coe_rootSubgroupPoints_simpleIndex,
    coe_rootSubgroupPoints]
  exact kostantRootSubgroupMatrix_chevalleyDatum (.inl i) _

/-- Realization matches the negative simple root elements with their original additive
parameters. -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex
    (i : Fin (DynkinType.D 4).rank) (A : Type v) [CommRing A] (u : Multiplicative A) :
    chevalleyDatumPointsEquiv A
      (chevalleyDatum.rootSubgroupPoints
        (((DynkinType.D 4).simplyConnectedRootDatum (by decide)).reflectionPerm
          ((DynkinType.D 4).simpleIndex (by decide) i)
          ((DynkinType.D 4).simpleIndex (by decide) i)) A u) =
      rootSubgroupPoints (.inr i) A u := by
  apply Subtype.ext
  rw [coe_chevalleyDatumPointsEquiv,
    ChevalleyDatum.coe_rootSubgroupPoints_reflectionPerm_simpleIndex, coe_rootSubgroupPoints]
  exact kostantRootSubgroupMatrix_chevalleyDatum (.inr i) _

/-- Inverse realization recovers the positive simple root element with unchanged parameter. -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_symm_rootSubgroupPoints_inl
    (i : Fin (DynkinType.D 4).rank) (A : Type v) [CommRing A] (u : Multiplicative A) :
    (chevalleyDatumPointsEquiv A).symm (rootSubgroupPoints (.inl i) A u) =
      chevalleyDatum.rootSubgroupPoints ((DynkinType.D 4).simpleIndex (by decide) i) A u := by
  rw [MulEquiv.symm_apply_eq, chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex]

/-- Inverse realization recovers the negative simple root element with unchanged parameter. -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_symm_rootSubgroupPoints_inr
    (i : Fin (DynkinType.D 4).rank) (A : Type v) [CommRing A] (u : Multiplicative A) :
    (chevalleyDatumPointsEquiv A).symm (rootSubgroupPoints (.inr i) A u) =
      chevalleyDatum.rootSubgroupPoints
        (((DynkinType.D 4).simplyConnectedRootDatum (by decide)).reflectionPerm
          ((DynkinType.D 4).simpleIndex (by decide) i)
          ((DynkinType.D 4).simpleIndex (by decide) i)) A u := by
  rw [MulEquiv.symm_apply_eq, chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex]

/-- The whole torus is matched in the same fundamental-weight coordinates. -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_torusPoints (A : Type v) [CommRing A]
    (s : Fin (DynkinType.D 4).rank → Aˣ) :
    chevalleyDatumPointsEquiv A (chevalleyDatum.torusPoints A s) = weightTorusPoints A s := by
  apply Subtype.ext
  rw [coe_chevalleyDatumPointsEquiv, ChevalleyDatum.coe_torusPoints,
    chevalleyDatum_coordinateWeight]
  -- The represented matrix uses the numerical rank rather than the datum's rank.
  erw [coe_weightTorusPoints]
  exact lattice_transport
    (fun M b => kostantTorusMatrix M b d4TripledWeight s =
      kostantTorusMatrix lattice.toAddSubgroup latticeBasis d4TripledWeight s) rfl

/-- Inverse realization preserves the full torus parameter. -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_symm_weightTorusPoints (A : Type v) [CommRing A]
    (s : Fin (DynkinType.D 4).rank → Aˣ) :
    (chevalleyDatumPointsEquiv A).symm (weightTorusPoints A s) =
      chevalleyDatum.torusPoints A s := by
  rw [MulEquiv.symm_apply_eq, chevalleyDatumPointsEquiv_torusPoints]

/-- Realization is natural under arbitrary changes of the value ring. -/
theorem chevalleyDatumPointsEquiv_map {A : Type v} {B : Type v'} [CommRing A] [CommRing B]
    (f : A →+* B) (g : chevalleyDatum.points A) :
    chevalleyDatumPointsEquiv B
      ((chevalleyDatum.pointsPresentation A).map (chevalleyDatum.pointsPresentation B) f g) =
      (pointsPresentation A).map (pointsPresentation B) f (chevalleyDatumPointsEquiv A g) := by
  apply Subtype.ext
  rw [coe_chevalleyDatumPointsEquiv, GeneralLinear.IntegralPointsPresentation.coe_map,
    GeneralLinear.IntegralPointsPresentation.coe_map, coe_chevalleyDatumPointsEquiv]
  -- The matrix-map dimensions are the datum dimension and its value twenty-four.
  rfl

/-- Inverse realization is natural under arbitrary changes of the value ring. -/
theorem chevalleyDatumPointsEquiv_symm_map {A : Type v} {B : Type v'} [CommRing A] [CommRing B]
    (f : A →+* B) (g : points A) :
    (chevalleyDatumPointsEquiv B).symm ((pointsPresentation A).map (pointsPresentation B) f g) =
      (chevalleyDatum.pointsPresentation A).map (chevalleyDatum.pointsPresentation B) f
        ((chevalleyDatumPointsEquiv A).symm g) := by
  apply (chevalleyDatumPointsEquiv B).injective
  rw [MulEquiv.apply_symm_apply, chevalleyDatumPointsEquiv_map, MulEquiv.apply_symm_apply]

/-- Realization intertwines the datum Frobenius with the independently defined represented
Frobenius on the whole point groups. -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_frobenius (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (g : chevalleyDatum.points A) :
    chevalleyDatumPointsEquiv A (chevalleyDatum.frobenius p k A g) =
      frobenius p k A (chevalleyDatumPointsEquiv A g) := by
  apply Subtype.ext
  rw [coe_chevalleyDatumPointsEquiv, ChevalleyDatum.coe_frobenius, coe_frobenius,
    coe_chevalleyDatumPointsEquiv]
  -- The matrix-map dimensions are the datum dimension and its value twenty-four.
  rfl

/-- Inverse realization also intertwines Frobenius on the whole point groups. -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_symm_frobenius (p k : ℕ) (A : Type v)
    [CommRing A] [ExpChar A p] (g : points A) :
    (chevalleyDatumPointsEquiv A).symm (frobenius p k A g) =
      chevalleyDatum.frobenius p k A ((chevalleyDatumPointsEquiv A).symm g) := by
  rw [MulEquiv.symm_apply_eq, chevalleyDatumPointsEquiv_frobenius, MulEquiv.apply_symm_apply]

end

end TauCeti.D4Tripled
