/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Subgroup
public import TauCeti.Algebra.Lie.Orthogonal.TypeB.SpinCarrier.Datum
public import TauCeti.Algebra.Lie.Orthogonal.TypeB.SpinCarrier.Frobenius
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.OperatorCongr

/-!
# Realizing the spin Chevalley datum of type B on the integral carrier

The spin action of the pinned rational Lie algebra of type `Bₙ₊₁` and the spin action of the
split odd orthogonal matrix Lie algebra have exactly the same numbered raising and lowering
operators on the exterior lattice, the terminal short root included. Their integral toral
defining ideals therefore coincide. This identifies the represented spin group scheme
`TauCeti.TypeBSpinCarrier.groupScheme n`, and its matrix-valued points over every commutative
ring, with the toral closure constructed from `TauCeti.TypeBSpinCarrier.pinnedRep` on that same
lattice and weight basis. Both signs of the root parametrizations are unchanged as scheme
morphisms and as matrices. The weight torus is unchanged as well: both constructions use the
identical basis weights.

That toral closure is the group scheme of the Chevalley datum
`TauCeti.TypeBSpinCarrier.chevalleyDatum n ht`, whose coordinate weights are the same basis
weights. Hence the datum and the represented carrier have the same integral defining Hopf ideal,
the same group scheme over `ℤ` with the same closed immersion into the general linear group
scheme, and the same subgroup of invertible matrices over every commutative ring.
`TauCeti.TypeBSpinCarrier.chevalleyDatumPointsEquiv` packages the last equality as a group
isomorphism which is the identity on matrices. Across it, the positive and negative simple root
subgroups of the datum are the numbered raising and lowering subgroups of the carrier at the same
Bourbaki node with the same additive parameter, the torus of the datum is the weight torus of the
carrier with the same parameters, and the functorial maps along ring homomorphisms and the
`p ^ k`-power Frobenius maps of the two sides agree.

These are equalities inside the same general linear realization, not comparisons obtained by
choosing an abstract group isomorphism or testing only field-valued points. In particular,
they retain the integral scheme structure in characteristic two. They realize this particular
datum: nothing here compares it with the simply connected datum
`TauCeti.DynkinType.scChevalleyDatum`, asserts equality with a separately generated fibre, or
asserts generation of the points by root subgroups.

The carrier exists for every `n`, while the pinned Lie algebra and the datum need the type
`Bₙ₊₁` to be valid; every statement here therefore carries that validity hypothesis.

The inputs are the native spin lattice and `TauCeti.TypeBSpinCarrier.pinnedRep_ι_rootGenerator`.
The passage from equality of operators to equality of integral defining ideals uses
`TauCeti.UniversalEnvelopingAlgebra.kostantToralDefiningIdeal_eq_of_operator_eq`.

## Main definitions

* `TauCeti.TypeBSpinCarrier.chevalleyDatumPointsEquiv`: the isomorphism between the points of
  the datum and the points of the represented carrier over any commutative ring.

## Main results

* `TauCeti.TypeBSpinCarrier.definingIdeal_eq_pinned`,
  `TauCeti.TypeBSpinCarrier.groupScheme_eq_pinned` and
  `TauCeti.TypeBSpinCarrier.points_eq_pinned`: the carrier is the toral closure of the pinned
  spin action.
* `TauCeti.TypeBSpinCarrier.kostantToralDefiningIdeal_chevalleyDatum`,
  `TauCeti.TypeBSpinCarrier.chevalleyDatum_groupScheme` and
  `TauCeti.TypeBSpinCarrier.chevalleyDatum_points`: equality of the integral defining Hopf
  ideals, of the group schemes over `ℤ` and of the point subgroups.
* `TauCeti.TypeBSpinCarrier.chevalleyDatum_groupSchemeι`,
  `TauCeti.TypeBSpinCarrier.chevalleyDatum_torus_comp_eqToHom_groupScheme` and
  `TauCeti.TypeBSpinCarrier.chevalleyDatum_rootSubgroup_simpleIndex_comp_eqToHom_groupScheme`,
  with its negative-root counterpart: the closed immersion, the torus and the simple root
  subgroups agree as morphisms of group schemes.
* `TauCeti.TypeBSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex`,
  `TauCeti.TypeBSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_reflectionPerm_simpleIndex`
  and `TauCeti.TypeBSpinCarrier.chevalleyDatumPointsEquiv_torusPoints`, with their inverse forms:
  the pinning and torus equations.
* `TauCeti.TypeBSpinCarrier.chevalleyDatumPointsEquiv_map` and
  `TauCeti.TypeBSpinCarrier.chevalleyDatumPointsEquiv_frobenius`: naturality in the value ring
  and compatibility with Frobenius.

## References

* C. Chevalley, *The Algebraic Theory of Spinors*, Chapter II.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 2 and 3.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.

The identification of the carrier with the toral closure of the pinned action follows
`TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Realization`, and the realization of the datum
follows `TauCeti.Algebra.Lie.Symplectic.StandardCarrier.Realization` and
`TauCeti.Algebra.Lie.E7.Minuscule.Realization`.
-/

public section

namespace TauCeti.TypeBSpinCarrier

open _root_.TauCeti.UniversalEnvelopingAlgebra CategoryTheory

universe v v'

noncomputable section

variable (n : ℕ) (ht : (DynkinType.B (n + 1)).Valid)

/-! ## The carrier is the toral closure of the pinned spin action -/

/-- The represented type-B spin ideal is exactly the integral toral ideal of the pinned Lie
algebra action, with the original exterior lattice, basis and fundamental-weight coordinates. -/
theorem definingIdeal_eq_pinned :
    definingIdeal n = kostantToralDefiningIdeal
      ((DynkinType.B (n + 1)).lieBasis ht).rootGenerator
      ((DynkinType.B (n + 1)).lieBasis ht).h
      (pinnedRep n ht) (lattice n).toAddSubgroup
      (pinnedRep_kostantForm_mem_lattice n ht)
      (isNilpotent_pinnedRep_rootGenerator n ht) (latticeBasis n) (basisWeight n) := by
  rw [definingIdeal_def]
  symm
  exact kostantToralDefiningIdeal_eq_of_operator_eq
    _ _ _ _ _ _ _ _ _ _ _ _ _ (pinnedRep_ι_rootGenerator n ht)

/-- The integral represented spin group scheme is the toral closure of the pinned spin action,
not merely a group with isomorphic field-valued points. -/
theorem groupScheme_eq_pinned :
    groupScheme n = kostantToralGroupScheme
      ((DynkinType.B (n + 1)).lieBasis ht).rootGenerator
      ((DynkinType.B (n + 1)).lieBasis ht).h
      (pinnedRep n ht) (lattice n).toAddSubgroup
      (pinnedRep_kostantForm_mem_lattice n ht)
      (isNilpotent_pinnedRep_rootGenerator n ht) (latticeBasis n) (basisWeight n) := by
  rw [groupScheme_def, definingIdeal_eq_pinned n ht]

/-- The two constructions give the very same matrix subgroup over every commutative ring,
including rings with nilpotents and rings of characteristic two. -/
theorem points_eq_pinned (A : Type*) [CommRing A] :
    points n A = kostantToralPointsSubgroup
      ((DynkinType.B (n + 1)).lieBasis ht).rootGenerator
      ((DynkinType.B (n + 1)).lieBasis ht).h
      (pinnedRep n ht) (lattice n).toAddSubgroup
      (pinnedRep_kostantForm_mem_lattice n ht)
      (isNilpotent_pinnedRep_rootGenerator n ht) (latticeBasis n) (basisWeight n) A := by
  -- The pinned signed-generator family uses the definitionally equal rank of `B (n + 1)`.
  erw [kostantToralPointsSubgroup_def, ← definingIdeal_eq_pinned n ht, points_def]

/-- Both signed simple-root morphisms into the ambient general linear scheme are the
exponentials of the pinned spin operators, with no change of parameter or basis. -/
theorem rootSubgroup_comp_carrierι_eq_pinned (i : Fin (n + 1) ⊕ Fin (n + 1)) :
    rootSubgroup n i ≫ carrierι n = kostantRootSubgroup
      ((DynkinType.B (n + 1)).lieBasis ht).rootGenerator
      ((DynkinType.B (n + 1)).lieBasis ht).h
      (pinnedRep n ht) (lattice n).toAddSubgroup
      (pinnedRep_kostantForm_mem_lattice n ht) i
      (isNilpotent_pinnedRep_rootGenerator n ht i) (latticeBasis n) := by
  -- Unfold the equal rank index types when comparing the two signed-root presentations.
  erw [rootSubgroup_comp_carrierι, kostantRootSubgroup_def, kostantRootSubgroup_def]
  congr 3
  apply congrArg Quiver.Hom.op
  exact kostantRootSubgroupCoordinateMap_eq_of_operator_eq
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pinnedRep_ι_rootGenerator n ht i).symm

/-- The matrix of each native signed root point is the pinned divided-power exponential over
any commutative value ring, with its original additive parameter. -/
theorem coe_rootSubgroupPoints_eq_pinned (i : Fin (n + 1) ⊕ Fin (n + 1))
    (A : Type*) [CommRing A] (u : Multiplicative A) :
    (rootSubgroupPoints n i A u : Matrix.GeneralLinearGroup (Fin (dimension n)) A) =
      kostantRootSubgroupMatrix
        ((DynkinType.B (n + 1)).lieBasis ht).rootGenerator
        ((DynkinType.B (n + 1)).lieBasis ht).h
        (pinnedRep n ht) (lattice n).toAddSubgroup
        (pinnedRep_kostantForm_mem_lattice n ht) i
        (isNilpotent_pinnedRep_rootGenerator n ht i) (latticeBasis n)
        ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm u) := by
  rw [coe_rootSubgroupPoints]
  exact kostantRootSubgroupMatrix_eq_of_operator_eq
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pinnedRep_ι_rootGenerator n ht i).symm _

/-! ## The spin Chevalley datum has the same ideal, scheme and points -/

/-- **The integral defining Hopf ideal of the spin datum of type `Bₙ₊₁` is `definingIdeal n`.**
Both are toral closures on the same lattice, basis and weights, whose numbered root operators
agree. -/
theorem kostantToralDefiningIdeal_chevalleyDatum :
    kostantToralDefiningIdeal
        ((DynkinType.B (n + 1)).lieBasis ht).rootGenerator
        ((DynkinType.B (n + 1)).lieBasis ht).h
        (chevalleyDatum n ht).representation (chevalleyDatum n ht).lattice
        (chevalleyDatum n ht).representation_mem_lattice
        (chevalleyDatum n ht).isNilpotent_representation_rootGenerator
        (chevalleyDatum n ht).basis (chevalleyDatum n ht).coordinateWeight =
      definingIdeal n := by
  rw [chevalleyDatum_coordinateWeight, definingIdeal_eq_pinned n ht]
  -- The fields of the exposed datum are the pinned spin data of `definingIdeal_eq_pinned`.
  rfl

/-- **The integral group scheme of the spin datum of type `Bₙ₊₁` is the represented spin
carrier `TypeBSpinCarrier.groupScheme n`.** -/
theorem chevalleyDatum_groupScheme : (chevalleyDatum n ht).groupScheme = groupScheme n := by
  rw [DynkinType.ChevalleyDatum.groupScheme, kostantToralGroupScheme,
    kostantToralDefiningIdeal_chevalleyDatum, groupScheme_def]
  -- Both quotient presentations use the datum's dimension, which is `dimension n`.
  rfl

/-- The closed immersion of the group scheme of the spin datum into the general linear group
scheme agrees with `carrierι n` across `chevalleyDatum_groupScheme`. -/
theorem chevalleyDatum_groupSchemeι :
    (chevalleyDatum n ht).groupSchemeι =
      eqToHom (chevalleyDatum_groupScheme n ht) ≫ carrierι n := by
  have h := (kostantToralDefiningIdeal_chevalleyDatum n ht).trans (definingIdeal_def n)
  rw [DynkinType.ChevalleyDatum.groupSchemeι_def, carrierι_def,
    kostantToralGroupSchemeι_def, kostantToralGroupSchemeι_def, eqToHom_trans_assoc,
    ← Category.assoc]
  exact congrArg (· ≫ eqToHom (GeneralLinear.groupScheme_def ℤ (dimension n)).symm)
    (CommHopfAlgCat.eqToHom_comp_quotientSpecι _ h).symm

/-- Across `chevalleyDatum_groupScheme`, the torus of the spin datum is the represented weight
torus, with the same fundamental-weight parameters. -/
theorem chevalleyDatum_torus_comp_eqToHom_groupScheme :
    (chevalleyDatum n ht).torus ≫ eqToHom (chevalleyDatum_groupScheme n ht) =
      weightTorus n := by
  apply (cancel_mono (carrierι n)).1
  rw [Category.assoc, ← chevalleyDatum_groupSchemeι]
  -- The ambient dimensions and rank index types agree after reading the datum's fields.
  erw [DynkinType.ChevalleyDatum.torus_comp_groupSchemeι, weightTorus_comp_carrierι,
    chevalleyDatum_coordinateWeight]
  rfl

/-- Across `chevalleyDatum_groupScheme`, the positive simple root subgroup of the spin datum at
node `i` is the numbered raising subgroup of the carrier at node `i`. -/
theorem chevalleyDatum_rootSubgroup_simpleIndex_comp_eqToHom_groupScheme
    (i : Fin (DynkinType.B (n + 1)).rank) :
    (chevalleyDatum n ht).rootSubgroup ((DynkinType.B (n + 1)).simpleIndex ht i) ≫
      eqToHom (chevalleyDatum_groupScheme n ht) = rootSubgroup n (.inl i) := by
  apply (cancel_mono (carrierι n)).1
  rw [Category.assoc, ← chevalleyDatum_groupSchemeι]
  -- The ambient `GL` dimension is the datum's dimension, definitionally `dimension n`.
  erw [DynkinType.ChevalleyDatum.rootSubgroup_simpleIndex_comp_groupSchemeι,
    rootSubgroup_comp_carrierι_eq_pinned n ht]
  rfl

/-- Across `chevalleyDatum_groupScheme`, the negative simple root subgroup of the spin datum at
node `i` is the numbered lowering subgroup of the carrier at node `i`. -/
theorem chevalleyDatum_rootSubgroup_reflectionPerm_simpleIndex_comp_eqToHom_groupScheme
    (i : Fin (DynkinType.B (n + 1)).rank) :
    (chevalleyDatum n ht).rootSubgroup
        (((DynkinType.B (n + 1)).simplyConnectedRootDatum ht).reflectionPerm
          ((DynkinType.B (n + 1)).simpleIndex ht i)
          ((DynkinType.B (n + 1)).simpleIndex ht i)) ≫
      eqToHom (chevalleyDatum_groupScheme n ht) = rootSubgroup n (.inr i) := by
  apply (cancel_mono (carrierι n)).1
  rw [Category.assoc, ← chevalleyDatum_groupSchemeι]
  -- The ambient `GL` dimension is the datum's dimension, definitionally `dimension n`.
  erw [DynkinType.ChevalleyDatum.rootSubgroup_reflectionPerm_simpleIndex_comp_groupSchemeι,
    rootSubgroup_comp_carrierι_eq_pinned n ht]
  rfl

/-- **The point subgroup of the spin datum of type `Bₙ₊₁` over any commutative ring `A` is
`points n A`**, including nonreduced rings and rings of characteristic two. -/
theorem chevalleyDatum_points (A : Type v) [CommRing A] :
    (chevalleyDatum n ht).points A = points n A := by
  rw [DynkinType.ChevalleyDatum.points_def, kostantToralDefiningIdeal_chevalleyDatum, points_def]
  -- The only remaining difference is the dimension read through the datum.
  rfl

/-! ## The isomorphism on points and its action on generators -/

/-- **The group isomorphism between the points of the spin datum of type `Bₙ₊₁` and the points
of the represented spin carrier** over any commutative ring `A`, induced by the equality of
matrix subgroups of `GL_(2^(n+1))(A)`. -/
def chevalleyDatumPointsEquiv (A : Type v) [CommRing A] :
    (chevalleyDatum n ht).points A ≃* points n A :=
  MulEquiv.subgroupCongr (chevalleyDatum_points n ht A)

/-- `chevalleyDatumPointsEquiv` is the identity on underlying invertible matrices. -/
@[simp]
theorem coe_chevalleyDatumPointsEquiv (A : Type v) [CommRing A]
    (g : (chevalleyDatum n ht).points A) :
    (chevalleyDatumPointsEquiv n ht A g : Matrix.GeneralLinearGroup (Fin (dimension n)) A) =
      (g : Matrix.GeneralLinearGroup (Fin (chevalleyDatum n ht).dim) A) :=
  (rfl)

/-- The inverse of `chevalleyDatumPointsEquiv` is the identity on underlying invertible
matrices. -/
@[simp]
theorem coe_chevalleyDatumPointsEquiv_symm (A : Type v) [CommRing A] (g : points n A) :
    ((chevalleyDatumPointsEquiv n ht A).symm g :
        Matrix.GeneralLinearGroup (Fin (chevalleyDatum n ht).dim) A) =
      (g : Matrix.GeneralLinearGroup (Fin (dimension n)) A) :=
  (rfl)

/-- **The positive simple root subgroup of the datum at node `i` is the raising subgroup of the
carrier at node `i`**, with the same additive parameter. -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex
    (i : Fin (DynkinType.B (n + 1)).rank) (A : Type v) [CommRing A] (u : Multiplicative A) :
    chevalleyDatumPointsEquiv n ht A
        ((chevalleyDatum n ht).rootSubgroupPoints
          ((DynkinType.B (n + 1)).simpleIndex ht i) A u) =
      rootSubgroupPoints n (.inl i) A u := by
  apply Subtype.ext
  rw [coe_chevalleyDatumPointsEquiv,
    DynkinType.ChevalleyDatum.coe_rootSubgroupPoints_simpleIndex]
  -- The datum's root matrix is the pinned divided-power exponential on the same lattice basis.
  exact (coe_rootSubgroupPoints_eq_pinned n ht (.inl i) A u).symm

/-- **The negative simple root subgroup of the datum at node `i` is the lowering subgroup of the
carrier at node `i`**, with the same additive parameter. -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_rootSubgroupPoints_reflectionPerm_simpleIndex
    (i : Fin (DynkinType.B (n + 1)).rank) (A : Type v) [CommRing A] (u : Multiplicative A) :
    chevalleyDatumPointsEquiv n ht A
        ((chevalleyDatum n ht).rootSubgroupPoints
          (((DynkinType.B (n + 1)).simplyConnectedRootDatum ht).reflectionPerm
            ((DynkinType.B (n + 1)).simpleIndex ht i)
            ((DynkinType.B (n + 1)).simpleIndex ht i)) A u) =
      rootSubgroupPoints n (.inr i) A u := by
  apply Subtype.ext
  rw [coe_chevalleyDatumPointsEquiv,
    DynkinType.ChevalleyDatum.coe_rootSubgroupPoints_reflectionPerm_simpleIndex]
  -- The datum's root matrix is the pinned divided-power exponential on the same lattice basis.
  exact (coe_rootSubgroupPoints_eq_pinned n ht (.inr i) A u).symm

/-- The inverse point isomorphism carries the raising subgroup of the carrier at node `i` to the
positive simple root subgroup of the datum at node `i`. -/
@[simp]
theorem chevalleyDatumPointsEquiv_symm_rootSubgroupPoints_inl (i : Fin (n + 1)) (A : Type v)
    [CommRing A] (u : Multiplicative A) :
    (chevalleyDatumPointsEquiv n ht A).symm (rootSubgroupPoints n (.inl i) A u) =
      (chevalleyDatum n ht).rootSubgroupPoints ((DynkinType.B (n + 1)).simpleIndex ht i) A u := by
  rw [MulEquiv.symm_apply_eq]
  exact (chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex n ht i A u).symm

/-- The inverse point isomorphism carries the lowering subgroup of the carrier at node `i` to the
negative simple root subgroup of the datum at node `i`. -/
@[simp]
theorem chevalleyDatumPointsEquiv_symm_rootSubgroupPoints_inr (i : Fin (n + 1)) (A : Type v)
    [CommRing A] (u : Multiplicative A) :
    (chevalleyDatumPointsEquiv n ht A).symm (rootSubgroupPoints n (.inr i) A u) =
      (chevalleyDatum n ht).rootSubgroupPoints
        (((DynkinType.B (n + 1)).simplyConnectedRootDatum ht).reflectionPerm
          ((DynkinType.B (n + 1)).simpleIndex ht i)
          ((DynkinType.B (n + 1)).simpleIndex ht i)) A u := by
  rw [MulEquiv.symm_apply_eq]
  exact (chevalleyDatumPointsEquiv_rootSubgroupPoints_reflectionPerm_simpleIndex n ht i A u).symm

/-- **The torus point of the datum with parameter `s` is the weight-torus point of the carrier
with the same parameter.** -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_torusPoints (A : Type v) [CommRing A]
    (s : Fin (DynkinType.B (n + 1)).rank → Aˣ) :
    chevalleyDatumPointsEquiv n ht A ((chevalleyDatum n ht).torusPoints A s) =
      weightTorusPoints n A s := by
  apply Subtype.ext
  rw [coe_chevalleyDatumPointsEquiv, DynkinType.ChevalleyDatum.coe_torusPoints,
    chevalleyDatum_coordinateWeight]
  -- The datum torus is the same diagonal matrix, written with the datum's dimension, so the
  -- carrier equation is applied rather than rewritten into the goal.
  exact (coe_weightTorusPoints n A s).symm

/-- The inverse point isomorphism carries the weight-torus point of the carrier with parameter
`s` to the torus point of the datum with the same parameter. -/
@[simp]
theorem chevalleyDatumPointsEquiv_symm_weightTorusPoints (A : Type v) [CommRing A]
    (s : Fin (n + 1) → Aˣ) :
    (chevalleyDatumPointsEquiv n ht A).symm (weightTorusPoints n A s) =
      (chevalleyDatum n ht).torusPoints A s := by
  rw [MulEquiv.symm_apply_eq]
  exact (chevalleyDatumPointsEquiv_torusPoints n ht A s).symm

/-! ## Functoriality in the value ring and Frobenius -/

/-- `chevalleyDatumPointsEquiv` is natural with respect to ring homomorphisms `A →+* B`. -/
theorem chevalleyDatumPointsEquiv_map {A : Type v} {B : Type v'} [CommRing A] [CommRing B]
    (f : A →+* B) (g : (chevalleyDatum n ht).points A) :
    chevalleyDatumPointsEquiv n ht B
        (((chevalleyDatum n ht).pointsPresentation A).map
          ((chevalleyDatum n ht).pointsPresentation B) f g) =
      (pointsPresentation n A).map (pointsPresentation n B) f
        (chevalleyDatumPointsEquiv n ht A g) := by
  apply Subtype.ext
  rw [coe_chevalleyDatumPointsEquiv, GeneralLinear.IntegralPointsPresentation.coe_map,
    GeneralLinear.IntegralPointsPresentation.coe_map, coe_chevalleyDatumPointsEquiv]
  -- Match the exposed datum dimension `(chevalleyDatum n ht).dim` with `dimension n`.
  rfl

/-- The inverse of `chevalleyDatumPointsEquiv` is natural with respect to ring homomorphisms
`A →+* B`. -/
theorem chevalleyDatumPointsEquiv_symm_map {A : Type v} {B : Type v'} [CommRing A] [CommRing B]
    (f : A →+* B) (g : points n A) :
    (chevalleyDatumPointsEquiv n ht B).symm
        ((pointsPresentation n A).map (pointsPresentation n B) f g) =
      ((chevalleyDatum n ht).pointsPresentation A).map
        ((chevalleyDatum n ht).pointsPresentation B) f
        ((chevalleyDatumPointsEquiv n ht A).symm g) := by
  apply (chevalleyDatumPointsEquiv n ht B).injective
  rw [MulEquiv.apply_symm_apply, chevalleyDatumPointsEquiv_map, MulEquiv.apply_symm_apply]

/-- **The point isomorphism intertwines the `p ^ k`-power Frobenius of the datum with
`TypeBSpinCarrier.frobenius n p k A`.** -/
@[simp]
theorem chevalleyDatumPointsEquiv_frobenius (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (g : (chevalleyDatum n ht).points A) :
    chevalleyDatumPointsEquiv n ht A ((chevalleyDatum n ht).frobenius p k A g) =
      frobenius n p k A (chevalleyDatumPointsEquiv n ht A g) := by
  rw [DynkinType.ChevalleyDatum.frobenius_def, chevalleyDatumPointsEquiv_map]
  apply Subtype.ext
  rw [coe_frobenius, GeneralLinear.IntegralPointsPresentation.coe_map]

/-- The inverse point isomorphism intertwines `TypeBSpinCarrier.frobenius n p k A` with the
Frobenius of the datum. -/
@[simp]
theorem chevalleyDatumPointsEquiv_symm_frobenius (p k : ℕ) (A : Type v) [CommRing A]
    [ExpChar A p] (g : points n A) :
    (chevalleyDatumPointsEquiv n ht A).symm (frobenius n p k A g) =
      (chevalleyDatum n ht).frobenius p k A ((chevalleyDatumPointsEquiv n ht A).symm g) := by
  rw [MulEquiv.symm_apply_eq, chevalleyDatumPointsEquiv_frobenius, MulEquiv.apply_symm_apply]

end

end TauCeti.TypeBSpinCarrier
