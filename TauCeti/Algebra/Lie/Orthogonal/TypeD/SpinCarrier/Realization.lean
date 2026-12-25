/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Subgroup
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Datum
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Frobenius
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.OperatorCongr

/-!
# Realizing the full spin Chevalley datum of type D on the integral carrier

The full spin action of the pinned rational type-D Lie algebra and the original Serre action
have exactly the same numbered raising and lowering operators on the exterior lattice.
Their integral toral defining ideals therefore coincide. This identifies the represented
spin group scheme, and its matrix-valued points over every commutative ring, with the toral
closure constructed from `TypeDSpinCarrier.pinnedRep` on that same lattice and weight basis.
Both signs of the root parametrizations are unchanged as scheme morphisms and as matrices.
The weight torus is unchanged as well: both constructions use the identical basis weights.

That toral closure is the group scheme of the Chevalley datum
`TauCeti.TypeDSpinCarrier.chevalleyDatum n hn`, whose coordinate weights are the same basis
weights. Hence the datum and the represented carrier `TauCeti.TypeDSpinCarrier.groupScheme n hn`
have the same integral defining Hopf ideal, the same group scheme over `ℤ` with the same closed
immersion into the general linear group scheme, and the same subgroup of invertible matrices
over every commutative ring. `TauCeti.TypeDSpinCarrier.chevalleyDatumPointsEquiv` packages the
last equality as a group isomorphism which is the identity on matrices. Across it, the positive
and negative simple root subgroups of the datum are the numbered raising and lowering subgroups
of the carrier at the same Bourbaki node with the same additive parameter, the torus of the
datum is the weight torus of the carrier with the same parameters, and the functorial maps along
ring homomorphisms and the `p ^ k`-power Frobenius maps of the two sides agree.

These are equalities inside the same general linear realization, not comparisons obtained by
choosing an abstract group isomorphism or testing only field-valued points. In particular,
they retain the integral scheme structure in characteristic two. They realize this particular
datum: nothing here compares it with the simply connected datum
`TauCeti.DynkinType.scChevalleyDatum`, asserts equality with a separately generated fibre, or
asserts generation of the points by root subgroups.

The inputs are the native spin lattice and `TypeDSpinCarrier.pinnedRep_ι_rootGenerator`.
The passage from equality of operators to equality of integral defining ideals uses
`UniversalEnvelopingAlgebra.kostantToralDefiningIdeal_eq_of_operator_eq`.

## Main definitions

* `TauCeti.TypeDSpinCarrier.chevalleyDatumPointsEquiv`: the isomorphism between the points of
  the datum and the points of the represented carrier over any commutative ring.

## Main results

* `TauCeti.TypeDSpinCarrier.definingIdeal_eq_pinned`,
  `TauCeti.TypeDSpinCarrier.groupScheme_eq_pinned` and
  `TauCeti.TypeDSpinCarrier.points_eq_pinned`: the carrier is the toral closure of the pinned
  spin action.
* `TauCeti.TypeDSpinCarrier.kostantToralDefiningIdeal_chevalleyDatum`,
  `TauCeti.TypeDSpinCarrier.chevalleyDatum_groupScheme` and
  `TauCeti.TypeDSpinCarrier.chevalleyDatum_points`: equality of the integral defining Hopf
  ideals, of the group schemes over `ℤ` and of the point subgroups.
* `TauCeti.TypeDSpinCarrier.chevalleyDatum_groupSchemeι`,
  `TauCeti.TypeDSpinCarrier.chevalleyDatum_torus_comp_eqToHom_groupScheme` and
  `TauCeti.TypeDSpinCarrier.chevalleyDatum_rootSubgroup_simpleIndex_comp_eqToHom_groupScheme`,
  with its negative-root counterpart: the closed immersion, the torus and the simple root
  subgroups agree as morphisms of group schemes.
* `TauCeti.TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex`,
  `TauCeti.TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_reflectionPerm_simpleIndex`
  and `TauCeti.TypeDSpinCarrier.chevalleyDatumPointsEquiv_torusPoints`, with their inverse forms:
  the pinning and torus equations.
* `TauCeti.TypeDSpinCarrier.chevalleyDatumPointsEquiv_map` and
  `TauCeti.TypeDSpinCarrier.chevalleyDatumPointsEquiv_frobenius`: naturality in the value ring
  and compatibility with Frobenius.

## References

* C. Chevalley, *The Algebraic Theory of Spinors*, Chapter II.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 2 and 3.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.

The realization of the datum follows
`TauCeti.Algebra.Lie.Symplectic.StandardCarrier.Realization` and
`TauCeti.Algebra.Lie.E7.Minuscule.Realization`.
-/

public section

namespace TauCeti.TypeDSpinCarrier

open _root_.TauCeti.UniversalEnvelopingAlgebra CategoryTheory

universe v v'

noncomputable section

variable (n : ℕ) (hn : 4 ≤ n)

/-! ## The carrier is the toral closure of the pinned spin action -/

/-- The represented type-D spin ideal is exactly the integral toral ideal of the pinned Lie
algebra action, with the original exterior lattice, basis and fundamental-weight coordinates. -/
theorem definingIdeal_eq_pinned :
    definingIdeal n hn = kostantToralDefiningIdeal
      ((DynkinType.D n).lieBasis (DynkinType.valid_D.mpr hn)).rootGenerator
      ((DynkinType.D n).lieBasis (DynkinType.valid_D.mpr hn)).h
      (pinnedRep n hn) (lattice n).toAddSubgroup
      (pinnedRep_kostantForm_mem_lattice n hn)
      (isNilpotent_pinnedRep_rootGenerator n hn) (latticeBasis n) (basisWeight n) := by
  rw [definingIdeal_def]
  symm
  exact kostantToralDefiningIdeal_eq_of_operator_eq
    _ _ _ _ _ _ _ _ _ _ _ _ _ (pinnedRep_ι_rootGenerator n hn)

/-- The integral represented spin group scheme is the toral closure of the pinned spin action,
not merely a group with isomorphic field-valued points. -/
theorem groupScheme_eq_pinned :
    groupScheme n hn = kostantToralGroupScheme
      ((DynkinType.D n).lieBasis (DynkinType.valid_D.mpr hn)).rootGenerator
      ((DynkinType.D n).lieBasis (DynkinType.valid_D.mpr hn)).h
      (pinnedRep n hn) (lattice n).toAddSubgroup
      (pinnedRep_kostantForm_mem_lattice n hn)
      (isNilpotent_pinnedRep_rootGenerator n hn) (latticeBasis n) (basisWeight n) := by
  rw [groupScheme_def, definingIdeal_eq_pinned]

/-- The two constructions give the very same matrix subgroup over every commutative ring,
including rings with nilpotents and rings of characteristic two. -/
theorem points_eq_pinned (A : Type*) [CommRing A] :
    points n hn A = kostantToralPointsSubgroup
      ((DynkinType.D n).lieBasis (DynkinType.valid_D.mpr hn)).rootGenerator
      ((DynkinType.D n).lieBasis (DynkinType.valid_D.mpr hn)).h
      (pinnedRep n hn) (lattice n).toAddSubgroup
      (pinnedRep_kostantForm_mem_lattice n hn)
      (isNilpotent_pinnedRep_rootGenerator n hn) (latticeBasis n) (basisWeight n) A := by
  -- The pinned signed-generator family uses the definitionally equal rank of D n.
  erw [kostantToralPointsSubgroup_def, ← definingIdeal_eq_pinned, points_def]

/-- Both signed simple-root morphisms into the ambient general linear scheme are the
exponentials of the pinned spin operators, with no change of parameter or basis. -/
theorem rootSubgroup_comp_carrierι_eq_pinned (i : Fin n ⊕ Fin n) :
    rootSubgroup n hn i ≫ carrierι n hn = kostantRootSubgroup
      ((DynkinType.D n).lieBasis (DynkinType.valid_D.mpr hn)).rootGenerator
      ((DynkinType.D n).lieBasis (DynkinType.valid_D.mpr hn)).h
      (pinnedRep n hn) (lattice n).toAddSubgroup
      (pinnedRep_kostantForm_mem_lattice n hn) i
      (isNilpotent_pinnedRep_rootGenerator n hn i) (latticeBasis n) := by
  -- Unfold the equal rank index types when comparing the two signed-root presentations.
  erw [rootSubgroup_comp_carrierι, kostantRootSubgroup_def, kostantRootSubgroup_def]
  congr 3
  apply congrArg Quiver.Hom.op
  exact kostantRootSubgroupCoordinateMap_eq_of_operator_eq
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pinnedRep_ι_rootGenerator n hn i).symm

/-- The matrix of each native signed root point is the pinned divided-power exponential over
any commutative value ring, with its original additive parameter. -/
theorem coe_rootSubgroupPoints_eq_pinned (i : Fin n ⊕ Fin n)
    (A : Type*) [CommRing A] (u : Multiplicative A) :
    (rootSubgroupPoints n hn i A u : Matrix.GeneralLinearGroup (Fin (dimension n)) A) =
      kostantRootSubgroupMatrix
        ((DynkinType.D n).lieBasis (DynkinType.valid_D.mpr hn)).rootGenerator
        ((DynkinType.D n).lieBasis (DynkinType.valid_D.mpr hn)).h
        (pinnedRep n hn) (lattice n).toAddSubgroup
        (pinnedRep_kostantForm_mem_lattice n hn) i
        (isNilpotent_pinnedRep_rootGenerator n hn i) (latticeBasis n)
        ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm u) := by
  rw [coe_rootSubgroupPoints]
  exact kostantRootSubgroupMatrix_eq_of_operator_eq
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pinnedRep_ι_rootGenerator n hn i).symm _

/-! ## The full spin Chevalley datum has the same ideal, scheme and points -/

/-- **The integral defining Hopf ideal of the full spin datum of type `Dₙ` is
`definingIdeal n hn`.** Both are toral closures on the same lattice, basis and weights, whose
numbered root operators agree. -/
theorem kostantToralDefiningIdeal_chevalleyDatum :
    kostantToralDefiningIdeal
        ((DynkinType.D n).lieBasis (DynkinType.valid_D.mpr hn)).rootGenerator
        ((DynkinType.D n).lieBasis (DynkinType.valid_D.mpr hn)).h
        (chevalleyDatum n hn).representation (chevalleyDatum n hn).lattice
        (chevalleyDatum n hn).representation_mem_lattice
        (chevalleyDatum n hn).isNilpotent_representation_rootGenerator
        (chevalleyDatum n hn).basis (chevalleyDatum n hn).coordinateWeight =
      definingIdeal n hn := by
  rw [chevalleyDatum_coordinateWeight, definingIdeal_eq_pinned]
  -- The fields of the exposed datum are the pinned spin data of `definingIdeal_eq_pinned`.
  rfl

/-- **The integral group scheme of the full spin datum of type `Dₙ` is the represented spin
carrier `TypeDSpinCarrier.groupScheme n hn`.** -/
theorem chevalleyDatum_groupScheme : (chevalleyDatum n hn).groupScheme = groupScheme n hn := by
  rw [DynkinType.ChevalleyDatum.groupScheme, kostantToralGroupScheme,
    kostantToralDefiningIdeal_chevalleyDatum, groupScheme_def]
  -- Both quotient presentations use the datum's dimension, which is `dimension n`.
  rfl

/-- The closed immersion of the group scheme of the full spin datum into the general linear group
scheme agrees with `carrierι n hn` across `chevalleyDatum_groupScheme`. -/
theorem chevalleyDatum_groupSchemeι :
    (chevalleyDatum n hn).groupSchemeι =
      eqToHom (chevalleyDatum_groupScheme n hn) ≫ carrierι n hn := by
  have h := (kostantToralDefiningIdeal_chevalleyDatum n hn).trans (definingIdeal_def n hn)
  rw [DynkinType.ChevalleyDatum.groupSchemeι_def, carrierι_def,
    kostantToralGroupSchemeι_def, kostantToralGroupSchemeι_def, eqToHom_trans_assoc,
    ← Category.assoc]
  exact congrArg (· ≫ eqToHom (GeneralLinear.groupScheme_def ℤ (dimension n)).symm)
    (CommHopfAlgCat.eqToHom_comp_quotientSpecι _ h).symm

/-- Across `chevalleyDatum_groupScheme`, the torus of the full spin datum is the represented
weight torus, with the same fundamental-weight parameters. -/
theorem chevalleyDatum_torus_comp_eqToHom_groupScheme :
    (chevalleyDatum n hn).torus ≫ eqToHom (chevalleyDatum_groupScheme n hn) =
      weightTorus n hn := by
  apply (cancel_mono (carrierι n hn)).1
  rw [Category.assoc, ← chevalleyDatum_groupSchemeι]
  -- The ambient dimensions and rank index types agree after reading the datum's fields.
  erw [DynkinType.ChevalleyDatum.torus_comp_groupSchemeι, weightTorus_comp_carrierι,
    chevalleyDatum_coordinateWeight]
  rfl

/-- Across `chevalleyDatum_groupScheme`, the positive simple root subgroup of the full spin datum
at node `i` is the numbered raising subgroup of the carrier at node `i`. -/
theorem chevalleyDatum_rootSubgroup_simpleIndex_comp_eqToHom_groupScheme
    (i : Fin (DynkinType.D n).rank) :
    (chevalleyDatum n hn).rootSubgroup
        ((DynkinType.D n).simpleIndex (DynkinType.valid_D.mpr hn) i) ≫
      eqToHom (chevalleyDatum_groupScheme n hn) = rootSubgroup n hn (.inl i) := by
  apply (cancel_mono (carrierι n hn)).1
  rw [Category.assoc, ← chevalleyDatum_groupSchemeι]
  -- The ambient `GL` dimension is the datum's dimension, definitionally `dimension n`.
  erw [DynkinType.ChevalleyDatum.rootSubgroup_simpleIndex_comp_groupSchemeι,
    rootSubgroup_comp_carrierι_eq_pinned]
  rfl

/-- Across `chevalleyDatum_groupScheme`, the negative simple root subgroup of the full spin datum
at node `i` is the numbered lowering subgroup of the carrier at node `i`. -/
theorem chevalleyDatum_rootSubgroup_reflectionPerm_simpleIndex_comp_eqToHom_groupScheme
    (i : Fin (DynkinType.D n).rank) :
    (chevalleyDatum n hn).rootSubgroup
        (((DynkinType.D n).simplyConnectedRootDatum (DynkinType.valid_D.mpr hn)).reflectionPerm
          ((DynkinType.D n).simpleIndex (DynkinType.valid_D.mpr hn) i)
          ((DynkinType.D n).simpleIndex (DynkinType.valid_D.mpr hn) i)) ≫
      eqToHom (chevalleyDatum_groupScheme n hn) = rootSubgroup n hn (.inr i) := by
  apply (cancel_mono (carrierι n hn)).1
  rw [Category.assoc, ← chevalleyDatum_groupSchemeι]
  -- The ambient `GL` dimension is the datum's dimension, definitionally `dimension n`.
  erw [DynkinType.ChevalleyDatum.rootSubgroup_reflectionPerm_simpleIndex_comp_groupSchemeι,
    rootSubgroup_comp_carrierι_eq_pinned]
  rfl

/-- **The point subgroup of the full spin datum of type `Dₙ` over any commutative ring `A` is
`points n hn A`**, including nonreduced rings and rings of characteristic two. -/
theorem chevalleyDatum_points (A : Type v) [CommRing A] :
    (chevalleyDatum n hn).points A = points n hn A := by
  rw [DynkinType.ChevalleyDatum.points_def, kostantToralDefiningIdeal_chevalleyDatum, points_def]
  -- The only remaining difference is the dimension read through the datum.
  rfl

/-! ## The isomorphism on points and its action on generators -/

/-- **The group isomorphism between the points of the full spin datum of type `Dₙ` and the points
of the represented spin carrier** over any commutative ring `A`, induced by the equality of matrix
subgroups of `GL_(2^n)(A)`. -/
def chevalleyDatumPointsEquiv (A : Type v) [CommRing A] :
    (chevalleyDatum n hn).points A ≃* points n hn A :=
  MulEquiv.subgroupCongr (chevalleyDatum_points n hn A)

/-- `chevalleyDatumPointsEquiv` is the identity on underlying invertible matrices. -/
@[simp]
theorem coe_chevalleyDatumPointsEquiv (A : Type v) [CommRing A]
    (g : (chevalleyDatum n hn).points A) :
    (chevalleyDatumPointsEquiv n hn A g : Matrix.GeneralLinearGroup (Fin (dimension n)) A) =
      (g : Matrix.GeneralLinearGroup (Fin (chevalleyDatum n hn).dim) A) :=
  (rfl)

/-- The inverse of `chevalleyDatumPointsEquiv` is the identity on underlying invertible
matrices. -/
@[simp]
theorem coe_chevalleyDatumPointsEquiv_symm (A : Type v) [CommRing A] (g : points n hn A) :
    ((chevalleyDatumPointsEquiv n hn A).symm g :
        Matrix.GeneralLinearGroup (Fin (chevalleyDatum n hn).dim) A) =
      (g : Matrix.GeneralLinearGroup (Fin (dimension n)) A) :=
  (rfl)

/-- **The positive simple root subgroup of the datum at node `i` is the raising subgroup of the
carrier at node `i`**, with the same additive parameter. -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex
    (i : Fin (DynkinType.D n).rank) (A : Type v) [CommRing A] (u : Multiplicative A) :
    chevalleyDatumPointsEquiv n hn A
        ((chevalleyDatum n hn).rootSubgroupPoints
          ((DynkinType.D n).simpleIndex (DynkinType.valid_D.mpr hn) i) A u) =
      rootSubgroupPoints n hn (.inl i) A u := by
  apply Subtype.ext
  rw [coe_chevalleyDatumPointsEquiv,
    DynkinType.ChevalleyDatum.coe_rootSubgroupPoints_simpleIndex]
  -- The datum's root matrix is the pinned divided-power exponential on the same lattice basis.
  exact (coe_rootSubgroupPoints_eq_pinned n hn (.inl i) A u).symm

/-- **The negative simple root subgroup of the datum at node `i` is the lowering subgroup of the
carrier at node `i`**, with the same additive parameter. -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_rootSubgroupPoints_reflectionPerm_simpleIndex
    (i : Fin (DynkinType.D n).rank) (A : Type v) [CommRing A] (u : Multiplicative A) :
    chevalleyDatumPointsEquiv n hn A
        ((chevalleyDatum n hn).rootSubgroupPoints
          (((DynkinType.D n).simplyConnectedRootDatum
              (DynkinType.valid_D.mpr hn)).reflectionPerm
            ((DynkinType.D n).simpleIndex (DynkinType.valid_D.mpr hn) i)
            ((DynkinType.D n).simpleIndex (DynkinType.valid_D.mpr hn) i)) A u) =
      rootSubgroupPoints n hn (.inr i) A u := by
  apply Subtype.ext
  rw [coe_chevalleyDatumPointsEquiv,
    DynkinType.ChevalleyDatum.coe_rootSubgroupPoints_reflectionPerm_simpleIndex]
  -- The datum's root matrix is the pinned divided-power exponential on the same lattice basis.
  exact (coe_rootSubgroupPoints_eq_pinned n hn (.inr i) A u).symm

/-- The inverse point isomorphism carries the raising subgroup of the carrier at node `i` to the
positive simple root subgroup of the datum at node `i`. -/
@[simp]
theorem chevalleyDatumPointsEquiv_symm_rootSubgroupPoints_inl (i : Fin n) (A : Type v)
    [CommRing A] (u : Multiplicative A) :
    (chevalleyDatumPointsEquiv n hn A).symm (rootSubgroupPoints n hn (.inl i) A u) =
      (chevalleyDatum n hn).rootSubgroupPoints
        ((DynkinType.D n).simpleIndex (DynkinType.valid_D.mpr hn) i) A u := by
  rw [MulEquiv.symm_apply_eq]
  exact (chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex n hn i A u).symm

/-- The inverse point isomorphism carries the lowering subgroup of the carrier at node `i` to the
negative simple root subgroup of the datum at node `i`. -/
@[simp]
theorem chevalleyDatumPointsEquiv_symm_rootSubgroupPoints_inr (i : Fin n) (A : Type v)
    [CommRing A] (u : Multiplicative A) :
    (chevalleyDatumPointsEquiv n hn A).symm (rootSubgroupPoints n hn (.inr i) A u) =
      (chevalleyDatum n hn).rootSubgroupPoints
        (((DynkinType.D n).simplyConnectedRootDatum (DynkinType.valid_D.mpr hn)).reflectionPerm
          ((DynkinType.D n).simpleIndex (DynkinType.valid_D.mpr hn) i)
          ((DynkinType.D n).simpleIndex (DynkinType.valid_D.mpr hn) i)) A u := by
  rw [MulEquiv.symm_apply_eq]
  exact (chevalleyDatumPointsEquiv_rootSubgroupPoints_reflectionPerm_simpleIndex n hn i A u).symm

/-- **The torus point of the datum with parameter `s` is the weight-torus point of the carrier
with the same parameter.** -/
@[simp↓]
theorem chevalleyDatumPointsEquiv_torusPoints (A : Type v) [CommRing A]
    (s : Fin (DynkinType.D n).rank → Aˣ) :
    chevalleyDatumPointsEquiv n hn A ((chevalleyDatum n hn).torusPoints A s) =
      weightTorusPoints n hn A s := by
  apply Subtype.ext
  rw [coe_chevalleyDatumPointsEquiv, DynkinType.ChevalleyDatum.coe_torusPoints,
    chevalleyDatum_coordinateWeight]
  -- The datum torus is the same diagonal matrix, written with the datum's dimension, so the
  -- carrier equation is applied rather than rewritten into the goal.
  exact (coe_weightTorusPoints n hn A s).symm

/-- The inverse point isomorphism carries the weight-torus point of the carrier with parameter
`s` to the torus point of the datum with the same parameter. -/
@[simp]
theorem chevalleyDatumPointsEquiv_symm_weightTorusPoints (A : Type v) [CommRing A]
    (s : Fin n → Aˣ) :
    (chevalleyDatumPointsEquiv n hn A).symm (weightTorusPoints n hn A s) =
      (chevalleyDatum n hn).torusPoints A s := by
  rw [MulEquiv.symm_apply_eq]
  exact (chevalleyDatumPointsEquiv_torusPoints n hn A s).symm

/-! ## Functoriality in the value ring and Frobenius -/

/-- `chevalleyDatumPointsEquiv` is natural with respect to ring homomorphisms `A →+* B`. -/
theorem chevalleyDatumPointsEquiv_map {A : Type v} {B : Type v'} [CommRing A] [CommRing B]
    (f : A →+* B) (g : (chevalleyDatum n hn).points A) :
    chevalleyDatumPointsEquiv n hn B
        (((chevalleyDatum n hn).pointsPresentation A).map
          ((chevalleyDatum n hn).pointsPresentation B) f g) =
      (pointsPresentation n hn A).map (pointsPresentation n hn B) f
        (chevalleyDatumPointsEquiv n hn A g) := by
  apply Subtype.ext
  rw [coe_chevalleyDatumPointsEquiv, GeneralLinear.IntegralPointsPresentation.coe_map,
    GeneralLinear.IntegralPointsPresentation.coe_map, coe_chevalleyDatumPointsEquiv]
  -- Match the exposed datum dimension `(chevalleyDatum n hn).dim` with `dimension n`.
  rfl

/-- The inverse of `chevalleyDatumPointsEquiv` is natural with respect to ring homomorphisms
`A →+* B`. -/
theorem chevalleyDatumPointsEquiv_symm_map {A : Type v} {B : Type v'} [CommRing A] [CommRing B]
    (f : A →+* B) (g : points n hn A) :
    (chevalleyDatumPointsEquiv n hn B).symm
        ((pointsPresentation n hn A).map (pointsPresentation n hn B) f g) =
      ((chevalleyDatum n hn).pointsPresentation A).map
        ((chevalleyDatum n hn).pointsPresentation B) f
        ((chevalleyDatumPointsEquiv n hn A).symm g) := by
  apply (chevalleyDatumPointsEquiv n hn B).injective
  rw [MulEquiv.apply_symm_apply, chevalleyDatumPointsEquiv_map, MulEquiv.apply_symm_apply]

/-- **The point isomorphism intertwines the `p ^ k`-power Frobenius of the datum with
`TypeDSpinCarrier.frobenius n hn p k A`.** -/
@[simp]
theorem chevalleyDatumPointsEquiv_frobenius (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (g : (chevalleyDatum n hn).points A) :
    chevalleyDatumPointsEquiv n hn A ((chevalleyDatum n hn).frobenius p k A g) =
      frobenius n hn p k A (chevalleyDatumPointsEquiv n hn A g) := by
  rw [DynkinType.ChevalleyDatum.frobenius_def, frobenius_eq_map, chevalleyDatumPointsEquiv_map]

/-- The inverse point isomorphism intertwines `TypeDSpinCarrier.frobenius n hn p k A` with the
Frobenius of the datum. -/
@[simp]
theorem chevalleyDatumPointsEquiv_symm_frobenius (p k : ℕ) (A : Type v) [CommRing A]
    [ExpChar A p] (g : points n hn A) :
    (chevalleyDatumPointsEquiv n hn A).symm (frobenius n hn p k A g) =
      (chevalleyDatum n hn).frobenius p k A ((chevalleyDatumPointsEquiv n hn A).symm g) := by
  rw [MulEquiv.symm_apply_eq, chevalleyDatumPointsEquiv_frobenius, MulEquiv.apply_symm_apply]

end

end TauCeti.TypeDSpinCarrier
