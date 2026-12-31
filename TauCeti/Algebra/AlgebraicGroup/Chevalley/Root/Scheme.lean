/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Subgroup

/-!
# All-root morphisms into pinned Kostant toral group schemes

For every numbered root, the divided-power exponential on a Kostant-stable lattice is a
polynomial map, not just a homomorphism on field-valued points. This file factors its integral
group-scheme morphism through the pinned Kostant toral group scheme, and specializes it to every
Chevalley datum. The factorization uses the universal additive-group point: the Weyl conjugation
theorem puts its exponential in the elementary group, so it annihilates the defining Hopf ideal.
In particular this works over nonreduced value rings and does not infer an integral identity
from points over fields.

`TauCeti.DynkinType.chevalleyRootSubgroupToToral` needs only Kostant stability, nilpotence of the
simple generators, a lattice basis and torus characters. Its specialization
`TauCeti.DynkinType.ChevalleyDatum.rootSubgroup` is the morphism `𝔾ₐ → G_D`, distinct from
`TauCeti.DynkinType.ChevalleyDatum.rootSubgroupPoints`, the homomorphism on matrix points.
`TauCeti.DynkinType.ChevalleyDatum.rootSubgroupCoordinateMap` is the same morphism as a homomorphism
of Hopf algebras `ℤ[G_D] → ℤ[𝔾ₐ]`, and on points over a commutative ring it gives
`rootSubgroupPoints`. The composites of the morphisms `𝔾ₐ → G_D` into `GLₙ` are the polynomial
exponentials, agreeing at positive and negative simple roots with the original Kostant root
subgroups. Their action on scheme-valued points is the lattice action in the chosen basis. This file
does not assert that these morphisms are closed immersions.

The construction uses the all-root exponential and Weyl conjugation of
`TauCeti.DynkinType.chevalleyRootSubgroup`, and the polynomial reconstruction
`TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroup`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

open AlgebraicGeometry CategoryTheory TensorProduct WithConv
open TauCeti.UniversalEnvelopingAlgebra
open scoped CategoryTheory.MonObj

namespace TauCeti.DynkinType

noncomputable section

-- Use the scalar-action instance carried by the value algebra in the lattice tensor product.
attribute [local instance high] Algebra.toModule

variable {t : DynkinType} {ht : t.Valid}

section Toral

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ (t.lieAlgebra ht) →ₐ[ℚ] Module.End ℚ V)
variable (M : AddSubgroup V)
variable (hM : ∀ u ∈ UniversalEnvelopingAlgebra.kostantForm
  (t.lieBasis ht).rootGenerator (t.lieBasis ht).h,
  ∀ v ∈ M, ρ u v ∈ M)
variable (hnil : ∀ i, IsNilpotent
  (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).rootGenerator i))))
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ M) (χ : Fin n → Fin t.rank → ℤ)

/-- The polynomial exponential of a root in a lattice basis is the matrix of the all-root
lattice action. -/
theorem kostantRootSubgroupMatrix_eq_matrix_chevalleyRootSubgroup
    (γ : Fin t.numRoots) (A : Type*) [CommRing A]
    (q : HopfAlgebra.points (R := ℤ) (H := AdditiveGroup.coordinateHopfAlgebra ℤ)
      (CommAlgCat.of ℤ A)) :
    kostantRootSubgroupMatrix (t.chevalleySystem ht) (t.lieBasis ht).h ρ M
        (kostantForm_chevalleySystem_smul_mem ρ M hM hnil) γ
        (isNilpotent_apply_ι_chevalleySystem ρ hnil γ) b q =
      Units.map (LinearMap.toMatrixAlgEquiv (b.baseChange A)).toMulEquiv
        (chevalleyRootSubgroup ρ M hM hnil γ (CommAlgCat.of ℤ A)
          (AdditiveGroup.gaPointsMulEquiv q)) := by
  rw [kostantRootSubgroupMatrix_def, MonoidHom.comp_apply]
  congr 1
  apply Units.ext
  rw [kostantRootSubgroupPoints_val, chevalleyRootSubgroup_val]

/-- Every all-root exponential matrix is a point of the pinned Kostant toral closure over
any commutative value ring. -/
theorem kostantRootSubgroupMatrix_chevalleySystem_mem_toralPoints (A : Type*) [CommRing A]
    (γ : Fin t.numRoots)
    (q : HopfAlgebra.points (R := ℤ) (H := AdditiveGroup.coordinateHopfAlgebra ℤ)
      (CommAlgCat.of ℤ A)) :
    kostantRootSubgroupMatrix (t.chevalleySystem ht) (t.lieBasis ht).h ρ M
        (kostantForm_chevalleySystem_smul_mem ρ M hM hnil) γ
        (isNilpotent_apply_ι_chevalleySystem ρ hnil γ) b q ∈
      kostantToralPointsSubgroup (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        ρ M hM hnil b χ A := by
  rw [kostantRootSubgroupMatrix_eq_matrix_chevalleyRootSubgroup ρ M hM hnil]
  exact basisMatrix_chevalleyRootSubgroup_mem_toralPoints ρ M hM hnil b χ γ A
    (AdditiveGroup.gaPointsMulEquiv q)

/-- The ambient coordinate morphism of every root kills the defining ideal of the pinned
Kostant toral closure. This is tested at the universal additive-group point. -/
theorem kostantToralDefiningIdeal_toIdeal_le_ker_kostantRootSubgroupCoordinateMap
    (γ : Fin t.numRoots) :
    (kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
      ρ M hM hnil b χ).toIdeal ≤
    RingHom.ker (kostantRootSubgroupCoordinateMap (t.chevalleySystem ht) (t.lieBasis ht).h
      ρ M (kostantForm_chevalleySystem_smul_mem ρ M hM hnil) γ
      (isNilpotent_apply_ι_chevalleySystem ρ hnil γ) b).hom.toAlgHom.toRingHom := by
  let A : Type := AdditiveGroup.coordinateHopfAlgebra ℤ
  have htoral := kostantRootSubgroupMatrix_chevalleySystem_mem_toralPoints ρ M hM hnil b χ A γ
    (toConv (AlgHom.id ℤ A))
  rw [kostantToralPointsSubgroup_def,
    ← pointsMulEquiv_kostantRootSubgroupCoordinateMap,
    GeneralLinear.pointToGeneralLinear_mem_hopfIdealPointsSubgroup_iff_toIdeal_le_ker] at htoral
  exact htoral

/-- The coordinate morphism of an all-root subgroup, factored through the coordinate Hopf
algebra of the pinned Kostant toral closure. -/
def chevalleyRootSubgroupToralCoordinateMap (γ : Fin t.numRoots) :
    CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra ℤ n)
        (kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
          ρ M hM hnil b χ) ⟶ AdditiveGroup.coordinateHopfAlgebra ℤ :=
  CommHopfAlgCat.liftQuotient _
    (kostantRootSubgroupCoordinateMap (t.chevalleySystem ht) (t.lieBasis ht).h ρ M
      (kostantForm_chevalleySystem_smul_mem ρ M hM hnil) γ
      (isNilpotent_apply_ι_chevalleySystem ρ hnil γ) b)
    (kostantToralDefiningIdeal_toIdeal_le_ker_kostantRootSubgroupCoordinateMap ρ M hM hnil b χ γ)

/-- The factored root coordinate morphism recovers the ambient polynomial exponential. -/
@[simp]
theorem mkQuotient_comp_chevalleyRootSubgroupToralCoordinateMap (γ : Fin t.numRoots) :
    CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra ℤ n)
        (kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
          ρ M hM hnil b χ) ≫ chevalleyRootSubgroupToralCoordinateMap ρ M hM hnil b χ γ =
      kostantRootSubgroupCoordinateMap (t.chevalleySystem ht) (t.lieBasis ht).h ρ M
        (kostantForm_chevalleySystem_smul_mem ρ M hM hnil) γ
        (isNilpotent_apply_ι_chevalleySystem ρ hnil γ) b :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- A surjective root coordinate map remains surjective after factoring through the pinned
Kostant toral closure. -/
theorem chevalleyRootSubgroupToralCoordinateMap_surjective_of_surjective (γ : Fin t.numRoots)
    (hγ : Function.Surjective (kostantRootSubgroupCoordinateMap (t.chevalleySystem ht)
      (t.lieBasis ht).h ρ M (kostantForm_chevalleySystem_smul_mem ρ M hM hnil) γ
      (isNilpotent_apply_ι_chevalleySystem ρ hnil γ) b).hom) :
    Function.Surjective (chevalleyRootSubgroupToralCoordinateMap ρ M hM hnil b χ γ).hom :=
  CommHopfAlgCat.liftQuotient_surjective_of_surjective _ _ _ hγ

/-- The integral root-subgroup morphism into the pinned Kostant toral closure for every
numbered root. -/
def chevalleyRootSubgroupToToral (γ : Fin t.numRoots) :
    AdditiveGroup.groupScheme ℤ ⟶
      kostantToralGroupScheme (t.lieBasis ht).rootGenerator (t.lieBasis ht).h ρ M hM hnil b χ :=
  eqToHom (AdditiveGroup.groupScheme_def ℤ) ≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).map
      (chevalleyRootSubgroupToralCoordinateMap ρ M hM hnil b χ γ).op

/-- The all-root morphism is the relative spectrum of its factored coordinate morphism. -/
theorem chevalleyRootSubgroupToToral_def (γ : Fin t.numRoots) :
    chevalleyRootSubgroupToToral ρ M hM hnil b χ γ =
      eqToHom (AdditiveGroup.groupScheme_def ℤ) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).map
          (chevalleyRootSubgroupToralCoordinateMap ρ M hM hnil b χ γ).op :=
  (rfl)

/-- Including the all-root morphism into `GLₙ` recovers the polynomial exponential. -/
@[simp]
theorem chevalleyRootSubgroupToToral_comp_ι (γ : Fin t.numRoots) :
    chevalleyRootSubgroupToToral ρ M hM hnil b χ γ ≫
        kostantToralGroupSchemeι (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
          ρ M hM hnil b χ =
      kostantRootSubgroup (t.chevalleySystem ht) (t.lieBasis ht).h ρ M
        (kostantForm_chevalleySystem_smul_mem ρ M hM hnil) γ
        (isNilpotent_apply_ι_chevalleySystem ρ hnil γ) b := by
  rw [chevalleyRootSubgroupToToral_def, kostantToralGroupSchemeι_def,
    CommHopfAlgCat.quotientSpecι_def, kostantRootSubgroup_def]
  slice_lhs 2 3 =>
    rw [← (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).map_comp,
      ← op_comp, mkQuotient_comp_chevalleyRootSubgroupToralCoordinateMap]

/-- On scheme-valued points the all-root morphism acts by the lattice exponential in the
chosen basis. -/
theorem schemePointsMulEquiv_chevalleyRootSubgroupToToral (γ : Fin t.numRoots)
    (A : Type) [CommRing A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (AdditiveGroup.groupScheme ℤ).X) :
    GeneralLinear.schemePointsMulEquiv n A
        (p ≫ (chevalleyRootSubgroupToToral ρ M hM hnil b χ γ).hom.hom ≫
          (kostantToralGroupSchemeι (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
            ρ M hM hnil b χ).hom.hom) =
      kostantRootSubgroupMatrix (t.chevalleySystem ht) (t.lieBasis ht).h ρ M
        (kostantForm_chevalleySystem_smul_mem ρ M hM hnil) γ
        (isNilpotent_apply_ι_chevalleySystem ρ hnil γ) b
        ((AdditiveGroup.groupSchemePointMulEquiv A).symm p) := by
  have h : (chevalleyRootSubgroupToToral ρ M hM hnil b χ γ).hom.hom ≫
      (kostantToralGroupSchemeι (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        ρ M hM hnil b χ).hom.hom =
      (kostantRootSubgroup (t.chevalleySystem ht) (t.lieBasis ht).h ρ M
        (kostantForm_chevalleySystem_smul_mem ρ M hM hnil) γ
        (isNilpotent_apply_ι_chevalleySystem ρ hnil γ) b).hom.hom :=
    congrArg (fun f => f.hom.hom) (chevalleyRootSubgroupToToral_comp_ι ρ M hM hnil b χ γ)
  rw [h]
  exact schemePointsMulEquiv_kostantRootSubgroup _ _ _ _ _ _ _ _ A p

/-- At a positive simple root, including the all-root morphism into `GLₙ` gives the
original simple-root Kostant subgroup. -/
theorem chevalleyRootSubgroupToToral_simpleIndex_comp_ι (i : Fin t.rank) :
    chevalleyRootSubgroupToToral ρ M hM hnil b χ (t.simpleIndex ht i) ≫
        kostantToralGroupSchemeι (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
          ρ M hM hnil b χ =
      kostantRootSubgroup (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        ρ M hM (.inl i) (hnil (.inl i)) b := by
  rw [chevalleyRootSubgroupToToral_comp_ι]
  exact kostantRootSubgroup_eq_of_operator_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp)

/-- At a negative simple root, including the all-root morphism into `GLₙ` gives the
original negative-simple-root Kostant subgroup. -/
theorem chevalleyRootSubgroupToToral_reflectionPerm_simpleIndex_comp_ι (i : Fin t.rank) :
    chevalleyRootSubgroupToToral ρ M hM hnil b χ
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i)) ≫
      kostantToralGroupSchemeι (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        ρ M hM hnil b χ =
      kostantRootSubgroup (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        ρ M hM (.inr i) (hnil (.inr i)) b := by
  rw [chevalleyRootSubgroupToToral_comp_ι]
  exact kostantRootSubgroup_eq_of_operator_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp)

end Toral

namespace ChevalleyDatum

variable (D : ChevalleyDatum t ht)

/-- The integral root-subgroup morphism `𝔾ₐ → G_D` for every numbered root. Its composite
into the general linear group is the divided-power exponential of the named root vector. -/
def rootSubgroup (γ : Fin t.numRoots) : AdditiveGroup.groupScheme ℤ ⟶ D.groupScheme :=
  chevalleyRootSubgroupToToral D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight γ

/-- The datum's root morphism specializes the all-root morphism into the pinned toral closure. -/
theorem rootSubgroup_def (γ : Fin t.numRoots) :
    D.rootSubgroup γ =
      chevalleyRootSubgroupToToral D.representation D.lattice D.representation_mem_lattice
        D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight γ :=
  (rfl)

/-- The root subgroup of a root of a Chevalley datum, as a homomorphism of coordinate Hopf
algebras. -/
def rootSubgroupCoordinateMap (γ : Fin t.numRoots) :
    D.coordinateHopfAlgebra ⟶ AdditiveGroup.coordinateHopfAlgebra ℤ :=
  chevalleyRootSubgroupToralCoordinateMap D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight γ

theorem rootSubgroupCoordinateMap_def (γ : Fin t.numRoots) : D.rootSubgroupCoordinateMap γ =
    chevalleyRootSubgroupToralCoordinateMap D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight γ :=
  (rfl)

/-- Composed with the quotient map from the coordinate algebra of `GLₙ`, a root subgroup is the
polynomial exponential of its root vector. -/
@[simp]
theorem mkQuotient_comp_rootSubgroupCoordinateMap (γ : Fin t.numRoots) :
    CommHopfAlgCat.mkQuotient _ _ ≫ D.rootSubgroupCoordinateMap γ =
      kostantRootSubgroupCoordinateMap (t.chevalleySystem ht)
        (t.lieBasis ht).h D.representation D.lattice
        (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
          D.representation_mem_lattice D.isNilpotent_representation_rootGenerator) γ
        (isNilpotent_apply_ι_chevalleySystem D.representation
          D.isNilpotent_representation_rootGenerator γ) D.basis := by
  rw [rootSubgroupCoordinateMap_def, mkQuotient_comp_chevalleyRootSubgroupToralCoordinateMap]

/-- At a positive simple root, the composite with the quotient map from the coordinate algebra of
`GLₙ` is the coordinate map of the simple-root Kostant subgroup. -/
theorem mkQuotient_comp_rootSubgroupCoordinateMap_simpleIndex (i : Fin t.rank) :
    CommHopfAlgCat.mkQuotient _ _ ≫ D.rootSubgroupCoordinateMap (t.simpleIndex ht i) =
      kostantRootSubgroupCoordinateMap (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        D.representation D.lattice D.representation_mem_lattice (.inl i)
        (D.isNilpotent_representation_rootGenerator (.inl i)) D.basis := by
  rw [mkQuotient_comp_rootSubgroupCoordinateMap]
  -- The Chevalley system takes the root generator as its vector at this root.
  apply kostantRootSubgroupCoordinateMap_eq_of_operator_eq
  simp

/-- At a negative simple root, the composite with the quotient map from the coordinate algebra of
`GLₙ` is the coordinate map of the negative-simple-root Kostant subgroup. -/
theorem mkQuotient_comp_rootSubgroupCoordinateMap_reflectionPerm_simpleIndex (i : Fin t.rank) :
    CommHopfAlgCat.mkQuotient _ _ ≫ D.rootSubgroupCoordinateMap
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i)) =
      kostantRootSubgroupCoordinateMap (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        D.representation D.lattice D.representation_mem_lattice (.inr i)
        (D.isNilpotent_representation_rootGenerator (.inr i)) D.basis := by
  rw [mkQuotient_comp_rootSubgroupCoordinateMap]
  -- The Chevalley system takes the root generator as its vector at this root.
  apply kostantRootSubgroupCoordinateMap_eq_of_operator_eq
  simp

/-- A root subgroup of a Chevalley datum is the spectrum of `rootSubgroupCoordinateMap`. -/
theorem rootSubgroup_eq_eqToHom_comp_hopfSpec_map (γ : Fin t.numRoots) :
    D.rootSubgroup γ = eqToHom (AdditiveGroup.groupScheme_def ℤ) ≫
      (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).map (D.rootSubgroupCoordinateMap γ).op := by
  rw [rootSubgroup_def, chevalleyRootSubgroupToToral_def, rootSubgroupCoordinateMap_def]

/-- A root subgroup followed by the spectrum of a homomorphism of Hopf algebras is the spectrum of
the composite homomorphism. -/
theorem rootSubgroup_comp_hopfSpec_map (γ : Fin t.numRoots) {Y : _root_.CommHopfAlgCat.{0} ℤ}
    (f : Y ⟶ D.coordinateHopfAlgebra) :
    D.rootSubgroup γ ≫ (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).map f.op =
      eqToHom (AdditiveGroup.groupScheme_def ℤ) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).map
          (f ≫ D.rootSubgroupCoordinateMap γ).op := by
  rw [rootSubgroup_eq_eqToHom_comp_hopfSpec_map, op_comp, Functor.map_comp]
  -- `D.groupScheme` is the spectrum of the coordinate algebra by definition, not syntactically.
  exact Category.assoc ..

/-- Including the root morphism into `GLₙ` recovers the original polynomial exponential. -/
@[simp]
theorem rootSubgroup_comp_groupSchemeι (γ : Fin t.numRoots) :
    D.rootSubgroup γ ≫ D.groupSchemeι =
      kostantRootSubgroup (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice
        (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
          D.representation_mem_lattice D.isNilpotent_representation_rootGenerator) γ
        (isNilpotent_apply_ι_chevalleySystem D.representation
          D.isNilpotent_representation_rootGenerator γ) D.basis := by
  rw [rootSubgroup_def, groupSchemeι_def]
  exact chevalleyRootSubgroupToToral_comp_ι D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
    D.basis D.coordinateWeight γ

/-- At a positive simple root the composite into `GLₙ` is the original simple-root
Kostant subgroup. -/
theorem rootSubgroup_simpleIndex_comp_groupSchemeι (i : Fin t.rank) :
    D.rootSubgroup (t.simpleIndex ht i) ≫ D.groupSchemeι =
      kostantRootSubgroup (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        D.representation D.lattice D.representation_mem_lattice (.inl i)
        (D.isNilpotent_representation_rootGenerator (.inl i)) D.basis := by
  rw [rootSubgroup_def, groupSchemeι_def]
  exact chevalleyRootSubgroupToToral_simpleIndex_comp_ι D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
    D.basis D.coordinateWeight i

/-- At a negative simple root the composite into `GLₙ` is the original negative-simple-root
Kostant subgroup. -/
theorem rootSubgroup_reflectionPerm_simpleIndex_comp_groupSchemeι (i : Fin t.rank) :
    D.rootSubgroup
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i)) ≫
      D.groupSchemeι =
      kostantRootSubgroup (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        D.representation D.lattice D.representation_mem_lattice (.inr i)
        (D.isNilpotent_representation_rootGenerator (.inr i)) D.basis := by
  rw [rootSubgroup_def, groupSchemeι_def]
  exact chevalleyRootSubgroupToToral_reflectionPerm_simpleIndex_comp_ι
    D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight i

/-- At a positive simple root the datum's root morphism is the original Kostant morphism
into the toral group scheme. -/
theorem rootSubgroup_simpleIndex_eq_kostantRootSubgroupToToral (i : Fin t.rank) :
    D.rootSubgroup (t.simpleIndex ht i) =
      kostantRootSubgroupToToral (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        D.representation D.lattice D.representation_mem_lattice
        D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight (.inl i) := by
  apply (cancel_mono D.groupSchemeι).1
  rw [rootSubgroup_simpleIndex_comp_groupSchemeι, groupSchemeι_def,
    kostantRootSubgroupToToral_comp_ι]

/-- At a negative simple root the datum's root morphism is the original Kostant morphism
into the toral group scheme. -/
theorem rootSubgroup_reflectionPerm_simpleIndex_eq_kostantRootSubgroupToToral
    (i : Fin t.rank) :
    D.rootSubgroup
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i)) =
      kostantRootSubgroupToToral (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        D.representation D.lattice D.representation_mem_lattice
        D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight (.inr i) := by
  apply (cancel_mono D.groupSchemeι).1
  rw [rootSubgroup_reflectionPerm_simpleIndex_comp_groupSchemeι, groupSchemeι_def,
    kostantRootSubgroupToToral_comp_ι]

/-- On scheme-valued points the integral root morphism is the datum's matrix-point root
subgroup, with the same additive parameter. -/
@[simp]
theorem schemePointsMulEquiv_rootSubgroup (γ : Fin t.numRoots) (A : Type) [CommRing A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (AdditiveGroup.groupScheme ℤ).X) :
    GeneralLinear.schemePointsMulEquiv D.dim A
        (p ≫ (D.rootSubgroup γ).hom.hom ≫ D.groupSchemeι.hom.hom) =
      (D.rootSubgroupPoints γ A
        (AdditiveGroup.gaPointsMulEquiv ((AdditiveGroup.groupSchemePointMulEquiv A).symm p)) :
          Matrix.GeneralLinearGroup (Fin D.dim) A) := by
  rw [rootSubgroup_def, groupSchemeι_def, schemePointsMulEquiv_chevalleyRootSubgroupToToral,
    coe_rootSubgroupPoints, kostantRootSubgroupMatrix_eq_matrix_chevalleyRootSubgroup]

/-- On points over a commutative ring `A`, `rootSubgroupCoordinateMap γ` is
`D.rootSubgroupPoints γ A`. -/
-- With plain `simp` this never applies, because `mapDomain_apply` rewrites the left side first.
@[simp↓]
theorem mulEquiv_mapDomain_rootSubgroupCoordinateMap (γ : Fin t.numRoots) (A : Type v) [CommRing A]
    [i : Algebra ℤ A] (q : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A)) :
    (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
      ((D.rootSubgroupCoordinateMap γ).hom.mapDomain q) =
        D.rootSubgroupPoints γ A (AdditiveGroup.gaPointsMulEquiv q) := by
  -- `D.rootSubgroupPoints γ A` uses the canonical `ℤ`-algebra structure on `A`.
  obtain rfl : i = Ring.toIntAlgebra A := Subsingleton.elim _ _
  apply Subtype.ext
  rw [GeneralLinear.IntegralPointsPresentation.coe_mulEquiv_mapDomain,
    mkQuotient_comp_rootSubgroupCoordinateMap, coe_rootSubgroupPoints,
    ← kostantRootSubgroupMatrix_eq_matrix_chevalleyRootSubgroup,
    ← pointsMulEquiv_kostantRootSubgroupCoordinateMap,
    GeneralLinear.pointsMulEquiv_apply, BialgHom.mapDomain_apply]

end ChevalleyDatum

end

end TauCeti.DynkinType
