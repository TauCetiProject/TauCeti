/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import TauCeti.AlgebraicTopology.Singular.Subspace
public import TauCeti.Algebra.Homology.Functor.AsFunctor
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.ShortExact
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import Mathlib.Topology.Sheaves.SheafOfFunctions
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Algebra.Homology.Single
import TauCeti.Topology.Sheaves.Flasque.Locality
import TauCeti.Algebra.Homology.Adjunction
import TauCeti.Algebra.Homology.Single.Kernel
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Singular cochain presheaves and their sheafification

The degree-`n` singular cochain presheaf of a space assigns to an open set its degree-`n`
singular cochains. The restrictions are induced by inclusions of open sets, and the ordinary
singular coboundary gives the differential of the cochain complex. Restriction of singular
cochains to a smaller open is surjective, since the inclusion of singular chains in each
degree is a split monomorphism. Thus each term of the presheaf complex is flasque.

We construct the complex of presheaves from the singular chain functor and the existing
linear Yoneda cochain functor, and its degreewise sheafification with the canonical cochain
map from the presheaf complex. For abelian coefficient categories, evaluation on each open
is the canonical `TopCat.singularCochainComplex`, and restrictions are the components of
`TopCat.singularCochainComplexMap`. For ordinary abelian group coefficients, take the chain
coefficient object `ℤ` and the cochain value object the specified abelian group in the
category of `ℤ`-modules. These complexes supply the presheaf and sheafification used in
the singular-cochain resolution of the constant sheaf on Hausdorff CW complexes.
The constant presheaf maps to degree-zero cochains by the native constant-cochain construction;
this augmentation has zero coboundary. Sheafification induces a cochain map from the constant
sheaf in degree zero, compatible with the presheaf sheafification units. In degree zero, the
presheaf is the sheaf of arbitrary functions on points with values in the coefficient morphisms,
so its sheafification is flasque on every space. Compatible raw cochains on a covering sieve have
a global extension, and every first-plus cochain has a raw representative on the whole open set.
Hence the first-plus presheaves are flasque. These constructions do not assert higher exactness or
higher-degree flasqueness of the sheafification on arbitrary spaces.

For nested opens, the extended relative cochains map to the mapping cocone of restriction
on sections of the singular cochain sheaf. The comparison is natural in squares of inclusions
and is a quasi-isomorphism when the two maps from cochains to sections are quasi-isomorphisms.

## References

The presheaf complex, its constant-coefficient augmentation, sheafification and surjectivity
of restrictions and first-plus descent are adapted from Paul-Lez/HodgeConjecture:

* [Cochain.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Singular/Sheaf/Cochain.lean)
* [Degree-zero descent](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainDescent.lean)
* [CochainFlasque.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainFlasque.lean)
* The relative comparison is adapted from the Formal Conjectures authors' work in
  [RelativeCochainConeNaturality](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/RelativeCochainConeNaturality.lean)
  and [GlobalRestriction](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/GlobalRestriction.lean).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u v w r

namespace TopCat

variable {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C]
  (X : TopCat.{u}) (R : C) (k : Type r) [Ring k]

section Preadditive

variable [Preadditive C] [Linear k C] (M : C)

/-- The complex of presheaves on `X` whose sections are singular cochains on each open. -/
def singularCochainPresheafComplex : CochainComplex (X.Presheaf (ModuleCat.{w} k)) ℕ :=
  ((Opens.toTopCat X).op ⋙ ((AlgebraicTopology.singularChainComplexFunctor C).obj R).op ⋙
    TauCeti.ChainComplex.linearYonedaFunctor k M).asHomologicalComplex

/-- The sections of the presheaf over an open set are the singular cochains of that set. -/
theorem singularCochainPresheafComplex_X_obj (U : Opens X) (n : ℕ) :
    ((X.singularCochainPresheafComplex R k M).X n).obj (op U) =
      ((TauCeti.ChainComplex.linearYonedaFunctor k M).obj
        (op ((toSSet.obj ((Opens.toTopCat X).obj U)).chainComplex R))).X n :=
  (rfl)

/-- A section in degree `n` is a morphism from degree-`n` singular chains to the coefficient
object. -/
def singularCochainPresheafSectionEquiv (U : Opens X) (n : ℕ) :
    ((X.singularCochainPresheafComplex R k M).X n).obj (op U) ≃ₗ[k]
      (((toSSet.obj ((Opens.toTopCat X).obj U)).chainComplex R).X n ⟶ M) :=
  LinearEquiv.refl k _

/-- The differential on each open is precomposition with the singular boundary. -/
@[simp]
theorem singularCochainPresheafComplex_d_app_apply (U : Opens X) (i j : ℕ)
    (g : ((X.singularCochainPresheafComplex R k M).X i).obj (op U)) :
    (X.singularCochainPresheafSectionEquiv R k M U j)
        (((X.singularCochainPresheafComplex R k M).d i j).app (op U) g) =
      ((toSSet.obj ((Opens.toTopCat X).obj U)).chainComplex R).d j i ≫
        (X.singularCochainPresheafSectionEquiv R k M U i) g := (rfl)

/-- Restriction along an inclusion of opens is precomposition with the induced singular chain
map. -/
@[simp]
theorem singularCochainPresheafComplex_X_map_apply {U V : Opens X} (i : U ⟶ V) (n : ℕ)
    (g : ((X.singularCochainPresheafComplex R k M).X n).obj (op V)) :
    (X.singularCochainPresheafSectionEquiv R k M U n)
        (((X.singularCochainPresheafComplex R k M).X n).map i.op g) =
      (SSet.chainComplexMap (toSSet.map ((Opens.toTopCat X).map i)) R).f n ≫
        (X.singularCochainPresheafSectionEquiv R k M V n) g := (rfl)


/-- The constant presheaf with value the coefficient module maps to singular zero-cochains
by assigning the same coefficient to each vertex. This supplies the presheaf-level augmentation
used in the singular-cochain sheaf resolution. -/
def singularCochainPresheafAugmentation :
    (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of k (R ⟶ M)) ⟶
      (X.singularCochainPresheafComplex R k M).X 0 where
  app U := ModuleCat.ofHom <|
    (X.singularCochainPresheafSectionEquiv R k M U.unop 0).symm.toLinearMap.comp
      ({ toFun := (toSSet.obj ((Opens.toTopCat X).obj U.unop)).constCochain
         map_add' := SSet.constCochain_add _
         map_smul' := SSet.constCochain_smul _ } : (R ⟶ M) →ₗ[k] _)
  naturality U V i := by
    -- Unfold the module carriers of the constant presheaf and linear Yoneda for rewriting.
    erw [Functor.const_obj_map, Category.id_comp]
    apply ConcreteCategory.hom_ext
    intro e
    apply (X.singularCochainPresheafSectionEquiv R k M V.unop 0).injective
    erw [ConcreteCategory.comp_apply, ← Quiver.Hom.op_unop i,
      singularCochainPresheafComplex_X_map_apply]
    erw [ModuleCat.ofHom_apply, ModuleCat.ofHom_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact (SSet.chainComplexMap_f_comp_constCochain _ _).symm

/-- The degree-zero augmentation evaluates to the constant singular cochain. -/
@[simp]
theorem singularCochainPresheafAugmentation_app_apply (U : Opens X) (e : R ⟶ M) :
    dsimp% only [Functor.const_obj_obj]
    (X.singularCochainPresheafSectionEquiv R k M U 0)
        ((X.singularCochainPresheafAugmentation R k M).app (op U) e) =
      (toSSet.obj ((Opens.toTopCat X).obj U)).constCochain e :=
  LinearEquiv.apply_symm_apply _ _

/-- Constant singular zero-cochains have zero coboundary. -/
@[reassoc (attr := simp)]
theorem singularCochainPresheafAugmentation_comp_d :
    X.singularCochainPresheafAugmentation R k M ≫
      (X.singularCochainPresheafComplex R k M).d 0 1 = 0 := by
  ext U e
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
    NatTrans.app_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  apply (X.singularCochainPresheafSectionEquiv R k M U.unop 1).injective
  rw [map_zero, singularCochainPresheafComplex_d_app_apply,
    singularCochainPresheafAugmentation_app_apply]
  exact (toSSet.obj ((Opens.toTopCat X).obj U.unop)).d_comp_constCochain e


/-- The constant coefficient presheaf, concentrated in degree zero, augments the singular
cochain presheaf complex. -/
def constantToSingularCochainPresheafComplex :
    (CochainComplex.single₀ (X.Presheaf (ModuleCat.{w} k))).obj
        ((Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of k (R ⟶ M))) ⟶
      X.singularCochainPresheafComplex R k M :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨X.singularCochainPresheafAugmentation R k M,
      X.singularCochainPresheafAugmentation_comp_d R k M⟩

/-- In degree zero the augmentation is the constant-cochain map. -/
@[simp]
theorem constantToSingularCochainPresheafComplex_f_zero :
    (X.constantToSingularCochainPresheafComplex R k M).f 0 =
      X.singularCochainPresheafAugmentation R k M :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _


section Sheafification

variable [HasWeakSheafify (Opens.grothendieckTopology X) (ModuleCat.{w} k)]

local instance :
    (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).Additive :=
  (sheafificationAdjunction _ _).left_adjoint_additive

/-- The degreewise sheafification of the singular cochain presheaf complex. -/
def singularCochainSheafComplex : CochainComplex (X.Sheaf (ModuleCat.{w} k)) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (X.singularCochainPresheafComplex R k M)

/-- The singular cochain sheaf complex is degreewise sheafification of its presheaf complex. -/
theorem singularCochainSheafComplex_def :
    X.singularCochainSheafComplex R k M =
      ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (X.singularCochainPresheafComplex R k M) := (rfl)

/-- The term of the sheaf complex in degree `n` is the sheafification of the corresponding
presheaf. -/
@[simp]
theorem singularCochainSheafComplex_X (n : ℕ) :
    (X.singularCochainSheafComplex R k M).X n =
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).obj
        ((X.singularCochainPresheafComplex R k M).X n) := (rfl)

/-- The differential of the sheaf complex is the sheafification of the presheaf differential. -/
theorem singularCochainSheafComplex_d (i j : ℕ) :
    (X.singularCochainSheafComplex R k M).d i j =
      eqToHom (X.singularCochainSheafComplex_X R k M i) ≫
        (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).map
          ((X.singularCochainPresheafComplex R k M).d i j) ≫
        eqToHom (X.singularCochainSheafComplex_X R k M j).symm := by
  -- mapHomologicalComplex computes the differential degreewise; the term equations
  -- are rfl, so both eqToHom transports reduce to identity morphisms.
  change (presheafToSheaf _ _).map _ =
    (𝟙 _) ≫ (presheafToSheaf _ _).map _ ≫ (𝟙 _)
  erw [Category.id_comp, Category.comp_id]

/-- The canonical map sending a cochain to the section of the sheaf represented by its germs. -/
def singularCochainSheafificationUnit :
    X.singularCochainPresheafComplex R k M ⟶
      ((sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (X.singularCochainSheafComplex R k M) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{w} k)).mapHomologicalComplex
    (ComplexShape.up ℕ)).unit.app _

/-- In each degree the canonical map is the usual sheafification unit. -/
theorem singularCochainSheafificationUnit_f (n : ℕ) :
    (X.singularCochainSheafificationUnit R k M).f n =
      toSheafify (Opens.grothendieckTopology X) ((X.singularCochainPresheafComplex R k M).X n) ≫
        eqToHom (by
          rw [Functor.mapHomologicalComplex_obj_X, singularCochainSheafComplex_X]
          rfl) := by
  rw [singularCochainSheafificationUnit, Adjunction.mapHomologicalComplex_unit_app_f]
  rw [sheafificationAdjunction_unit_app]
  -- The sheaf complex and both mapHomologicalComplex object projections reduce
  -- degreewise, making the displayed eqToHom transport an identity.
  change toSheafify _ ((X.singularCochainPresheafComplex R k M).X n) =
    toSheafify _ ((X.singularCochainPresheafComplex R k M).X n) ≫ 𝟙 _
  erw [Category.comp_id]

local instance : Limits.HasZeroObject (X.Sheaf (ModuleCat.{w} k)) :=
  Functor.hasZeroObject_of_additive
    (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k))

/-- The constant coefficient sheaf, concentrated in degree zero, augments the singular
cochain sheaf complex. This map does not require local contractibility or exactness. -/
def constantToSingularCochainSheafComplex :
    (CochainComplex.single₀ (X.Sheaf (ModuleCat.{w} k))).obj
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).obj
          (ModuleCat.of k (R ⟶ M))) ⟶
      X.singularCochainSheafComplex R k M :=
  (HomologicalComplex.singleMapHomologicalComplex
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)) (.up ℕ) 0).inv.app _ ≫
    ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).mapHomologicalComplex
      (.up ℕ)).map (X.constantToSingularCochainPresheafComplex R k M)

/-- In degree zero, the constant-sheaf augmentation is the sheafification of the constant
singular-cochain map. -/
@[simp]
theorem constantToSingularCochainSheafComplex_f_zero :
    (X.constantToSingularCochainSheafComplex R k M).f 0 =
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).map
        (X.singularCochainPresheafAugmentation R k M) ≫
        eqToHom (X.singularCochainSheafComplex_X R k M 0).symm := by
  -- The degreewise sheafification equation is rfl, so its eqToHom transport is the identity.
  change _ = (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).map
    (X.singularCochainPresheafAugmentation R k M) ≫ 𝟙 _
  erw [Category.comp_id, constantToSingularCochainSheafComplex,
    CochainComplex.singleMapHomologicalComplex_inv_app_comp_map_f_zero,
    constantToSingularCochainPresheafComplex_f_zero]

/-- The degree-zero augmentation commutes with the presheaf sheafification units. -/
@[reassoc]
theorem constantToSingularCochainSheafComplex_f_zero_unit :
    toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of k (R ⟶ M))) ≫
        ((X.constantToSingularCochainSheafComplex R k M).f 0 ≫
          eqToHom (X.singularCochainSheafComplex_X R k M 0)).hom =
      X.singularCochainPresheafAugmentation R k M ≫
        toSheafify (Opens.grothendieckTopology X)
          ((X.singularCochainPresheafComplex R k M).X 0) := by
  rw [constantToSingularCochainSheafComplex_f_zero]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact (toSheafify_naturality (Opens.grothendieckTopology X)
    (X.singularCochainPresheafAugmentation R k M)).symm

end Sheafification

/-- A raw singular cochain on a smaller open extends to the larger open in each degree. -/
theorem singularCochainPresheafComplex_X_map_surjective {U V : Opens X} (i : U ⟶ V) (n : ℕ) :
    Function.Surjective (((X.singularCochainPresheafComplex R k M).X n).map i.op) := by
  let f := (Opens.toTopCat X).map i
  have : Mono f := (TopCat.mono_iff_injective f).2 (Set.inclusion_injective i.le)
  have := isSplitMono_singularChainComplexMap_f R f n
  intro g
  let eU := X.singularCochainPresheafSectionEquiv R k M U n
  let eV := X.singularCochainPresheafSectionEquiv R k M V n
  refine ⟨eV.symm (retraction ((SSet.chainComplexMap (TopCat.toSSet.map f) R).f n) ≫
    eU g), ?_⟩
  apply eU.injective
  rw [singularCochainPresheafComplex_X_map_apply]
  change (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n ≫
    eV (eV.symm _) = eU g
  rw [eV.apply_symm_apply, ← Category.assoc, IsSplitMono.id, Category.id_comp]

/-- Each presheaf of singular cochains is flasque. -/
instance singularCochainPresheafComplex_X_isFlasque (n : ℕ) :
    Presheaf.IsFlasque ((X.singularCochainPresheafComplex R k M).X n) where
  epi i := (ModuleCat.epi_iff_surjective _).2
    (X.singularCochainPresheafComplex_X_map_surjective R k M i.unop n)

end Preadditive

section Abelian

variable [Abelian C] [Linear k C] (M : C)

/-- Evaluation on an open set gives its canonical singular cochain complex. -/
@[simp]
theorem singularCochainPresheafComplex_evaluation_obj (U : Opens X) :
    (((evaluation (Opens X)ᵒᵖ (ModuleCat.{w} k)).obj (op U)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (X.singularCochainPresheafComplex R k M) =
      ((Opens.toTopCat X).obj U).singularCochainComplex R k M := by rfl

/-- Degreewise sections are the terms of the canonical singular cochain complex. -/
@[simp]
theorem singularCochainPresheafComplex_X_obj_eq_singularCochainComplex_X (U : Opens X) (n : ℕ) :
    ((X.singularCochainPresheafComplex R k M).X n).obj (op U) =
      (((Opens.toTopCat X).obj U).singularCochainComplex R k M).X n := by rfl

/-- Restrictions are the components of the canonical singular cochain map. -/
theorem singularCochainPresheafComplex_X_map {U V : Opens X} (i : U ⟶ V) (n : ℕ) :
    ((X.singularCochainPresheafComplex R k M).X n).map i.op =
      eqToHom (X.singularCochainPresheafComplex_X_obj_eq_singularCochainComplex_X R k M V n) ≫
      (singularCochainComplexMap (R := R) (k := k) (M := M)
        ((Opens.toTopCat X).map i)).f n ≫
      eqToHom
        (X.singularCochainPresheafComplex_X_obj_eq_singularCochainComplex_X R k M U n).symm := by
  rfl

/-- Restriction commutes with the comparison to the canonical singular cochain complex. -/
@[reassoc]
theorem singularCochainPresheafComplex_asFunctor_map {U V : Opens X} (i : U ⟶ V) :
    (X.singularCochainPresheafComplex R k M).asFunctor.map i.op ≫
        eqToHom (X.singularCochainPresheafComplex_evaluation_obj R k M U) =
      eqToHom (X.singularCochainPresheafComplex_evaluation_obj R k M V) ≫
        singularCochainComplexMap ((Opens.toTopCat X).map i) := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, HomologicalComplex.asFunctor_map_f]
  -- Normalize the degree objects of asFunctor to the corresponding presheaf evaluations.
  change _ ≫ (eqToHom (X.singularCochainPresheafComplex_evaluation_obj R k M U)).f n =
    (eqToHom (X.singularCochainPresheafComplex_evaluation_obj R k M V)).f n ≫ _
  rw [HomologicalComplex.eqToHom_f, HomologicalComplex.eqToHom_f,
    singularCochainPresheafComplex_X_map]
  simp

/-- The differential on sections is the canonical singular coboundary. -/
theorem singularCochainPresheafComplex_d_app (U : Opens X) (i j : ℕ) :
    ((X.singularCochainPresheafComplex R k M).d i j).app (op U) =
      eqToHom (X.singularCochainPresheafComplex_X_obj_eq_singularCochainComplex_X R k M U i) ≫
        (((Opens.toTopCat X).obj U).singularCochainComplex R k M).d i j ≫
        eqToHom
          (X.singularCochainPresheafComplex_X_obj_eq_singularCochainComplex_X R k M U j).symm := by
  rfl

end Abelian

end TopCat


namespace TopCat

open scoped Simplicial

variable {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  (X : TopCat.{u}) (R : C) (k : Type r) [Ring k] [Linear k C] (M : C)

section Descent

/-- A compatible family of singular cochains on any presieve extends to a cochain on the
ambient open. The extension need not be unique: simplices whose image is not contained in
any member of the presieve can receive arbitrary components. -/
theorem singularCochainPresheafComplex_X_exists_extension {U : Opens X}
    (S : Presieve U) (n : ℕ)
    (x : S.FamilyOfElements (((X.singularCochainPresheafComplex R k M).X n) ⋙ forget _))
    (hx : x.Compatible) : ∃ φ, x.IsAmalgamation φ := by
  classical
  let f : (Σ I : (Σ Y : Opens X, {f : Y ⟶ U // S f}),
      (toSSet.obj ((Opens.toTopCat X).obj I.1)) _⦋n⦌) →
      (toSSet.obj ((Opens.toTopCat X).obj U)) _⦋n⦌ := fun a ↦
    (toSSet.map ((Opens.toTopCat X).map a.1.2.val)).app _ a.2
  let g : (Σ I : (Σ Y : Opens X, {f : Y ⟶ U // S f}),
      (toSSet.obj ((Opens.toTopCat X).obj I.1)) _⦋n⦌) → (R ⟶ M) := fun a ↦
    TauCeti.cochainComponentsLinearEquiv k (toSSet.obj ((Opens.toTopCat X).obj a.1.1)) R M n
      (X.singularCochainPresheafSectionEquiv R k M a.1.1 n (x a.1.2.val a.1.2.property)) a.2
  have hg : g.FactorsThrough f := by
    intro a b hab
    obtain ⟨t, hta, htb⟩ := exists_singularSimplex_inf_of_eq a.1.2.val b.1.2.val n a.2 b.2 hab
    have hrel :
        ((X.singularCochainPresheafComplex R k M).X n).map
            (homOfLE inf_le_left).op (x a.1.2.val a.1.2.property) =
          ((X.singularCochainPresheafComplex R k M).X n).map
            (homOfLE inf_le_right).op (x b.1.2.val b.1.2.property) :=
      hx (homOfLE inf_le_left) (homOfLE inf_le_right) a.1.2.property b.1.2.property
        (Subsingleton.elim _ _)
    have hx := congrArg
      (fun φ ↦ TauCeti.cochainComponentsLinearEquiv k
        (toSSet.obj ((Opens.toTopCat X).obj (a.1.1 ⊓ b.1.1))) R M n
          (X.singularCochainPresheafSectionEquiv R k M _ n φ) t) hrel
    dsimp only [g]
    simpa only [singularCochainPresheafComplex_X_map_apply,
      TauCeti.cochainComponentsLinearEquiv_apply, SSet.ι_chainComplexMap_f_assoc,
      hta, htb] using hx
  obtain ⟨v, hv⟩ := (Function.factorsThrough_iff g).mp hg
  let φ := (X.singularCochainPresheafSectionEquiv R k M U n).symm
    ((TauCeti.cochainComponentsLinearEquiv k (toSSet.obj ((Opens.toTopCat X).obj U)) R M n).symm v)
  refine ⟨φ, fun Y i hi ↦ ?_⟩
  let I : (Σ Y : Opens X, {f : Y ⟶ U // S f}) := ⟨Y, i, hi⟩
  -- Forgetting modules sends each restriction morphism to its underlying function.
  change ((X.singularCochainPresheafComplex R k M).X n).map i.op φ = x i hi
  apply (X.singularCochainPresheafSectionEquiv R k M Y n).injective
  apply (TauCeti.cochainComponentsLinearEquiv k
    (toSSet.obj ((Opens.toTopCat X).obj Y)) R M n).injective
  funext σ
  dsimp only [φ]
  rw [singularCochainPresheafComplex_X_map_apply,
    TauCeti.cochainComponentsLinearEquiv_apply, LinearEquiv.apply_symm_apply,
    SSet.ι_chainComplexMap_f_assoc,
    TauCeti.ιChainComplex_cochainComponentsLinearEquiv_symm_apply]
  have h := (congrFun hv ⟨I, σ⟩).symm
  dsimp only [g, f, Function.comp_apply] at h
  simpa only [TauCeti.cochainComponentsLinearEquiv_apply] using h

private theorem singularCochainPresheafComplex_X_meq_exists_extension {U : Opens X}
    (S : (Opens.grothendieckTopology X).Cover U) (n : ℕ)
    (x : Meq ((X.singularCochainPresheafComplex R k M).X n) S) :
    ∃ φ : ((X.singularCochainPresheafComplex R k M).X n).obj (op U),
      ∀ I : S.Arrow, ((X.singularCochainPresheafComplex R k M).X n).map I.f.op φ = x I := by
  let family : ((S : Sieve U) : Presieve U).FamilyOfElements
      (((X.singularCochainPresheafComplex R k M).X n) ⋙ forget _) :=
    fun Y f hf ↦ x ⟨Y, f, hf⟩
  have hfamily : family.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ h
    -- Expand the local family and the forgetful composite to module restriction maps.
    change ((X.singularCochainPresheafComplex R k M).X n).map g₁.op (x ⟨Y₁, f₁, h₁⟩) =
      ((X.singularCochainPresheafComplex R k M).X n).map g₂.op (x ⟨Y₂, f₂, h₂⟩)
    let rel : S.Relation := GrothendieckTopology.Cover.Relation.mk'
      (fst := ⟨Y₁, f₁, h₁⟩) (snd := ⟨Y₂, f₂, h₂⟩) ⟨Z, g₁, g₂, h⟩
    exact x.condition rel
  obtain ⟨φ, hφ⟩ := X.singularCochainPresheafComplex_X_exists_extension R k M
    ((S : Sieve U) : Presieve U) n family hfamily
  exact ⟨φ, fun I ↦ hφ I.f I.hf⟩


section Plus

variable [UnivLE.{u, w}]

attribute [local instance] ModuleCat.hasLimitsOfSize

/-- Every section of the first plus construction has one raw singular cochain representative
on the whole open set. -/
theorem singularCochainPresheafComplex_X_toPlus_surjective (U : Opens X) (n : ℕ) :
    Function.Surjective
      (((Opens.grothendieckTopology X).toPlus
        ((X.singularCochainPresheafComplex R k M).X n)).app (op U)) := by
  have : CategoryTheory.Limits.PreservesFilteredColimitsOfSize.{u, u}
      (forget (ModuleCat.{w} k)) :=
    CategoryTheory.Limits.preservesFilteredColimitsOfSize_of_univLE.{w, w} _
  have (V : Opens X) : CategoryTheory.Limits.PreservesColimitsOfShape
      ((Opens.grothendieckTopology X).Cover V)ᵒᵖ (forget (ModuleCat.{w} k)) :=
    CategoryTheory.Limits.PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  intro y
  obtain ⟨S, x, rfl⟩ := GrothendieckTopology.Plus.exists_rep y
  obtain ⟨φ, hφ⟩ := X.singularCochainPresheafComplex_X_meq_exists_extension R k M S n x
  refine ⟨φ, ?_⟩
  rw [GrothendieckTopology.Plus.toPlus_mk S φ]
  congr 1
  apply Meq.ext
  intro I
  rw [Meq.mk_apply]
  exact hφ I

/-- Every first-plus singular-cochain presheaf is flasque. This is a statement about the
separated presheaf and does not assert flasqueness after sheafification. -/
instance singularCochainPresheafComplex_X_plus_isFlasque (n : ℕ) :
    Presheaf.IsFlasque ((Opens.grothendieckTopology X).plusObj
      ((X.singularCochainPresheafComplex R k M).X n)) where
  epi {U V} i := by
    have : Epi (((Opens.grothendieckTopology X).toPlus
        ((X.singularCochainPresheafComplex R k M).X n)).app V) :=
      (ModuleCat.epi_iff_surjective _).2
        (X.singularCochainPresheafComplex_X_toPlus_surjective R k M V.unop n)
    exact CategoryTheory.epi_of_epi_fac
      (((Opens.grothendieckTopology X).toPlus
        ((X.singularCochainPresheafComplex R k M).X n)).naturality i).symm

end Plus

end Descent

/-- Raw degree-zero singular cochains are arbitrary functions on points. The universe lift
allows the space and the coefficient morphisms to have independent universes. -/
noncomputable def singularCochainPresheafZeroIsoFunctions :
    (X.singularCochainPresheafComplex R k M).X 0 ⋙ forget (ModuleCat.{w} k) ⋙
        CategoryTheory.uliftFunctor.{u} ≅ presheafToType X (R ⟶ M) :=
  NatIso.ofComponents (fun U ↦
    (Equiv.ulift.trans
      ((X.singularCochainPresheafSectionEquiv R k M U.unop 0).toEquiv.trans
        ((TauCeti.cochainComponentsLinearEquiv k
          (toSSet.obj ((Opens.toTopCat X).obj U.unop)) R M 0).toEquiv.trans
            ((toSSetObj₀Equiv (X := (Opens.toTopCat X).obj U.unop)).arrowCongr
              (Equiv.refl (R ⟶ M)))))).toIso)
    (fun {U V} i ↦ by
      apply ConcreteCategory.hom_ext
      intro z
      funext x
      -- Unpack the equivalence composition, keeping native component coordinates folded.
      change (TauCeti.cochainComponentsLinearEquiv k
        (toSSet.obj ((Opens.toTopCat X).obj V.unop)) R M 0
          ((X.singularCochainPresheafSectionEquiv R k M V.unop 0)
            (((X.singularCochainPresheafComplex R k M).X 0).map i z.down)))
              (toSSetObj₀Equiv.symm x) =
        (TauCeti.cochainComponentsLinearEquiv k
          (toSSet.obj ((Opens.toTopCat X).obj U.unop)) R M 0
            ((X.singularCochainPresheafSectionEquiv R k M U.unop 0) z.down))
              (toSSetObj₀Equiv.symm (i.unop x))
      rw [TauCeti.cochainComponentsLinearEquiv_apply,
        TauCeti.cochainComponentsLinearEquiv_apply]
      rw [← Quiver.Hom.op_unop i, singularCochainPresheafComplex_X_map_apply]
      rw [← Category.assoc, SSet.ι_chainComplexMap_f]
      exact congrArg
        (fun σ ↦ (toSSet.obj ((Opens.toTopCat X).obj U.unop)).ιChainComplex σ ≫
          (X.singularCochainPresheafSectionEquiv R k M U.unop 0) z.down)
        (TauCeti.TopCat.toSSet_map_app_toSSetObj₀Equiv_symm
          ((Opens.toTopCat X).map i.unop) x))


/-- The function corresponding to a zero-cochain evaluates its component at the point. -/
@[simp]
theorem singularCochainPresheafZeroIsoFunctions_hom_app_apply (U : Opens X)
    (z : ULift.{u} (((X.singularCochainPresheafComplex R k M).X 0).obj (op U))) (x : U) :
    dsimp% only [Functor.comp_obj, CategoryTheory.uliftFunctor_obj, presheafToType_obj]
    (X.singularCochainPresheafZeroIsoFunctions R k M).hom.app (op U) z x =
      (toSSet.obj ((Opens.toTopCat X).obj U)).ιChainComplex (toSSetObj₀Equiv.symm x) ≫
        (X.singularCochainPresheafSectionEquiv R k M U 0) z.down := by
  exact TauCeti.cochainComponentsLinearEquiv_apply _ _ _ _ _ _ _

/-- The inverse comparison constructs the cochain with the prescribed point components. -/
@[simp]
theorem singularCochainPresheafZeroIsoFunctions_inv_app_apply (U : Opens X)
    (f : U → (R ⟶ M)) :
    dsimp% only [Functor.comp_obj, CategoryTheory.uliftFunctor_obj, presheafToType_obj]
    (X.singularCochainPresheafSectionEquiv R k M U 0)
        (((X.singularCochainPresheafZeroIsoFunctions R k M).inv.app (op U) f).down) =
      (TauCeti.cochainComponentsLinearEquiv k
        (toSSet.obj ((Opens.toTopCat X).obj U)) R M 0).symm
          (fun σ ↦ f (toSSetObj₀Equiv σ)) := by
  exact (X.singularCochainPresheafSectionEquiv R k M U 0).apply_symm_apply _

/-- Raw singular zero-cochains already form a sheaf on every topological space. -/
theorem singularCochainPresheafComplex_X_zero_isSheaf :
    Presheaf.IsSheaf ((X.singularCochainPresheafComplex R k M).X 0) := by
  -- Reflect limits through abelian groups at the site universe, independently of w.
  let : Limits.ReflectsLimitsOfSize.{u, u}
      (forget₂ (ModuleCat.{w} k) AddCommGrpCat.{w}) :=
    ModuleCat.forget₂AddCommGroup_reflectsLimitOfSize
  let : Limits.ReflectsLimitsOfSize.{u, u} (forget (ModuleCat.{w} k)) :=
    inferInstanceAs (Limits.ReflectsLimitsOfSize.{u, u}
      (forget₂ (ModuleCat.{w} k) AddCommGrpCat.{w} ⋙ forget AddCommGrpCat.{w}))
  apply CategoryTheory.Presheaf.isSheaf_of_isSheaf_comp (Opens.grothendieckTopology X)
    _ (forget (ModuleCat.{w} k))
  apply CategoryTheory.Presheaf.isSheaf_of_isSheaf_comp (Opens.grothendieckTopology X)
    _ (CategoryTheory.uliftFunctor.{u})
  exact (Presheaf.isSheaf_iso_iff (X.singularCochainPresheafZeroIsoFunctions R k M)).2
    (Presheaf.toType_isSheaf X (R ⟶ M))

variable [HasWeakSheafify (Opens.grothendieckTopology X) (ModuleCat.{w} k)]

/-- The degree-zero singular-cochain sheaf is flasque on every space. -/
instance singularCochainSheafComplex_X_zero_isFlasque :
    Sheaf.IsFlasque ((X.singularCochainSheafComplex R k M).X 0) := by
  let P := (X.singularCochainPresheafComplex R k M).X 0
  -- This is the underlying presheaf of the degree-zero sheaf-complex term.
  have h : Presheaf.IsFlasque (CategoryTheory.sheafify (Opens.grothendieckTopology X) P) :=
    Presheaf.IsFlasque.of_iso (CategoryTheory.isoSheafify _
      (X.singularCochainPresheafComplex_X_zero_isSheaf R k M))
  exact h

end TopCat

@[expose] section relativeComparison

open CategoryTheory Category Limits Opposite TopologicalSpace HomologicalComplex
open CochainComplex CochainComplex.mappingCocone

namespace CochainComplex.mappingCocone

variable {A : Type*} [Category* A] [Abelian A]

/-- A square with quasi-isomorphisms on its vertical sides induces a quasi-isomorphism of
mapping cocones. Transposing the double cone expresses its acyclicity in terms of the two
acyclic cones on the vertical maps. -/
lemma quasiIso_map_of_quasiIso {K L K' L' : CochainComplex A ℤ}
    (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (w : f ≫ b = a ≫ g) (ha : QuasiIso a) (hb : QuasiIso b) :
    QuasiIso (map f g a b w) := by
  refine (quasiIso_shift_iff (mappingCone.map f g a b w) (-1)).2 ?_
  rw [quasiIso_iff_acyclic_mappingCone,
    ← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  let Q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let D := HomotopyCategory.subcategoryAcyclic A
  have ha' : D (Q.obj (mappingCone a)) :=
    (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).2
      ((quasiIso_iff_acyclic_mappingCone a).1 ha)
  have hb' : D (Q.obj (mappingCone b)) :=
    (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).2
      ((quasiIso_iff_acyclic_mappingCone b).1 hb)
  have h := D.ext_of_isTriangulatedClosed₃ _
    (HomotopyCategory.mappingCone_triangleh_distinguished (mappingCone.map a b f g w.symm))
    ha' hb'
  exact D.prop_of_iso (Q.mapIso (mappingCone.transposeIso f g a b w)).symm h

/-- The connecting morphism of the cocone triangle is natural in the square. -/
@[reassoc]
lemma triangle_mor₃_naturality {K L K' L' : CochainComplex A ℤ}
    (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (w : f ≫ b = a ≫ g) :
    (triangle f).mor₃ ≫ (map f g a b w)⟦(1 : ℤ)⟧' = b ≫ (triangle g).mor₃ := by
  ext n : 1
  rw [comp_f, comp_f, ← cancel_mono
    (((mappingCocone g).shiftFunctorObjXIso 1 n (n + 1) rfl).hom)]
  rw [assoc, assoc, shiftFunctor_map_f', triangle_mor₃_f_shiftFunctorObjXIso_hom g n (n + 1) rfl]
  have h := HomComplex.Cochain.congr_v (inr_comp_ofHom_map f g a b w) n (n + 1) rfl
  simp only [HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.zero_cochain_comp_v,
    HomComplex.Cochain.ofHom_v] at h
  have hf := triangle_mor₃_f_shiftFunctorObjXIso_hom f n (n + 1) rfl
  simp only [shiftFunctorObjXIso, XIsoOfEq, eqToIso_refl, Iso.refl_hom] at hf ⊢
  refine (congrArg ((triangle f).mor₃.f n ≫ ·) (comp_id _)).trans ?_
  have hf' := hf.symm.trans (comp_id _)
  exact (congrArg (· ≫ (map f g a b w).f (n + 1)) hf'.symm).trans h

end CochainComplex.mappingCocone

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (P : TopPair.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The short exact sequence of singular cochains of a pair, extended by zero to integer degrees. -/
abbrev singularCochainSequenceInt : ShortComplex (CochainComplex (ModuleCat.{v} k) ℤ) :=
  (P.singularCochainComplexShortComplex R k M).map
    (ComplexShape.embeddingUpNat.extendFunctor _)

lemma shortExact_singularCochainSequenceInt :
    (P.singularCochainSequenceInt R k M).ShortExact :=
  (P.shortExact_singularCochainComplexShortComplex R k M).extend _

/-- The inclusion of relative cochains into the mapping cocone of restriction. -/
def singularCochainToCocone :
    (P.singularCochainSequenceInt R k M).X₁ ⟶
      mappingCocone (P.singularCochainSequenceInt R k M).g :=
  lift _ (P.singularCochainSequenceInt R k M).f 0 (by
    rw [(P.singularCochainSequenceInt R k M).zero]
    simp)

lemma quasiIso_singularCochainToCocone :
    QuasiIso (P.singularCochainToCocone R k M) :=
  quasiIso_lift_of_shortExact (P.shortExact_singularCochainSequenceInt R k M)

@[reassoc]
lemma singularCochainToCocone_fst :
    P.singularCochainToCocone R k M ≫ mappingCocone.fst (P.singularCochainSequenceInt R k M).g =
      (P.singularCochainSequenceInt R k M).f :=
  lift_fst _ _ _ _

/-- The comparison with the mapping cocone carries the boundary of the pair to the
connecting map of the cocone triangle. -/
@[reassoc]
lemma singularCochainToCocone_δ (n m : ℤ) (h : n + 1 = m) :
    (P.shortExact_singularCochainSequenceInt R k M).δ n m h ≫
        homologyMap (P.singularCochainToCocone R k M) m =
      (homologyFunctor (ModuleCat.{v} k) (ComplexShape.up ℤ) 0).shiftMap
        (triangle (P.singularCochainSequenceInt R k M).g).mor₃ n m (by omega) :=
  δ_comp_homologyMap_lift (P.shortExact_singularCochainSequenceInt R k M) n m h

variable {P} {Q : TopPair.{w}}

/-- A map of pairs induces a map of their integer-graded cochain sequences. -/
def singularCochainSequenceIntMap (f : P ⟶ Q) :
    Q.singularCochainSequenceInt R k M ⟶ P.singularCochainSequenceInt R k M :=
  (ComplexShape.embeddingUpNat.extendFunctor _).mapShortComplex.map
    (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f)

/-- The cocone comparison is natural in maps of pairs. -/
@[reassoc]
lemma singularCochainToCocone_naturality (f : P ⟶ Q) :
    Q.singularCochainToCocone R k M ≫
        mappingCocone.map (Q.singularCochainSequenceInt R k M).g
          (P.singularCochainSequenceInt R k M).g (singularCochainSequenceIntMap R k M f).τ₂
          (singularCochainSequenceIntMap R k M f).τ₃
          (singularCochainSequenceIntMap R k M f).comm₂₃.symm =
      (singularCochainSequenceIntMap R k M f).τ₁ ≫ P.singularCochainToCocone R k M := by
  let a := singularCochainSequenceIntMap R k M f
  exact lift_comp_map (Q.singularCochainSequenceInt R k M).g
    (P.singularCochainSequenceInt R k M).g a.τ₂ a.τ₃ a.comm₂₃.symm
    (Q.singularCochainSequenceInt R k M).f (P.singularCochainSequenceInt R k M).f
    a.τ₁ a.comm₁₂.symm 0 0 (by simp) _ _

/-- In nonnegative degrees the comparison identifies the original singular cohomology
of the pair with the cohomology of the mapping cocone. -/
def singularCohomologyIsoCocone (n : ℕ) :
    P.singularCohomology R k M n ≅
      (mappingCocone (P.singularCochainSequenceInt R k M).g).homology (n : ℤ) := by
  have := P.quasiIso_singularCochainToCocone R k M
  exact ((P.singularCochainComplex R k M).extendHomologyIso
    ComplexShape.embeddingUpNat (show _ = (n : ℤ) from rfl)).symm ≪≫
      asIso (homologyMap (P.singularCochainToCocone R k M) (n : ℤ))

/-- The comparison carries the original singular connecting map to the cocone boundary. -/
@[reassoc]
lemma singularCohomologyIsoCocone_δ (n : ℕ) :
    P.singularCohomologyδ R k M n (n + 1) ≫ (P.singularCohomologyIsoCocone R k M (n + 1)).hom =
      ((P.snd.singularCochainComplex R k M).extendHomologyIso
        ComplexShape.embeddingUpNat (show _ = (n : ℤ) from rfl)).inv ≫
      (homologyFunctor (ModuleCat.{v} k) (ComplexShape.up ℤ) 0).shiftMap
        (triangle (P.singularCochainSequenceInt R k M).g).mor₃ n (n + 1) (by omega) := by
  let h := P.shortExact_singularCochainComplexShortComplex R k M
  have hd := h.extend_δ_comp_extendHomologyIso_hom ComplexShape.embeddingUpNat
    (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)
    (show _ = (n : ℤ) from rfl) (show _ = ((n + 1 : ℕ) : ℤ) from rfl) (by simp)
  rw [← P.singularCochainToCocone_δ R k M n (n + 1) rfl]
  simp only [singularCohomologyIsoCocone, Iso.trans_hom, Iso.symm_hom, asIso_hom, ← assoc]
  congr 1
  apply (cancel_epi ((P.snd.singularCochainComplex R k M).extendHomologyIso
    ComplexShape.embeddingUpNat (show _ = (n : ℤ) from rfl)).hom).1
  erw [Iso.hom_inv_id_assoc, ← assoc, ← hd, assoc, Iso.hom_inv_id, comp_id]
  rfl

end TopPair

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (X : TopCat.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
  [HasWeakSheafify (Opens.grothendieckTopology X) (ModuleCat.{v} k)]
  {U V : Opens X}

/-- The pair of spaces associated to an inclusion of opens. -/
abbrev openPair (i : U ⟶ V) : TopPair.{w} :=
  TopPair.of ((Opens.toTopCat X).map i)
    ((Opens.isOpenEmbedding V).isEmbedding.of_comp_iff.mp
      (Opens.isOpenEmbedding U).isEmbedding)

/-- The singular cochain sheaf, viewed as a complex of presheaves. -/
abbrev singularCochainSheafPresheaf : CochainComplex (X.Presheaf (ModuleCat.{v} k)) ℕ :=
  ((sheafToPresheaf (Opens.grothendieckTopology X) _).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (X.singularCochainSheafComplex R k M)

/-- On an open set the sheafification unit sends ordinary cochains to sections. -/
def singularCochainToSections (W : Opens X) :
    ((Opens.toTopCat X).obj W).singularCochainComplex R k M ⟶
      (X.singularCochainSheafPresheaf R k M).asFunctor.obj (op W) :=
  eqToHom (X.singularCochainPresheafComplex_evaluation_obj R k M W).symm ≫
    (complexOfFunctorsToFunctorToComplex.map (X.singularCochainSheafificationUnit R k M)).app
      (op W)

/-- Restriction of ordinary cochains agrees with restriction of their germs. -/
@[reassoc]
lemma singularCochainToSections_naturality (i : U ⟶ V) :
    singularCochainComplexMap ((Opens.toTopCat X).map i) ≫
        X.singularCochainToSections R k M U =
      X.singularCochainToSections R k M V ≫
        (X.singularCochainSheafPresheaf R k M).asFunctor.map i.op := by
  let a := complexOfFunctorsToFunctorToComplex.map (X.singularCochainSheafificationUnit R k M)
  let e := X.singularCochainPresheafComplex_evaluation_obj R k M
  have he : singularCochainComplexMap (R := R) (k := k) (M := M)
      ((Opens.toTopCat X).map i) ≫ eqToHom (e U).symm =
        eqToHom (e V).symm ≫ (X.singularCochainPresheafComplex R k M).asFunctor.map i.op := by
    apply (cancel_epi (eqToHom (e V))).1
    erw [← assoc, ← X.singularCochainPresheafComplex_asFunctor_map R k M i]
  unfold singularCochainToSections
  exact (assoc _ _ _).symm.trans
    ((congrArg (· ≫ a.app (op U)) he).trans
      ((assoc _ _ _).trans ((congrArg (eqToHom (e V).symm ≫ ·) (a.naturality i.op)).trans
        (assoc _ _ _).symm)))

/-- The restriction on sections of the singular cochain sheaf, in integer degrees. -/
abbrev singularSectionRestrictionInt (i : U ⟶ V) :=
  extendMap ((X.singularCochainSheafPresheaf R k M).asFunctor.map i.op)
    ComplexShape.embeddingUpNat

/-- The comparison on the two restriction maps in integer degrees. -/
lemma singularCochainToSections_naturality_int (i : U ⟶ V) :
    ((X.openPair i).singularCochainSequenceInt R k M).g ≫
        extendMap (X.singularCochainToSections R k M U) ComplexShape.embeddingUpNat =
      extendMap (X.singularCochainToSections R k M V) ComplexShape.embeddingUpNat ≫
        X.singularSectionRestrictionInt R k M i := by
  change extendMap (singularCochainComplexMap ((Opens.toTopCat X).map i)) _ ≫ _ = _
  rw [singularSectionRestrictionInt, ← extendMap_comp, ← extendMap_comp,
    singularCochainToSections_naturality]

/-- Relative cochains of two nested opens map to the mapping cocone of restriction on
sections of the singular cochain sheaf. -/
def relativeSingularCochainToSections (i : U ⟶ V) :
    ((X.openPair i).singularCochainSequenceInt R k M).X₁ ⟶
      mappingCocone (X.singularSectionRestrictionInt R k M i) :=
  (X.openPair i).singularCochainToCocone R k M ≫
    mappingCocone.map _ _ _ _ (X.singularCochainToSections_naturality_int R k M i)

/-- Forgetting the relative condition after comparison agrees with the ordinary sheafification
map on the ambient open. -/
@[reassoc]
lemma relativeSingularCochainToSections_fst (i : U ⟶ V) :
    X.relativeSingularCochainToSections R k M i ≫
        mappingCocone.fst (X.singularSectionRestrictionInt R k M i) =
      ((X.openPair i).singularCochainSequenceInt R k M).f ≫
        extendMap (X.singularCochainToSections R k M V) ComplexShape.embeddingUpNat := by
  rw [relativeSingularCochainToSections, assoc, map_fst, ← assoc,
    TopPair.singularCochainToCocone_fst]

/-- The connecting map on relative cohomology is carried to the boundary for restriction of
sheaf sections. -/
@[reassoc]
lemma relativeSingularCochainToSections_δ (i : U ⟶ V) (n m : ℤ) (h : n + 1 = m) :
    ((X.openPair i).shortExact_singularCochainSequenceInt R k M).δ n m h ≫
        homologyMap (X.relativeSingularCochainToSections R k M i) m =
      homologyMap (extendMap (X.singularCochainToSections R k M U)
        ComplexShape.embeddingUpNat) n ≫
          (homologyFunctor (ModuleCat.{v} k) (ComplexShape.up ℤ) 0).shiftMap
            (triangle (X.singularSectionRestrictionInt R k M i)).mor₃ n m (by omega) := by
  rw [relativeSingularCochainToSections, homologyMap_comp, ← assoc,
    TopPair.singularCochainToCocone_δ]
  let F := homologyFunctor (ModuleCat.{v} k) (ComplexShape.up ℤ) 0
  let w := X.singularCochainToSections_naturality_int R k M i
  have eq := triangle_mor₃_naturality _ _ _ _ w
  have e := congrArg (fun t => F.shiftMap t n m (by omega)) eq
  rw [Functor.shiftMap_comp, Functor.shiftMap_comp'] at e
  exact e

/-- If the two maps from cochains to sections are quasi-isomorphisms, so is the relative
comparison. -/
lemma quasiIso_relativeSingularCochainToSections (i : U ⟶ V)
    (hU : QuasiIso (X.singularCochainToSections R k M U))
    (hV : QuasiIso (X.singularCochainToSections R k M V)) :
    QuasiIso (X.relativeSingularCochainToSections R k M i) := by
  have := hU
  have := hV
  have := (X.openPair i).quasiIso_singularCochainToCocone R k M
  have := quasiIso_map_of_quasiIso _ _ _ _
    (X.singularCochainToSections_naturality_int R k M i) (by infer_instance) (by infer_instance)
  unfold relativeSingularCochainToSections
  infer_instance

/-- A commutative square of open inclusions gives a map of pairs. -/
abbrev openPairMap {U' V' : Opens X} (i : U ⟶ V) (j : U' ⟶ V')
    (a : V ⟶ V') (b : U ⟶ U') (h : i ≫ a = b ≫ j) : X.openPair i ⟶ X.openPair j :=
  TopPair.ofHom ((Opens.toTopCat X).map a) ((Opens.toTopCat X).map b) (by
    change (Opens.toTopCat X).map b ≫ (Opens.toTopCat X).map j =
      (Opens.toTopCat X).map i ≫ (Opens.toTopCat X).map a
    rw [← Functor.map_comp, ← Functor.map_comp, h])

/-- The restriction square on the sections of the singular cochain sheaf in integer degrees. -/
lemma singularSectionRestrictionInt_comm {U' V' : Opens X} (i : U ⟶ V) (j : U' ⟶ V')
    (a : V ⟶ V') (b : U ⟶ U') (h : i ≫ a = b ≫ j) :
    X.singularSectionRestrictionInt R k M j ≫ X.singularSectionRestrictionInt R k M b =
      X.singularSectionRestrictionInt R k M a ≫ X.singularSectionRestrictionInt R k M i := by
  simp only [singularSectionRestrictionInt, ← extendMap_comp, ← Functor.map_comp,
    ← op_comp, h]

/-- The comparison with sections is natural in squares of open inclusions. -/
@[reassoc]
lemma relativeSingularCochainToSections_naturality {U' V' : Opens X}
    (i : U ⟶ V) (j : U' ⟶ V') (a : V ⟶ V') (b : U ⟶ U') (h : i ≫ a = b ≫ j) :
    X.relativeSingularCochainToSections R k M j ≫
      mappingCocone.map _ _ (X.singularSectionRestrictionInt R k M a)
        (X.singularSectionRestrictionInt R k M b)
        (X.singularSectionRestrictionInt_comm R k M i j a b h) =
    (TopPair.singularCochainSequenceIntMap R k M (X.openPairMap i j a b h)).τ₁ ≫
      X.relativeSingularCochainToSections R k M i := by
  let d := TopPair.singularCochainSequenceIntMap R k M (X.openPairMap i j a b h)
  rw [relativeSingularCochainToSections, relativeSingularCochainToSections,
    assoc, ← assoc d.τ₁, ← TopPair.singularCochainToCocone_naturality, assoc]
  rw [← mappingCocone.map_comp, ← mappingCocone.map_comp]
  have ha : d.τ₂ ≫ extendMap (X.singularCochainToSections R k M V)
      ComplexShape.embeddingUpNat =
    extendMap (X.singularCochainToSections R k M V') ComplexShape.embeddingUpNat ≫
      X.singularSectionRestrictionInt R k M a := by
    rw [show d.τ₂ = _ from Functor.mapShortComplex_map_τ₂ _ _,
      TopPair.singularCochainComplexShortComplexMap_τ₂]
    change extendMap (singularCochainComplexMap (R := R) (k := k) (M := M)
      ((Opens.toTopCat X).map a)) _ ≫ _ = _
    rw [singularSectionRestrictionInt, ← extendMap_comp, ← extendMap_comp,
      singularCochainToSections_naturality]
  have hb : d.τ₃ ≫ extendMap (X.singularCochainToSections R k M U)
      ComplexShape.embeddingUpNat =
    extendMap (X.singularCochainToSections R k M U') ComplexShape.embeddingUpNat ≫
      X.singularSectionRestrictionInt R k M b := by
    rw [show d.τ₃ = _ from Functor.mapShortComplex_map_τ₃ _ _,
      TopPair.singularCochainComplexShortComplexMap_τ₃]
    change extendMap (singularCochainComplexMap (R := R) (k := k) (M := M)
      ((Opens.toTopCat X).map b)) _ ≫ _ = _
    rw [singularSectionRestrictionInt, ← extendMap_comp, ← extendMap_comp,
      singularCochainToSections_naturality]
  congr 2
  · exact ha.symm
  · exact hb.symm

end TopCat

end relativeComparison
