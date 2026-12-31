/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
public import Mathlib.Algebra.Homology.Embedding.Extend

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import TauCeti.AlgebraicTopology.Singular.Subspace
public import TauCeti.Algebra.Homology.Functor.AsFunctor
public import TauCeti.AlgebraicTopology.Cohomology.Basic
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
Changing cochain values commutes with the augmentations and with taking germs.
The constant presheaf maps to degree-zero cochains by the native constant-cochain construction;
this augmentation has zero coboundary. Sheafification induces a cochain map from the constant
sheaf in degree zero, compatible with the presheaf sheafification units. In degree zero, the
presheaf is the sheaf of arbitrary functions on points with values in the coefficient morphisms,
so its sheafification is flasque on every space. Compatible raw cochains on a covering sieve have
a global extension, and every first-plus cochain has a raw representative on the whole open set.
Hence the first-plus presheaves are flasque. These constructions do not assert higher exactness or
higher-degree flasqueness of the sheafification on arbitrary spaces.

For nested opens, the relative comparison uses the mapping cocone of restriction on sections.
It is natural in squares of inclusions and respects the connecting maps.

## References

The presheaf complex, its constant-coefficient augmentation, sheafification and surjectivity
of restrictions and first-plus descent are adapted from Paul-Lez/HodgeConjecture:

* [Cochain.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Singular/Sheaf/Cochain.lean)
* [Degree-zero descent](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainDescent.lean)
* [CochainFlasque.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainFlasque.lean)
* The relative comparison is adapted from the Formal Conjectures authors' work in
  [RelativeCochainConeNaturality](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/RelativeCochainConeNaturality.lean)
  and [GlobalRestriction](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/GlobalRestriction.lean).
* [SingularSheafComparison.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cohomology/SingularSheafComparison.lean)
  provides context for the coefficient naturality of the comparison of augmented resolutions.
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


section Coefficients

variable {M N P : C}

/-- Postcomposition by a coefficient morphism on the singular cochain presheaf complex. -/
def singularCochainPresheafValueMap (g : M ⟶ N) :
    X.singularCochainPresheafComplex R k M ⟶ X.singularCochainPresheafComplex R k N :=
  Functor.asHomologicalComplexMap <|
    Functor.whiskerLeft
      ((Opens.toTopCat X).op ⋙ ((AlgebraicTopology.singularChainComplexFunctor C).obj R).op) <|
      Functor.whiskerRight
        (NatTrans.op (((linearYoneda k C).map g).rightOp.mapHomologicalComplex (.down ℕ)))
        (HomologicalComplex.unopFunctor _ _)

/-- On sections, the coefficient map postcomposes with the given morphism. -/
@[simp]
theorem singularCochainPresheafValueMap_f_app_apply (g : M ⟶ N) (U : Opens X) (n : ℕ)
    (a : ((X.singularCochainPresheafComplex R k M).X n).obj (op U)) :
    X.singularCochainPresheafSectionEquiv R k N U n
        (((X.singularCochainPresheafValueMap R k g).f n).app (op U) a) =
      X.singularCochainPresheafSectionEquiv R k M U n a ≫ g := by
  rfl

@[simp]
theorem singularCochainPresheafValueMap_id (M : C) :
    X.singularCochainPresheafValueMap R k (𝟙 M) = 𝟙 _ := by
  -- Whiskering identities gives the identity on the displayed functor, whose
  -- associated map of complexes is definitionally the identity in every degree.
  simp [singularCochainPresheafValueMap, singularCochainPresheafComplex,
    TauCeti.ChainComplex.linearYonedaFunctor]
  rfl

@[reassoc]
theorem singularCochainPresheafValueMap_comp (g : M ⟶ N) (h : N ⟶ P) :
    X.singularCochainPresheafValueMap R k (g ≫ h) =
      X.singularCochainPresheafValueMap R k g ≫ X.singularCochainPresheafValueMap R k h := by
  simp [singularCochainPresheafValueMap, singularCochainPresheafComplex,
    TauCeti.ChainComplex.linearYonedaFunctor]

/-- Changing the value of a constant cochain commutes with the presheaf augmentation. -/
@[reassoc]
theorem singularCochainPresheafAugmentation_naturality (g : M ⟶ N) :
    (Functor.const (Opens X)ᵒᵖ).map (((linearYoneda k C).map g).app (op R)) ≫
        X.singularCochainPresheafAugmentation R k N =
      X.singularCochainPresheafAugmentation R k M ≫
        (X.singularCochainPresheafValueMap R k g).f 0 := by
  ext U a
  apply (X.singularCochainPresheafSectionEquiv R k N U.unop 0).injective
  rw [NatTrans.comp_app, NatTrans.comp_app, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]
  rw [singularCochainPresheafValueMap_f_app_apply,
    singularCochainPresheafAugmentation_app_apply, singularCochainPresheafAugmentation_app_apply,
    SSet.constCochain_comp]
  -- The constant functor evaluates this coefficient morphism at every open as postcomposition.
  rfl

/-- The constant presheaf augmentation is natural in the coefficient object. -/
@[reassoc]
theorem constantToSingularCochainPresheafComplex_naturality (g : M ⟶ N) :
    (CochainComplex.single₀ (X.Presheaf (ModuleCat.{w} k))).map
        ((Functor.const (Opens X)ᵒᵖ).map (((linearYoneda k C).map g).app (op R))) ≫
        X.constantToSingularCochainPresheafComplex R k N =
      X.constantToSingularCochainPresheafComplex R k M ≫
        X.singularCochainPresheafValueMap R k g := by
  apply HomologicalComplex.from_single_hom_ext
  simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    constantToSingularCochainPresheafComplex_f_zero] using
    X.singularCochainPresheafAugmentation_naturality R k g

end Coefficients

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

section Coefficients

variable {M N P : C}

/-- The coefficient map on singular cochain sheaves is the sheafification of postcomposition. -/
def singularCochainSheafValueMap (g : M ⟶ N) :
    X.singularCochainSheafComplex R k M ⟶ X.singularCochainSheafComplex R k N :=
  ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).mapHomologicalComplex
    (.up ℕ)).map (X.singularCochainPresheafValueMap R k g)

/-- The degreewise coefficient map is the sheafification of the presheaf map. -/
theorem singularCochainSheafValueMap_f (g : M ⟶ N) (n : ℕ) :
    (X.singularCochainSheafValueMap R k g).f n =
      eqToHom (X.singularCochainSheafComplex_X R k M n) ≫
        (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).map
          ((X.singularCochainPresheafValueMap R k g).f n) ≫
        eqToHom (X.singularCochainSheafComplex_X R k N n).symm := by
  -- The degree objects are the sheafifications by definition, so both transports are identities.
  change (presheafToSheaf _ _).map _ = 𝟙 _ ≫ (presheafToSheaf _ _).map _ ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

@[simp]
theorem singularCochainSheafValueMap_id (M : C) :
    X.singularCochainSheafValueMap R k (𝟙 M) = 𝟙 _ := by
  rw [singularCochainSheafValueMap, singularCochainPresheafValueMap_id]
  exact CategoryTheory.Functor.map_id _ _

@[reassoc]
theorem singularCochainSheafValueMap_comp (g : M ⟶ N) (h : N ⟶ P) :
    X.singularCochainSheafValueMap R k (g ≫ h) =
      X.singularCochainSheafValueMap R k g ≫ X.singularCochainSheafValueMap R k h := by
  rw [singularCochainSheafValueMap, singularCochainPresheafValueMap_comp]
  exact CategoryTheory.Functor.map_comp _ _ _

/-- Taking germs commutes with changing cochain values. -/
@[reassoc]
theorem singularCochainSheafificationUnit_naturality (g : M ⟶ N) :
    X.singularCochainPresheafValueMap R k g ≫ X.singularCochainSheafificationUnit R k N =
      X.singularCochainSheafificationUnit R k M ≫
        ((sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).mapHomologicalComplex
          (.up ℕ)).map (X.singularCochainSheafValueMap R k g) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{w} k)).mapHomologicalComplex
    (.up ℕ)).unit.naturality _

/-- The constant-sheaf augmentation is natural in the cochain values. -/
@[reassoc]
theorem constantToSingularCochainSheafComplex_naturality (g : M ⟶ N) :
    (CochainComplex.single₀ (X.Sheaf (ModuleCat.{w} k))).map
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)).map
          (((linearYoneda k C).map g).app (op R))) ≫
        X.constantToSingularCochainSheafComplex R k N =
      X.constantToSingularCochainSheafComplex R k M ≫ X.singularCochainSheafValueMap R k g := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    constantToSingularCochainSheafComplex_f_zero, constantToSingularCochainSheafComplex_f_zero]
  let F := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{w} k)
  -- The degree-zero sheaf augmentation formula has identity transports since its
  -- terms are degreewise sheafifications. This exposes the presheaf square to map_comp.
  change F.map ((Functor.const (Opens X)ᵒᵖ).map (((linearYoneda k C).map g).app (op R))) ≫
    (F.map (X.singularCochainPresheafAugmentation R k N) ≫ 𝟙 _) =
    (F.map (X.singularCochainPresheafAugmentation R k M) ≫ 𝟙 _) ≫
      F.map ((X.singularCochainPresheafValueMap R k g).f 0)
  rw [Category.comp_id, Category.comp_id, ← F.map_comp, ← F.map_comp,
    singularCochainPresheafAugmentation_naturality]

end Coefficients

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

/-- On each open, the presheaf coefficient map agrees with postcomposition on ordinary
singular cochains. -/
@[reassoc]
theorem singularCochainPresheafValueMap_evaluation {N : C} (g : M ⟶ N) (U : Opens X) :
    (((evaluation (Opens X)ᵒᵖ (ModuleCat.{w} k)).obj (op U)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (X.singularCochainPresheafValueMap R k g) ≫
        eqToHom (X.singularCochainPresheafComplex_evaluation_obj R k N U) =
      eqToHom (X.singularCochainPresheafComplex_evaluation_obj R k M U) ≫
        ((toSSet.obj ((Opens.toTopCat X).obj U)).chainComplex R).linearYonedaObjMap k g := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f,
    Functor.mapHomologicalComplex_map_f]
  apply ConcreteCategory.hom_ext
  intro a
  let K := (toSSet.obj ((Opens.toTopCat X).obj U)).chainComplex R
  -- The evaluation and section equivalences have identity carriers. The cochain map
  -- formula uses these carriers as morphisms, so expose them to apply the two formulas.
  change X.singularCochainPresheafSectionEquiv R k N U n
    (((X.singularCochainPresheafValueMap R k g).f n).app (op U) a) =
      (K.linearYonedaObjMap k g).f n (X.singularCochainPresheafSectionEquiv R k M U n a)
  rw [ChainComplex.linearYonedaObjMap_f_hom_apply]
  exact X.singularCochainPresheafValueMap_f_app_apply R k g U n a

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

section relativeComparison

noncomputable section

open CategoryTheory Category CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex
open CochainComplex CochainComplex.mappingCocone

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
  (X : TopCat.{w}) (R : C) (k : Type r) [Ring k] (M : C)
  [HasWeakSheafify (Opens.grothendieckTopology X) (ModuleCat.{v} k)]
  {U V : Opens X}

section Preadditive

variable [Preadditive C] [Linear k C]

/-- The singular cochain sheaf complex viewed as a complex of presheaves. -/
abbrev singularCochainSheafComplexToPresheaf :
    CochainComplex (X.Presheaf (ModuleCat.{v} k)) ℕ :=
  ((sheafToPresheaf (Opens.grothendieckTopology X) _).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (X.singularCochainSheafComplex R k M)

/-- Restriction of sections of the singular cochain sheaf, extended to integer degrees. -/
abbrev singularCochainSheafRestrictionInt (i : U ⟶ V) :=
  extendMap ((X.singularCochainSheafComplexToPresheaf R k M).asFunctor.map i.op)
    ComplexShape.embeddingUpNat

/-- The integer-graded restriction maps on sections form a commutative square. -/
lemma singularCochainSheafRestrictionInt_comm {U' V' : Opens X} (i : U ⟶ V) (j : U' ⟶ V')
    (a : V ⟶ V') (b : U ⟶ U') (h : i ≫ a = b ≫ j) :
    X.singularCochainSheafRestrictionInt R k M j ≫ X.singularCochainSheafRestrictionInt R k M b =
      X.singularCochainSheafRestrictionInt R k M a ≫
        X.singularCochainSheafRestrictionInt R k M i := by
  simp only [singularCochainSheafRestrictionInt, ← extendMap_comp, ← Functor.map_comp,
    ← op_comp, h]

end Preadditive

section Abelian

variable [Abelian C] [Linear k C]

/-- On an open set the sheafification unit sends a cochain to its section of germs. -/
def singularCochainToSections (W : Opens X) :
    ((Opens.toTopCat X).obj W).singularCochainComplex R k M ⟶
      (X.singularCochainSheafComplexToPresheaf R k M).asFunctor.obj (op W) :=
  eqToHom (X.singularCochainPresheafComplex_evaluation_obj R k M W).symm ≫
    (complexOfFunctorsToFunctorToComplex.map (X.singularCochainSheafificationUnit R k M)).app
      (op W)

/-- In degree `n`, the map to sections is the sheafification unit after identifying the
canonical cochain module with the evaluation of the presheaf complex. -/
theorem singularCochainToSections_f (W : Opens X) (n : ℕ) :
    (X.singularCochainToSections R k M W).f n =
      eqToHom (congrArg (fun K : CochainComplex (ModuleCat.{v} k) ℕ => K.X n)
        (X.singularCochainPresheafComplex_evaluation_obj R k M W).symm) ≫
      ((X.singularCochainSheafificationUnit R k M).f n).app (op W) := by
  -- Evaluation of a map of complexes of presheaves acts degreewise.
  rfl

/-- Restricting ordinary cochains agrees with restricting their germs. -/
@[reassoc]
lemma singularCochainToSections_naturality (i : U ⟶ V) :
    singularCochainComplexMap ((Opens.toTopCat X).map i) ≫ X.singularCochainToSections R k M U =
      X.singularCochainToSections R k M V ≫
        (X.singularCochainSheafComplexToPresheaf R k M).asFunctor.map i.op := by
  let a := complexOfFunctorsToFunctorToComplex.map (X.singularCochainSheafificationUnit R k M)
  let e := X.singularCochainPresheafComplex_evaluation_obj R k M
  have evaluationSquare : singularCochainComplexMap (R := R) (k := k) (M := M)
      ((Opens.toTopCat X).map i) ≫ eqToHom (e U).symm =
        eqToHom (e V).symm ≫ (X.singularCochainPresheafComplex R k M).asFunctor.map i.op := by
    apply (cancel_epi (eqToHom (e V))).1
    -- The evaluation equality identifies the canonical cochain complex with evaluation of
    -- the presheaf complex. Their object projections agree by unfolding evaluation.
    erw [← assoc, ← X.singularCochainPresheafComplex_asFunctor_map R k M i]
  unfold singularCochainToSections
  exact (assoc _ _ _).symm.trans
    ((congrArg (· ≫ a.app (op U)) evaluationSquare).trans
      ((assoc _ _ _).trans ((congrArg (eqToHom (e V).symm ≫ ·) (a.naturality i.op)).trans
        (assoc _ _ _).symm)))

/-- The comparison with sections commutes with restriction after extension to integer degrees. -/
@[reassoc]
lemma singularCochainToSections_naturality_int (i : U ⟶ V) :
    extendMap (singularCochainComplexMap ((Opens.toTopCat X).map i)) ComplexShape.embeddingUpNat ≫
        extendMap (X.singularCochainToSections R k M U) ComplexShape.embeddingUpNat =
      extendMap (X.singularCochainToSections R k M V) ComplexShape.embeddingUpNat ≫
        X.singularCochainSheafRestrictionInt R k M i := by
  rw [singularCochainSheafRestrictionInt, ← extendMap_comp, ← extendMap_comp,
    singularCochainToSections_naturality]

/-- Relative cochains of two nested opens map to the mapping cocone of restriction on
sections of the singular cochain sheaf. -/
def relativeSingularCochainToSectionsMappingCocone (i : U ⟶ V) :
    ((TopPair.ofInclusion (X := X) (leOfHom i)).singularCochainComplexShortComplexInt R k M).X₁ ⟶
      mappingCocone (X.singularCochainSheafRestrictionInt R k M i) :=
  (TopPair.ofInclusion (X := X) (leOfHom i)).singularCochainToMappingCocone R k M ≫
    mappingCocone.map _ _ _ _ (X.singularCochainToSections_naturality_int R k M i)

/-- Projecting the relative comparison gives the comparison on ambient cochains. -/
@[reassoc (attr := simp)]
lemma relativeSingularCochainToSectionsMappingCocone_fst (i : U ⟶ V) :
    X.relativeSingularCochainToSectionsMappingCocone R k M i ≫
        mappingCocone.fst (X.singularCochainSheafRestrictionInt R k M i) =
      ((TopPair.ofInclusion (X := X) (leOfHom i)).singularCochainComplexShortComplexInt R k M).f ≫
        extendMap (X.singularCochainToSections R k M V) ComplexShape.embeddingUpNat := by
  erw [relativeSingularCochainToSectionsMappingCocone, assoc, map_fst, ← assoc,
    TopPair.singularCochainToMappingCocone_fst]

/-- The second projection of the relative comparison vanishes. -/
@[reassoc (attr := simp)]
lemma relativeSingularCochainToSectionsMappingCocone_f_snd_v (i : U ⟶ V)
    (p q : ℤ) (hpq : p + -1 = q) :
    (X.relativeSingularCochainToSectionsMappingCocone R k M i).f p ≫
      (mappingCocone.snd (X.singularCochainSheafRestrictionInt R k M i)).v p q hpq = 0 := by
  obtain rfl : q = p + -1 := hpq.symm
  erw [relativeSingularCochainToSectionsMappingCocone, HomologicalComplex.comp_f, Category.assoc,
    map_f_snd_v, ← Category.assoc, TopPair.singularCochainToMappingCocone_f_snd_v]
  simp

/-- The connecting map of the pair agrees with the boundary for restriction on sheaf sections. -/
@[reassoc]
lemma δ_comp_homologyMap_relativeSingularCochainToSectionsMappingCocone
    (i : U ⟶ V) (n m : ℤ) (h : n + 1 = m) :
    ((TopPair.ofInclusion (X := X) (leOfHom i)).shortExact_singularCochainComplexShortComplexInt
      R k M).δ n m h ≫
        homologyMap (X.relativeSingularCochainToSectionsMappingCocone R k M i) m =
      homologyMap (extendMap (X.singularCochainToSections R k M U)
        ComplexShape.embeddingUpNat) n ≫
          (homologyFunctor (ModuleCat.{v} k) (ComplexShape.up ℤ) 0).shiftMap
            (triangle (X.singularCochainSheafRestrictionInt R k M i)).mor₃ n m (by omega) := by
  rw [relativeSingularCochainToSectionsMappingCocone, homologyMap_comp, ← assoc,
    TopPair.δ_comp_homologyMap_singularCochainToMappingCocone]
  let F := homologyFunctor (ModuleCat.{v} k) (ComplexShape.up ℤ) 0
  let w := X.singularCochainToSections_naturality_int R k M i
  have eq := triangle_mor₃_naturality _ _ _ _ w
  have e := congrArg (fun t => F.shiftMap t n m (by omega)) eq
  rw [Functor.shiftMap_comp, Functor.shiftMap_comp'] at e
  -- The shift of the degree-zero homology functor evaluates to homology in the given degree.
  exact e

/-- The relative comparison is a quasi-isomorphism when both absolute comparisons are. -/
instance quasiIso_relativeSingularCochainToSectionsMappingCocone (i : U ⟶ V)
    [QuasiIso (X.singularCochainToSections R k M U)]
    [QuasiIso (X.singularCochainToSections R k M V)] :
    QuasiIso (X.relativeSingularCochainToSectionsMappingCocone R k M i) := by
  let P := TopPair.ofInclusion (X := X) (leOfHom i)
  let w := X.singularCochainToSections_naturality_int R k M i
  have : QuasiIso (mappingCocone.map (P.singularCochainComplexShortComplexInt R k M).g
      (X.singularCochainSheafRestrictionInt R k M i)
      (extendMap (X.singularCochainToSections R k M V) ComplexShape.embeddingUpNat)
      (extendMap (X.singularCochainToSections R k M U) ComplexShape.embeddingUpNat) w) :=
    CochainComplex.mappingCocone.quasiIso_map _ _ _ _ w
  exact quasiIso_comp (P.singularCochainToMappingCocone R k M) _

private lemma mappingCocone_map_square
    {A : Type*} [Category* A] [Preadditive A] [HasBinaryBiproducts A]
    {K₁ L₁ K₂ L₂ K₃ L₃ K₄ L₄ : CochainComplex A ℤ}
    {f₁ : K₁ ⟶ L₁} {f₂ : K₂ ⟶ L₂} {f₃ : K₃ ⟶ L₃} {f₄ : K₄ ⟶ L₄}
    {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂} {c : K₂ ⟶ K₄} {d : L₂ ⟶ L₄}
    {a' : K₁ ⟶ K₃} {b' : L₁ ⟶ L₃} {c' : K₃ ⟶ K₄} {d' : L₃ ⟶ L₄}
    (h : f₁ ≫ b = a ≫ f₂) (i : f₂ ≫ d = c ≫ f₄)
    (h' : f₁ ≫ b' = a' ≫ f₃) (i' : f₃ ≫ d' = c' ≫ f₄)
    (ha : a ≫ c = a' ≫ c') (hb : b ≫ d = b' ≫ d') :
    mappingCocone.map f₁ f₂ a b h ≫ mappingCocone.map f₂ f₄ c d i =
      mappingCocone.map f₁ f₃ a' b' h' ≫ mappingCocone.map f₃ f₄ c' d' i' := by
  rw [← mappingCocone.map_comp, ← mappingCocone.map_comp]
  congr 2

/-- The comparison with sections is natural in squares of open inclusions. -/
lemma relativeSingularCochainToSectionsMappingCocone_naturality {U' V' : Opens X}
    (i : U ⟶ V) (j : U' ⟶ V') (a : V ⟶ V') (b : U ⟶ U') (h : i ≫ a = b ≫ j) :
    X.relativeSingularCochainToSectionsMappingCocone R k M j ≫
      mappingCocone.map _ _ (X.singularCochainSheafRestrictionInt R k M a)
        (X.singularCochainSheafRestrictionInt R k M b)
        (X.singularCochainSheafRestrictionInt_comm R k M i j a b h) =
    (TopPair.singularCochainComplexShortComplexIntMap R k M
      (TopPair.ofInclusionMap (X := X) (leOfHom i) (leOfHom j)
        (ContinuousMap.inclusion (leOfHom a)) (fun _ hx ↦ (leOfHom b) hx))).τ₁ ≫
      X.relativeSingularCochainToSectionsMappingCocone R k M i := by
  let d := TopPair.singularCochainComplexShortComplexIntMap R k M
    (TopPair.ofInclusionMap (X := X) (leOfHom i) (leOfHom j)
      (ContinuousMap.inclusion (leOfHom a)) (fun _ hx ↦ (leOfHom b) hx))
  rw [relativeSingularCochainToSectionsMappingCocone,
    relativeSingularCochainToSectionsMappingCocone,
    assoc, ← assoc d.τ₁, ← TopPair.singularCochainToMappingCocone_naturality, assoc]
  have ha : d.τ₂ ≫ extendMap (X.singularCochainToSections R k M V)
      ComplexShape.embeddingUpNat =
    extendMap (X.singularCochainToSections R k M V') ComplexShape.embeddingUpNat ≫
      X.singularCochainSheafRestrictionInt R k M a := by
    -- The ambient component of the inclusion map of pairs is the map of ambient opens.
    dsimp only [d]
    rw [TopPair.singularCochainComplexShortComplexIntMap_τ₂, TopPair.ofInclusionMap_fst]
    exact X.singularCochainToSections_naturality_int R k M a
  have hb : d.τ₃ ≫ extendMap (X.singularCochainToSections R k M U)
      ComplexShape.embeddingUpNat =
    extendMap (X.singularCochainToSections R k M U') ComplexShape.embeddingUpNat ≫
      X.singularCochainSheafRestrictionInt R k M b := by
    -- The subspace component of the inclusion map of pairs is the map of subopens.
    dsimp only [d]
    rw [TopPair.singularCochainComplexShortComplexIntMap_τ₃]
    have hs : TopPair.Hom.snd (TopPair.ofInclusionMap (X := X) (leOfHom i) (leOfHom j)
        (ContinuousMap.inclusion (leOfHom a)) (fun _ hx ↦ (leOfHom b) hx)) =
        (Opens.toTopCat X).map b := by
      ext x
      exact Subtype.ext (TopPair.ofInclusionMap_snd_apply _ _ x)
    rw [hs]
    exact X.singularCochainToSections_naturality_int R k M b
  -- The component equalities identify the composite squares. The commutativity witnesses
  -- are propositions, so they do not affect the induced map.
  exact congrArg (_ ≫ ·) (mappingCocone_map_square
    (X.singularCochainToSections_naturality_int R k M j)
    (X.singularCochainSheafRestrictionInt_comm R k M i j a b h)
    d.comm₂₃.symm (X.singularCochainToSections_naturality_int R k M i) ha.symm hb.symm)

end Abelian

end TopCat

end

end relativeComparison
