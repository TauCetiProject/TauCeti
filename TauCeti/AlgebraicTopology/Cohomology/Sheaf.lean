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
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
public import TauCeti.Algebra.Homology.Functor.AsFunctor
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import Mathlib.Topology.Sheaves.SheafOfFunctions
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact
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
The global raw-to-first-plus comparison is a quasi-isomorphism. Its kernel is acyclic because a
closed cochain vanishing on a covering sieve has a primitive vanishing on that sieve.

## References

The presheaf complex, its constant-coefficient augmentation, sheafification and surjectivity
of restrictions and first-plus descent are adapted from Paul-Lez/HodgeConjecture:

* [Cochain.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Singular/Sheaf/Cochain.lean)
* [Degree-zero descent](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainDescent.lean)
* [CochainFlasque.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainFlasque.lean)
* [SubdivisionCochain.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/SubdivisionCochain.lean#L1113-L1260)
  for the locally zero primitive and global first-plus comparison.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite
open CategoryTheory.Limits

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

namespace TopCat

open CategoryTheory.Limits

variable {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  (X : TopCat.{u}) (R : C) (k : Type r) [Ring k] [Linear k C] (M : C)

/-- Evaluation of the singular-cochain presheaf complex on the whole space. -/
@[expose] def globalRawSingularCochainComplex : CochainComplex (ModuleCat.{w} k) ℕ :=
  (((evaluation (Opens X)ᵒᵖ (ModuleCat.{w} k)).obj (op ⊤)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (X.singularCochainPresheafComplex R k M)

section PlusComparison

variable [UnivLE.{u, w}]

attribute [local instance] ModuleCat.hasLimitsOfSize

/-- Evaluation of the first-plus singular-cochain presheaf complex on the whole space. -/
@[expose] def globalSingularCochainPlusComplex : CochainComplex (ModuleCat.{w} k) ℕ :=
  (((evaluation (Opens X)ᵒᵖ (ModuleCat.{w} k)).obj (op ⊤)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj
      (((Opens.grothendieckTopology X).plusFunctor (ModuleCat.{w} k)).mapHomologicalComplex
        (ComplexShape.up ℕ) |>.obj (X.singularCochainPresheafComplex R k M))

/-- The first-plus comparison on global singular cochains. -/
@[expose] def topOpenToGlobalSingularCochainPlusComplex :
    X.globalRawSingularCochainComplex R k M ⟶ X.globalSingularCochainPlusComplex R k M :=
  (((evaluation (Opens X)ᵒᵖ (ModuleCat.{w} k)).obj (op ⊤)).mapHomologicalComplex
    (ComplexShape.up ℕ)).map
      ((NatTrans.mapHomologicalComplex
        ((Opens.grothendieckTopology X).toPlusNatTrans (ModuleCat.{w} k))
        (ComplexShape.up ℕ)).app (X.singularCochainPresheafComplex R k M))

@[simp]
theorem topOpenToGlobalSingularCochainPlusComplex_f (n : ℕ) :
    (X.topOpenToGlobalSingularCochainPlusComplex R k M).f n =
      ((Opens.grothendieckTopology X).toPlus
        ((X.singularCochainPresheafComplex R k M).X n)).app (op ⊤) := rfl

/-- A raw singular cochain has zero first-plus image exactly when it vanishes locally. -/
theorem singularCochain_toPlus_eq_zero_iff (V : Opens X) (n : ℕ)
    (φ : ((X.singularCochainPresheafComplex R k M).X n).obj (op V)) :
    ((Opens.grothendieckTopology X).toPlus
        ((X.singularCochainPresheafComplex R k M).X n)).app (op V) φ = 0 ↔
      ∃ S : (Opens.grothendieckTopology X).Cover V,
        ∀ I : S.Arrow, ((X.singularCochainPresheafComplex R k M).X n).map I.f.op φ = 0 := by
  let J := Opens.grothendieckTopology X
  let P := (X.singularCochainPresheafComplex R k M).X n
  have : Limits.PreservesFilteredColimitsOfSize.{u, u} (forget (ModuleCat.{w} k)) :=
    Limits.preservesFilteredColimitsOfSize_of_univLE.{w, w} _
  have (W : Opens X) : Limits.PreservesColimitsOfShape (J.Cover W)ᵒᵖ
      (forget (ModuleCat.{w} k)) :=
    Limits.PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  rw [← map_zero (ConcreteCategory.hom ((J.toPlus P).app (op V)))]
  constructor
  · intro h
    simp only [GrothendieckTopology.Plus.toPlus_eq_mk] at h
    rw [GrothendieckTopology.Plus.eq_mk_iff_exists] at h
    obtain ⟨S, h₁, h₂, hS⟩ := h
    refine ⟨S, fun I ↦ ?_⟩
    have hSI := congrArg (fun e : Meq P S ↦ e I) hS
    simpa [Meq.refine, Meq.mk, P] using hSI
  · rintro ⟨S, hS⟩
    simp only [GrothendieckTopology.Plus.toPlus_eq_mk]
    rw [GrothendieckTopology.Plus.eq_mk_iff_exists]
    refine ⟨S, homOfLE le_top, homOfLE le_top, ?_⟩
    ext I
    simpa [Meq.refine, Meq.mk, P] using hS I

/-- Every global first-plus section has a raw representative. -/
theorem topOpenToGlobalSingularCochainPlusComplex_surjective (n : ℕ) :
    Function.Surjective ((X.topOpenToGlobalSingularCochainPlusComplex R k M).f n) :=
  X.singularCochainPresheafComplex_X_toPlus_surjective R k M ⊤ n

instance topOpenToGlobalSingularCochainPlusComplex_epi_f (n : ℕ) :
    Epi ((X.topOpenToGlobalSingularCochainPlusComplex R k M).f n) :=
  (ModuleCat.epi_iff_surjective _).2
    (X.topOpenToGlobalSingularCochainPlusComplex_surjective R k M n)

end PlusComparison
end TopCat

namespace TopCat

variable {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  (X : TopCat.{u}) (R : C) (k : Type r) [Ring k] [Linear k C] (M : C)

private def coveringSieveTopFamily
    (S : (Opens.grothendieckTopology X).Cover (⊤ : Opens X)) :
    S.Arrow → Set ((Opens.toTopCat X).obj ⊤) :=
  fun I ↦ (Opens.inclusionTopIso X).hom ⁻¹' (I.Y : Set X)

private theorem coveringSieveTopFamily_isOpen
    (S : (Opens.grothendieckTopology X).Cover (⊤ : Opens X)) (I : S.Arrow) :
    IsOpen (coveringSieveTopFamily X S I) :=
  I.Y.isOpen.preimage (Opens.inclusionTopIso X).hom.hom.continuous

private theorem coveringSieveTopFamily_iUnion
    (S : (Opens.grothendieckTopology X).Cover (⊤ : Opens X)) :
    ⋃ I, coveringSieveTopFamily X S I = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨V, f, hf, hx⟩ := ((Opens.mem_grothendieckTopology X).mp S.property)
    ((Opens.inclusionTopIso X).hom x) (Set.mem_univ _)
  exact Set.mem_iUnion.mpr ⟨GrothendieckTopology.Cover.Arrow.mk V f hf, hx⟩

/-- Restriction to a sieve can be tested on its open subsets of the top open. -/
private theorem coveringSieveTopFamily_restrict_eq_zero_iff
    (S : (Opens.grothendieckTopology X).Cover (⊤ : Opens X)) (n : ℕ)
    (g : ((toSSet.obj ((Opens.toTopCat X).obj ⊤)).chainComplex R).X n ⟶ M) :
    (∀ I : S.Arrow,
      (SSet.chainComplexMap (toSSet.map ((Opens.toTopCat X).map I.f)) R).f n ≫ g = 0) ↔
      ∀ I : S.Arrow, (SSet.chainComplexMap
        (toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (coveringSieveTopFamily X S I))))
          R).f n ≫ g = 0 := by
  let U := coveringSieveTopFamily X S
  let a (I : S.Arrow) : TopCat.of (U I) ⟶ (Opens.toTopCat X).obj I.Y :=
    TopCat.ofHom
      { toFun := fun x ↦ ⟨(Opens.inclusionTopIso X).hom (Subtype.val x), x.property⟩
        continuous_toFun := ((Opens.inclusionTopIso X).hom.hom.continuous.comp
          continuous_subtypeVal).subtype_mk _ }
  let b (I : S.Arrow) : (Opens.toTopCat X).obj I.Y ⟶ TopCat.of (U I) :=
    TopCat.ofHom
      { toFun := fun x ↦ ⟨(Opens.inclusionTopIso X).inv x.val, x.property⟩
        continuous_toFun := (((Opens.inclusionTopIso X).inv.hom.continuous.comp
          continuous_subtypeVal).subtype_mk _) }
  have ha (I : S.Arrow) :
      TopCat.ofHom (ContinuousMap.subtypeVal (U I)) =
        a I ≫ (Opens.toTopCat X).map I.f := by
    ext x
    rfl
  have hb (I : S.Arrow) :
      (Opens.toTopCat X).map I.f = b I ≫ TopCat.ofHom (ContinuousMap.subtypeVal (U I)) := by
    ext x
    rfl
  have hcomp {A B D : TopCat.{u}} (f : A ⟶ B) (h : B ⟶ D) :
      (SSet.chainComplexMap (toSSet.map (f ≫ h)) R).f n =
        (SSet.chainComplexMap (toSSet.map f) R).f n ≫
          (SSet.chainComplexMap (toSSet.map h) R).f n := by
    simp only [toSSet.map_comp, SSet.chainComplexMap, Functor.map_comp,
      HomologicalComplex.comp_f]
  constructor
  · intro h I
    change (SSet.chainComplexMap (toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal (U I)))) R).f n ≫ g = 0
    rw [ha I, hcomp, Category.assoc, h I, comp_zero]
  · intro h I
    rw [hb I, hcomp, Category.assoc]
    change _ ≫ ((SSet.chainComplexMap (toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal (U I)))) R).f n ≫ g) = 0
    rw [h I, comp_zero]

/-- A closed cochain on the whole space which vanishes along a covering sieve has a
primitive vanishing along the same sieve. -/
theorem exists_singularCochain_primitive_of_cover_eq_zero
    (S : (Opens.grothendieckTopology X).Cover (⊤ : Opens X)) (n : ℕ)
    (φ : ((X.singularCochainPresheafComplex R k M).X n).obj (op ⊤))
    (hφlocal : ∀ I : S.Arrow,
      ((X.singularCochainPresheafComplex R k M).X n).map I.f.op φ = 0)
    (hφclosed : ((X.singularCochainPresheafComplex R k M).d n (n + 1)).app
      (op ⊤) φ = 0) :
    ∃ ψ : ((X.singularCochainPresheafComplex R k M).X ((ComplexShape.up ℕ).prev n)).obj
        (op ⊤),
      ((X.singularCochainPresheafComplex R k M).d ((ComplexShape.up ℕ).prev n) n).app
        (op ⊤) ψ = φ ∧
      ∀ I : S.Arrow,
        ((X.singularCochainPresheafComplex R k M).X ((ComplexShape.up ℕ).prev n)).map
          I.f.op ψ = 0 := by
  have hp : (ComplexShape.up ℕ).prev n = n - 1 := by cases n <;> simp
  rw [hp]
  let e := X.singularCochainPresheafSectionEquiv R k M ⊤
  have hclosed : ((toSSet.obj ((Opens.toTopCat X).obj ⊤)).chainComplex R).d
      (n + 1) n ≫ e n φ = 0 := by
    have h := congrArg (e (n + 1)) hφclosed
    simpa only [e, singularCochainPresheafComplex_d_app_apply, map_zero] using h
  have hlocal : ∀ I : S.Arrow,
      (SSet.chainComplexMap (toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal (coveringSieveTopFamily X S I)))) R).f n ≫
          e n φ = 0 := by
    apply (coveringSieveTopFamily_restrict_eq_zero_iff X R M S n (e n φ)).1
    intro I
    have h := congrArg (X.singularCochainPresheafSectionEquiv R k M I.Y n) (hφlocal I)
    simpa only [e, singularCochainPresheafComplex_X_map_apply, map_zero] using h
  obtain ⟨ψ, hψ, hψlocal⟩ :=
    TauCeti.exists_singularCochain_primitive_of_restrict_eq_zero
      (R := R) (U := coveringSieveTopFamily X S)
      (coveringSieveTopFamily_isOpen X S) (coveringSieveTopFamily_iUnion X S)
      (e n φ) hclosed hlocal
  refine ⟨(e (n - 1)).symm ψ, ?_, ?_⟩
  · apply (e n).injective
    simpa only [e, singularCochainPresheafComplex_d_app_apply,
      LinearEquiv.apply_symm_apply] using hψ
  · intro I
    apply (X.singularCochainPresheafSectionEquiv R k M I.Y (n - 1)).injective
    have h := (coveringSieveTopFamily_restrict_eq_zero_iff X R M S (n - 1) ψ).2 hψlocal I
    simpa only [e, singularCochainPresheafComplex_X_map_apply, map_zero,
      LinearEquiv.apply_symm_apply] using h

end TopCat

namespace TopCat

variable {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  (X : TopCat.{u}) (R : C) (k : Type r) [Ring k] [Linear k C] (M : C)

private theorem exists_kernelCochain_preimage {k' : Type r} [Ring k']
    {A B : CochainComplex (ModuleCat.{w} k') ℕ}
    (f : A ⟶ B) (j : ℕ) (ψ : A.X j) (hψ : f.f j ψ = 0) :
    ∃ p : (kernel f).X j, (kernel.ι f).f j p = ψ := by
  let ev := HomologicalComplex.eval (ModuleCat.{w} k') (ComplexShape.up ℕ) j
  let E : (kernel f).X j ≅ ModuleCat.of k' (f.f j).hom.ker :=
    asIso (kernelComparison f ev) ≪≫ ModuleCat.kernelIsoKer (f.f j)
  let p : (kernel f).X j := E.inv ⟨ψ, hψ⟩
  refine ⟨p, ?_⟩
  have hc := ConcreteCategory.congr_hom (kernelComparison_comp_ι f ev) p
  have hk := ConcreteCategory.congr_hom
    (ModuleCat.kernelIsoKer_hom_ker_subtype (f.f j)) ((kernelComparison f ev) p)
  have hE : E.hom p = (⟨ψ, hψ⟩ : (f.f j).hom.ker) := by simp [p]
  calc
    (kernel.ι f).f j p = kernel.ι (ev.map f) ((kernelComparison f ev) p) := hc.symm
    _ = ((ModuleCat.kernelIsoKer (f.f j)).hom ((kernelComparison f ev) p)).val := hk.symm
    _ = ψ := congrArg Subtype.val hE

/-- The kernel of the global first-plus comparison is acyclic. -/
theorem topOpenToGlobalSingularCochainPlusComplex_kernel_acyclic [UnivLE.{u, w}] :
    (kernel (X.topOpenToGlobalSingularCochainPlusComplex R k M)).Acyclic := by
  let f := X.topOpenToGlobalSingularCochainPlusComplex R k M
  let K := kernel f
  intro n
  rw [K.exactAt_iff]
  apply (ShortComplex.moduleCat_exact_iff (K.sc n)).2
  intro z hzclosed
  let φ : ((X.singularCochainPresheafComplex R k M).X n).obj (op ⊤) :=
    (kernel.ι f).f n z
  have hφplus : f.f n φ = 0 := by
    have h := HomologicalComplex.congr_hom (kernel.condition f) n
    exact ConcreteCategory.congr_hom h z
  obtain ⟨S, hφlocal⟩ := (X.singularCochain_toPlus_eq_zero_iff R k M ⊤ n φ).1 hφplus
  have hφclosed : ((X.singularCochainPresheafComplex R k M).d n (n + 1)).app
      (op ⊤) φ = 0 := by
    change K.d n ((ComplexShape.up ℕ).next n) z = 0 at hzclosed
    rw [show (ComplexShape.up ℕ).next n = n + 1 by simp] at hzclosed
    have h := ConcreteCategory.congr_hom ((kernel.ι f).comm n (n + 1)) z
    change (X.globalRawSingularCochainComplex R k M).d n (n + 1)
      ((kernel.ι f).f n z) = 0
    change (X.globalRawSingularCochainComplex R k M).d n (n + 1)
        ((kernel.ι f).f n z) = (kernel.ι f).f (n + 1) (K.d n (n + 1) z) at h
    exact h.trans (by rw [hzclosed, map_zero])
  obtain ⟨ψ, hψ, hψlocal⟩ :=
    X.exists_singularCochain_primitive_of_cover_eq_zero R k M S n φ hφlocal hφclosed
  let j := (ComplexShape.up ℕ).prev n
  have hψplus : f.f j ψ = 0 :=
    (X.singularCochain_toPlus_eq_zero_iff R k M ⊤ j ψ).2 ⟨S, hψlocal⟩
  obtain ⟨p, hp⟩ := exists_kernelCochain_preimage f j ψ hψplus
  refine ⟨p, ?_⟩
  change K.d j n p = z
  apply (ModuleCat.mono_iff_injective ((kernel.ι f).f n)).mp inferInstance
  have hc := ConcreteCategory.congr_hom ((kernel.ι f).comm j n) p
  change (X.globalRawSingularCochainComplex R k M).d j n ((kernel.ι f).f j p) =
    (kernel.ι f).f n (K.d j n p) at hc
  rw [hp] at hc
  exact hc.symm.trans hψ

/-- The global first-plus comparison is a quasi-isomorphism. -/
theorem topOpenToGlobalSingularCochainPlusComplex_quasiIso [UnivLE.{u, w}] :
    QuasiIso (X.topOpenToGlobalSingularCochainPlusComplex R k M) := by
  let f := X.topOpenToGlobalSingularCochainPlusComplex R k M
  have : Epi f := HomologicalComplex.epi_of_epi_f _ fun n ↦ inferInstance
  have h := X.topOpenToGlobalSingularCochainPlusComplex_kernel_acyclic R k M
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel f }
  have hm : Mono (HomologicalComplex.homologyMap f n) :=
    (hS.homology_exact₂ n).mono_g ((h n).isZero_homology.eq_of_src _ _)
  have he : Epi (HomologicalComplex.homologyMap f n) :=
    (hS.homology_exact₃ n (n + 1) (by simp)).epi_f
      ((h (n + 1)).isZero_homology.eq_of_tgt _ _)
  exact @isIso_of_mono_of_epi _ _ _ _ _ (HomologicalComplex.homologyMap f n) hm he

end TopCat
