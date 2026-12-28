/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LeftExact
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
import TauCeti.Topology.Sheaves.Presheaf
import TauCeti.CategoryTheory.Thin
import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Compactness.Paracompact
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
Hence the first-plus presheaves are flasque. On a paracompact Hausdorff open, local raw
representatives of a second-plus section can be made compatible on a refinement. The resulting
raw cochain represents the section on the entire open. Thus the sheafification unit is surjective
on such opens, and the sheaf terms are flasque if every open is paracompact and Hausdorff.

## References

The presheaf complex, its constant-coefficient augmentation, sheafification and surjectivity
of restrictions and descent through both plus constructions are adapted from
Paul-Lez/HodgeConjecture:

* [Cochain.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Singular/Sheaf/Cochain.lean)
* [Degree-zero descent](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainDescent.lean)
* [CochainFlasque.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainFlasque.lean)
* [Second-plus lifting](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/SubdivisionCochain.lean#L544-L820)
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

local instance (V : Opens X) : CategoryTheory.Limits.PreservesColimitsOfShape
    ((Opens.grothendieckTopology X).Cover V)ᵒᵖ (forget (ModuleCat.{w} k)) :=
  let : CategoryTheory.Limits.PreservesFilteredColimitsOfSize.{u, u}
      (forget (ModuleCat.{w} k)) :=
    CategoryTheory.Limits.preservesFilteredColimitsOfSize_of_univLE.{w, w} _
  CategoryTheory.Limits.PreservesFilteredColimitsOfSize.preserves_filtered_colimits _

/-- Every section of the first plus construction has one raw singular cochain representative
on the whole open set. -/
theorem singularCochainPresheafComplex_X_toPlus_surjective (U : Opens X) (n : ℕ) :
    Function.Surjective
      (((Opens.grothendieckTopology X).toPlus
        ((X.singularCochainPresheafComplex R k M).X n)).app (op U)) := by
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

open GrothendieckTopology.Plus

private theorem locally_eq_of_toPlus_eq (P : X.Presheaf (ModuleCat.{w} k))
    {V : Opens X} (a b : P.obj (op V))
    (h : ((Opens.grothendieckTopology X).toPlus P).app (op V) a =
      ((Opens.grothendieckTopology X).toPlus P).app (op V) b)
    (x : X) (hx : x ∈ V) :
    ∃ (O : Opens X) (i : O ⟶ V), x ∈ O ∧ P.map i.op a = P.map i.op b := by
  rw [toPlus_eq_mk, toPlus_eq_mk, eq_mk_iff_exists] at h
  obtain ⟨S, f, g, he⟩ := h
  obtain ⟨O, i, hi, ho⟩ := S.property x hx
  refine ⟨O, i, ho, ?_⟩
  have h' := congrArg (fun z : Meq P S ↦ z ⟨O, i, hi⟩) he
  simpa only [Meq.refine_apply, Meq.mk_apply] using h'

private theorem plus_local_agreement (P : X.Presheaf (ModuleCat.{w} k))
    {U : Opens X} (S : (Opens.grothendieckTopology X).Cover U)
    (s : Meq ((Opens.grothendieckTopology X).plusObj P) S)
    (a : ∀ I : S.Arrow, P.obj (op I.Y))
    (ha : ∀ I, ((Opens.grothendieckTopology X).toPlus P).app (op I.Y) (a I) = s I)
    (I J : S.Arrow) (x : X) (hx : x ∈ I.Y) (hy : x ∈ J.Y) :
    ∃ (O : Opens X) (i : O ⟶ I.Y) (j : O ⟶ J.Y), x ∈ O ∧
      P.map i.op (a I) = P.map j.op (a J) := by
  let l := Opens.infLELeft I.Y J.Y
  let r := Opens.infLERight I.Y J.Y
  let η := (Opens.grothendieckTopology X).toPlus P
  have h : η.app _ (P.map l.op (a I)) = η.app _ (P.map r.op (a J)) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, η.naturality,
      η.naturality, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ha, ha]
    exact s.condition (GrothendieckTopology.Cover.Relation.mk'
      (fst := I) (snd := J) ⟨_, l, r, Subsingleton.elim _ _⟩)
  obtain ⟨O, i, ho, he⟩ := locally_eq_of_toPlus_eq X k P _ _ h x ⟨hx, hy⟩
  refine ⟨O, i ≫ l, i ≫ r, ho, ?_⟩
  simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using he

omit [UnivLE.{u, w}] in
private theorem cover_shrinking {U : Opens X} [ParacompactSpace U] [T2Space U]
    (S : (Opens.grothendieckTopology X).Cover U) :
    ∃ V : S.Arrow → Opens U, IsOpenCover V ∧ LocallyFinite (fun i ↦ (V i : Set U)) ∧
      ∀ i, closure (V i : Set U) ⊆ Subtype.val ⁻¹' (i.Y : Set X) := by
  let A (i : S.Arrow) : Opens U := (Opens.map U.inclusion').obj i.Y
  have hA : ⋃ i, (A i : Set U) = Set.univ := Set.iUnion_eq_univ_iff.2 fun x ↦ by
    obtain ⟨Y, f, hf, hx⟩ := S.property x.val x.property
    exact ⟨⟨Y, f, hf⟩, hx⟩
  obtain ⟨V, ho, hc, hf, hv⟩ := precise_refinement (fun i ↦ (A i : Set U))
    (fun i ↦ (A i).isOpen) hA
  obtain ⟨W, hw, hwo, hsub⟩ := exists_iUnion_eq_closure_subset ho hf.point_finite hc
  exact ⟨fun i ↦ ⟨W i, hwo i⟩, IsOpenCover.of_sets hwo hw,
    hf.subset (fun i ↦ subset_closure.trans (hsub i)), fun i ↦ (hsub i).trans (hv i)⟩

private theorem plus_refinement (P : X.Presheaf (ModuleCat.{w} k))
    [Subsingleton (P.obj (op ⊥))] {U : Opens X} [ParacompactSpace U] [T2Space U]
    (S : (Opens.grothendieckTopology X).Cover U)
    (s : Meq ((Opens.grothendieckTopology X).plusObj P) S)
    (a : ∀ I : S.Arrow, P.obj (op I.Y))
    (ha : ∀ I, ((Opens.grothendieckTopology X).toPlus P).app (op I.Y) (a I) = s I) :
    ∃ (W : TauCeti.Topology.PointOpenCover U) (b : U → S.Arrow)
      (i : ∀ x, U.isOpenEmbedding.functor.obj (W.opens x) ⟶ (b x).Y),
      Presheaf.IsCompatible P (fun x ↦ U.isOpenEmbedding.functor.obj (W.opens x))
        (fun x ↦ P.map (i x).op (a (b x))) := by
  let F := U.isOpenEmbedding.functor
  let G : (TopCat.of U).Presheaf (ModuleCat.{w} k) := F.op ⋙ P
  let A (I : S.Arrow) : Opens U := (Opens.map U.inclusion').obj I.Y
  let j (I : S.Arrow) : F.obj (A I) ⟶ I.Y :=
    U.isOpenEmbedding.isOpenMap.adjunction.counit.app I.Y
  have hbot : F.obj ⊥ = ⊥ := Opens.ext (Set.image_empty _)
  have : Subsingleton (ToType (G.obj (op ⊥))) := by
    change Subsingleton (P.obj (op (F.obj ⊥)))
    rw [hbot]
    infer_instance
  let t (I : S.Arrow) := P.map (j I).op (a I)
  have h (I J : S.Arrow) (x : U) (hx : x ∈ A I) (hy : x ∈ A J) :
      ∃ (O : Opens U) (hi : O ≤ A I) (hj : O ≤ A J), x ∈ O ∧
        G.map (homOfLE hi).op (t I) = G.map (homOfLE hj).op (t J) := by
    obtain ⟨O, i, j', ho, he⟩ := plus_local_agreement X k P S s a ha I J x.val hx hy
    let V := (Opens.map U.inclusion').obj O
    let g := U.isOpenEmbedding.isOpenMap.adjunction.counit.app O
    refine ⟨V, fun _ h ↦ i.le h, fun _ h ↦ j'.le h, ho, ?_⟩
    exact (P.map_map_apply_eq_map_map_apply _ _ i.op g.op _).trans
      ((congrArg (P.map g.op) he).trans (P.map_map_apply_eq_map_map_apply _ _ _ _ _))
  obtain ⟨W, b, hb, hw⟩ := G.exists_isCompatible_refinement_of_locally_eq
    A (cover_shrinking X S) t h
  let i (x : U) := F.map (homOfLE (hb x)) ≫ j (b x)
  refine ⟨W, b, i, fun x y ↦ ?_⟩
  have e : F.obj (W.opens x) ⊓ F.obj (W.opens y) ≤ F.obj (W.opens x ⊓ W.opens y) := by
    rintro z ⟨⟨a, ha, rfl⟩, b, hb, he⟩
    exact ⟨a, ⟨ha, U.isOpenEmbedding.injective he ▸ hb⟩, rfl⟩
  have hxy := congrArg (P.map (homOfLE e).op) (hw x y)
  dsimp only [G, Functor.comp_map, Functor.op_map, t] at hxy
  change P.map (homOfLE e).op (P.map (F.map (Opens.infLELeft _ _)).op
    (P.map (F.map (homOfLE (hb x))).op (P.map (j (b x)).op (a (b x))))) =
      P.map (homOfLE e).op (P.map (F.map (Opens.infLERight _ _)).op
        (P.map (F.map (homOfLE (hb y))).op (P.map (j (b y)).op (a (b y))))) at hxy
  rw [P.map_map_apply _ _ (i x).op, P.map_map_apply _ _ (i y).op] at hxy
  rw [P.map_map_apply _ _ (Opens.infLELeft (F.obj (W.opens x)) (F.obj (W.opens y))).op,
    P.map_map_apply _ _ (Opens.infLERight (F.obj (W.opens x)) (F.obj (W.opens y))).op] at hxy
  exact hxy

omit [UnivLE.{u, w}] in
private theorem extend_compatible_on (P : X.Presheaf (ModuleCat.{w} k))
    {U : Opens X} {ι : Type*} (V : ι → Opens X) (j : ∀ i, V i ⟶ U)
    (a : ∀ i, P.obj (op (V i))) (ha : Presheaf.IsCompatible P V a)
    (he : ∀ (S : Presieve U) (x : S.FamilyOfElements (P ⋙ forget _)),
      x.Compatible → ∃ φ, x.IsAmalgamation φ) :
    ∃ φ : P.obj (op U), ∀ i, P.map (j i).op φ = a i := by
  classical
  let S : Presieve U := fun Y _ ↦ ∃ i, Y ≤ V i
  let x : S.FamilyOfElements (P ⋙ forget _) := fun Y _ h ↦
    P.map (homOfLE h.choose_spec).op (a h.choose)
  have hx : x.Compatible := by
    intro Y Z T g f _ _ hy hz _
    let q : T ⟶ V hy.choose ⊓ V hz.choose :=
      homOfLE (le_inf (g.le.trans hy.choose_spec) (f.le.trans hz.choose_spec))
    exact (P.map_map_apply_eq_map_map_apply _ _ _ q.op _).trans
      ((congrArg (P.map q.op) (ha _ _)).trans (P.map_map_apply_eq_map_map_apply _ _ _ _ _))
  obtain ⟨φ, hφ⟩ := he S x hx
  refine ⟨φ, fun i ↦ ?_⟩
  let hi : S (j i) := ⟨i, le_rfl⟩
  have h := ha hi.choose i
  let q : V i ⟶ V hi.choose ⊓ V i := homOfLE (le_inf hi.choose_spec le_rfl)
  refine (hφ (j i) hi).trans ?_
  exact (P.map_map_apply _ _ _ _).symm.trans
    ((congrArg (P.map q.op) h).trans (P.map_map_apply _ _ (𝟙 _) _ |>.trans
      (P.map_apply_eq_self _ _)))

private theorem plus_glue (P : X.Presheaf (ModuleCat.{w} k))
    {U : Opens X} (S : (Opens.grothendieckTopology X).Cover U)
    (s : Meq ((Opens.grothendieckTopology X).plusObj P) S)
    (a : ∀ I : S.Arrow, P.obj (op I.Y))
    (ha : ∀ I, ((Opens.grothendieckTopology X).toPlus P).app (op I.Y) (a I) = s I)
    (φ : P.obj (op U)) (hφ : ∀ x : U, ∃ (I : S.Arrow) (V : Opens X)
      (i : V ⟶ I.Y), x.val ∈ V ∧ P.map (i ≫ I.f).op φ = P.map i.op (a I)) :
    ∀ I : S.Arrow, ((Opens.grothendieckTopology X).plusObj P).map I.f.op
      (((Opens.grothendieckTopology X).toPlus P).app (op U) φ) = s I := by
  intro I
  let η := (Opens.grothendieckTopology X).toPlus P
  let Q := (Opens.grothendieckTopology X).plusObj P
  let y := Q.map I.f.op (η.app (op U) φ)
  let T : Sieve I.Y :=
    { arrows := fun _ f ↦ Q.map f.op y = Q.map f.op (s I)
      downward_closed := by
        intro V W f hf g
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
          ConcreteCategory.comp_apply, hf] }
  have hT : T ∈ Opens.grothendieckTopology X I.Y := by
    intro x hx
    obtain ⟨J, V, j, hv, he⟩ := hφ ⟨x, I.f.le hx⟩
    let l := Opens.infLELeft V I.Y
    let r := Opens.infLERight V I.Y
    refine ⟨_, r, ?_, hv, hx⟩
    have hs : Q.map (l ≫ j).op (s J) = Q.map r.op (s I) :=
      s.condition (GrothendieckTopology.Cover.Relation.mk' (fst := J) (snd := I)
        ⟨_, l ≫ j, r, Subsingleton.elim _ _⟩)
    change Q.map r.op y = Q.map r.op (s I)
    rw [← hs, ← ha J]
    refine (Q.map_map_apply _ _ (l ≫ (j ≫ J.f)).op _).trans ?_
    refine (ConcreteCategory.congr_hom (η.naturality (l ≫ (j ≫ J.f)).op) φ).symm.trans ?_
    refine (congrArg (η.app _) ((P.map_map_apply _ _ _ _).symm.trans
      (congrArg (P.map l.op) he))).trans ?_
    exact (congrArg (η.app _) (P.map_map_apply _ _ (l ≫ j).op _)).trans
      (ConcreteCategory.congr_hom (η.naturality (l ≫ j).op) (a J))
  exact sep P ⟨T, hT⟩ y (s I) fun A ↦ A.hf


omit [UnivLE.{u, w}] in
private theorem singularCochains_empty_subsingleton (n : ℕ) :
    Subsingleton (((X.singularCochainPresheafComplex R k M).X n).obj (op ⊥)) := by
  refine ⟨fun x y ↦ ?_⟩
  apply (X.singularCochainPresheafSectionEquiv R k M ⊥ n).injective
  apply (TauCeti.cochainComponentsLinearEquiv k
    (toSSet.obj ((Opens.toTopCat X).obj ⊥)) R M n).injective
  funext σ
  let f := ((Opens.toTopCat X).obj ⊥).toSSetObjEquiv _ σ
  exact (f (Classical.choice inferInstance)).property.elim

/-- On a paracompact Hausdorff open, every section of the second plus construction is
represented by a raw cochain. The local representatives from the first plus construction
are made compatible by refining their cover before extending them to the whole open. -/
theorem singularCochainPresheafComplex_X_toPlusPlus_surjective
    (U : Opens X) [ParacompactSpace U] [T2Space U] (n : ℕ) :
    Function.Surjective
      (((Opens.grothendieckTopology X).toPlus
        ((Opens.grothendieckTopology X).plusObj
          ((X.singularCochainPresheafComplex R k M).X n))).app (op U)) := by
  classical
  let P := (X.singularCochainPresheafComplex R k M).X n
  have : Subsingleton (P.obj (op ⊥)) := singularCochains_empty_subsingleton X R k M n
  intro y
  obtain ⟨S, s, rfl⟩ := exists_rep y
  choose a ha using fun I : S.Arrow ↦
    X.singularCochainPresheafComplex_X_toPlus_surjective R k M I.Y n (s I)
  obtain ⟨W, b, i, hw⟩ := plus_refinement X k P S s a ha
  obtain ⟨φ, hφ⟩ := extend_compatible_on X k P _ (fun x ↦ i x ≫ (b x).f) _ hw
    (fun T z hz ↦ X.singularCochainPresheafComplex_X_exists_extension R k M T n z hz)
  refine ⟨((Opens.grothendieckTopology X).toPlus P).app (op U) φ, ?_⟩
  rw [toPlus_mk S]
  congr 1
  apply Meq.ext
  intro I
  rw [Meq.mk_apply]
  apply plus_glue X k P S s a ha φ _ I
  intro x
  refine ⟨b x, _, i x, ⟨x, W.mem_opens x, rfl⟩, hφ x⟩


variable [HasWeakSheafify (Opens.grothendieckTopology X) (ModuleCat.{w} k)]

/-- On a paracompact Hausdorff open, the ordinary sheafification unit is surjective in
every degree. The comparison with the two plus constructions respects the unit. -/
theorem singularCochainPresheafComplex_X_toSheafify_surjective
    (U : Opens X) [ParacompactSpace U] [T2Space U] (n : ℕ) :
    Function.Surjective
      ((toSheafify (Opens.grothendieckTopology X)
        ((X.singularCochainPresheafComplex R k M).X n)).app (op U)) := by
  let J := Opens.grothendieckTopology X
  let P := (X.singularCochainPresheafComplex R k M).X n
  let e := plusPlusIsoSheafify J (ModuleCat.{w} k) P
  intro y
  obtain ⟨a, ha⟩ := X.singularCochainPresheafComplex_X_toPlusPlus_surjective R k M U n
    (e.inv.app (op U) y)
  obtain ⟨b, hb⟩ := X.singularCochainPresheafComplex_X_toPlus_surjective R k M U n a
  refine ⟨b, ?_⟩
  change (toSheafify J P).app _ b = y
  rw [← toSheafify_plusPlusIsoSheafify_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
  have h : (J.toSheafify P).app (op U) b = e.inv.app (op U) y := by
    change ((J.toPlus P ≫ J.plusMap (J.toPlus P)).app (op U)) b = _
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, GrothendieckTopology.plusMap_toPlus]
    exact (congrArg ((J.toPlus (J.plusObj P)).app (op U)) hb).trans ha
  rw [h]
  exact ConcreteCategory.congr_hom (e.inv_hom_id_app (op U)) y

/-- Singular cochain sheaves are flasque when every open is paracompact and Hausdorff.
Restriction lifts first to a raw cochain, which extends by the presheaf flasqueness theorem. -/
theorem singularCochainSheafComplex_X_isFlasque_of_opens_paracompact
    [T2Space X] (h : ∀ U : Opens X, ParacompactSpace U) (n : ℕ) :
    Sheaf.IsFlasque ((X.singularCochainSheafComplex R k M).X n) := by
  let P := (X.singularCochainPresheafComplex R k M).X n
  let η := toSheafify (Opens.grothendieckTopology X) P
  change Presheaf.IsFlasque (CategoryTheory.sheafify (Opens.grothendieckTopology X) P)
  refine ⟨fun {U V} i ↦ ?_⟩
  have := h V.unop
  have : Epi (η.app V) := (ModuleCat.epi_iff_surjective _).2
    (X.singularCochainPresheafComplex_X_toSheafify_surjective R k M V.unop n)
  exact CategoryTheory.epi_of_epi_fac (η.naturality i).symm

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
