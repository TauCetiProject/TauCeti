/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.Algebra.Homology.Functor.AsFunctor
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import Mathlib.Algebra.Homology.Single
import TauCeti.Algebra.Homology.Adjunction
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic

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
this augmentation has zero coboundary. Compatible raw cochains on a covering sieve have a global
extension, and every first-plus cochain has a raw representative on the whole open set. Hence the
first-plus presheaves are flasque. These constructions alone do not assert exactness or
flasqueness of the sheafification on arbitrary spaces.

## References

The presheaf complex, its constant-coefficient augmentation, sheafification and surjectivity
of restrictions and first-plus descent are adapted from Paul-Lez/HodgeConjecture:

* [Cochain.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Singular/Sheaf/Cochain.lean)
* [CochainDescent.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainDescent.lean)
* [CochainFlasque.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainFlasque.lean)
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

end Sheafification

/-- A raw singular cochain on a smaller open extends to the larger open in each degree. -/
theorem singularCochainPresheafComplex_X_map_surjective {U V : Opens X} (i : U ⟶ V) (n : ℕ) :
    Function.Surjective (((X.singularCochainPresheafComplex R k M).X n).map i.op) := by
  let f := (Opens.toTopCat X).map i
  have : Mono f := (TopCat.mono_iff_injective f).2 (Set.inclusion_injective i.le)
  have : Mono (TopCat.toSSet.map f) := Functor.map_mono _ _
  -- Regard the monomorphism of simplicial sets as a pair and use its degreewise splitting.
  have hs : IsSplitMono ((SSet.chainComplexMap (TopCat.toSSet.map f) R).f n) :=
    inferInstanceAs (IsSplitMono
      ((SSet.chainComplexMap (SSetPair.of (TopCat.toSSet.map f)).hom R).f n))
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

private lemma exists_singularSimplex_inf_of_eq {X : TopCat.{u}} {U A B : Opens X}
    (i : A ⟶ U) (j : B ⟶ U) (n : ℕ)
    (s : (toSSet.obj ((Opens.toTopCat X).obj A)) _⦋n⦌)
    (t : (toSSet.obj ((Opens.toTopCat X).obj B)) _⦋n⦌)
    (h : (toSSet.map ((Opens.toTopCat X).map i)).app _ s =
      (toSSet.map ((Opens.toTopCat X).map j)).app _ t) :
    ∃ r : (toSSet.obj ((Opens.toTopCat X).obj (A ⊓ B))) _⦋n⦌,
      (toSSet.map ((Opens.toTopCat X).map (homOfLE inf_le_left))).app _ r = s ∧
        (toSSet.map ((Opens.toTopCat X).map (homOfLE inf_le_right))).app _ r = t := by
  -- Singular simplices are continuous maps; compare their underlying points in X.
  let m := op (SimplexCategory.mk n)
  let fs := ((Opens.toTopCat X).obj A).toSSetObjEquiv m s
  let ft := ((Opens.toTopCat X).obj B).toSSetObjEquiv m t
  have hst : ∀ z, (fs z).val = (ft z).val := fun z ↦
    congrArg Subtype.val (congrArg (fun q ↦ ((Opens.toTopCat X).obj U).toSSetObjEquiv m q z) h)
  let f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), (Opens.toTopCat X).obj (A ⊓ B)) :=
    ⟨fun z ↦ ⟨(fs z).val, (fs z).property, by rw [hst z]; exact (ft z).property⟩,
      Continuous.subtype_mk (continuous_subtypeVal.comp fs.continuous) _⟩
  let r := (((Opens.toTopCat X).obj (A ⊓ B)).toSSetObjEquiv m).symm f
  refine ⟨r, ?_, ?_⟩
  · apply (((Opens.toTopCat X).obj A).toSSetObjEquiv m).injective
    ext z
    rfl
  · apply (((Opens.toTopCat X).obj B).toSSetObjEquiv m).injective
    ext z
    apply Subtype.ext
    exact hst z

section Descent

variable {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  (X : TopCat.{u}) (R : C) (k : Type r) [Ring k] [Linear k C] (M : C)

/-- A matching family of singular cochains on a covering sieve extends to a cochain on the
covered open. The extension need not be unique: simplices crossing several cover members
can receive arbitrary components. -/
theorem singularCochainPresheaf_exists_extension {U : Opens X}
    (S : (Opens.grothendieckTopology X).Cover U) (n : ℕ)
    (x : Meq ((X.singularCochainPresheafComplex R k M).X n) S) :
    ∃ φ : ((X.singularCochainPresheafComplex R k M).X n).obj (op U),
      ∀ I : S.Arrow, ((X.singularCochainPresheafComplex R k M).X n).map I.f.op φ = x I := by
  classical
  let f : (Σ I : S.Arrow, (toSSet.obj ((Opens.toTopCat X).obj I.Y)) _⦋n⦌) →
      (toSSet.obj ((Opens.toTopCat X).obj U)) _⦋n⦌ := fun a ↦
    (toSSet.map ((Opens.toTopCat X).map a.1.f)).app _ a.2
  let g : (Σ I : S.Arrow, (toSSet.obj ((Opens.toTopCat X).obj I.Y)) _⦋n⦌) → (R ⟶ M) := fun a ↦
    TauCeti.cochainComponentsLinearEquiv k (toSSet.obj ((Opens.toTopCat X).obj a.1.Y)) R M n
      (X.singularCochainPresheafSectionEquiv R k M a.1.Y n (x a.1)) a.2
  have hg : g.FactorsThrough f := by
    intro a b hab
    obtain ⟨t, hta, htb⟩ := exists_singularSimplex_inf_of_eq a.1.f b.1.f n a.2 b.2 hab
    let rel : S.Relation := GrothendieckTopology.Cover.Relation.mk'
      { Z := a.1.Y ⊓ b.1.Y
        g₁ := homOfLE inf_le_left
        g₂ := homOfLE inf_le_right }
    have hrel :
        ((X.singularCochainPresheafComplex R k M).X n).map
            (homOfLE inf_le_left).op (x a.1) =
          ((X.singularCochainPresheafComplex R k M).X n).map
            (homOfLE inf_le_right).op (x b.1) := x.condition rel
    have hx := congrArg
      (fun φ ↦ TauCeti.cochainComponentsLinearEquiv k
        (toSSet.obj ((Opens.toTopCat X).obj (a.1.Y ⊓ b.1.Y))) R M n
          (X.singularCochainPresheafSectionEquiv R k M _ n φ) t) hrel
    dsimp only [g]
    simpa only [singularCochainPresheafComplex_X_map_apply,
      TauCeti.cochainComponentsLinearEquiv_apply, SSet.ι_chainComplexMap_f_assoc,
      hta, htb] using hx
  obtain ⟨v, hv⟩ := (Function.factorsThrough_iff g).mp hg
  let φ := (X.singularCochainPresheafSectionEquiv R k M U n).symm
    ((TauCeti.cochainComponentsLinearEquiv k (toSSet.obj ((Opens.toTopCat X).obj U)) R M n).symm v)
  refine ⟨φ, fun I ↦ ?_⟩
  apply (X.singularCochainPresheafSectionEquiv R k M I.Y n).injective
  apply (TauCeti.cochainComponentsLinearEquiv k
    (toSSet.obj ((Opens.toTopCat X).obj I.Y)) R M n).injective
  funext σ
  dsimp only [φ]
  rw [singularCochainPresheafComplex_X_map_apply,
    TauCeti.cochainComponentsLinearEquiv_apply, LinearEquiv.apply_symm_apply,
    SSet.ι_chainComplexMap_f_assoc,
    TauCeti.ιChainComplex_cochainComponentsLinearEquiv_symm_apply]
  have h := (congrFun hv ⟨I, σ⟩).symm
  dsimp only [g, f, Function.comp_apply] at h
  simpa only [TauCeti.cochainComponentsLinearEquiv_apply] using h

section Plus

variable [UnivLE.{u, w}]

local instance : CategoryTheory.Limits.HasLimitsOfSize.{u, u} (ModuleCat.{w} k) :=
  ModuleCat.hasLimitsOfSize

-- Factor the forgetful functor through additive groups to preserve arbitrary scalar universes.
local instance (U : Opens X) :
    CategoryTheory.Limits.PreservesColimitsOfShape
      ((Opens.grothendieckTopology X).Cover U)ᵒᵖ (forget (ModuleCat.{w} k)) := by
  have : CategoryTheory.Limits.PreservesFilteredColimitsOfSize.{u, u}
      (forget AddCommGrpCat.{w}) :=
    CategoryTheory.Limits.preservesFilteredColimitsOfSize_of_univLE.{w, w} _
  exact inferInstanceAs (CategoryTheory.Limits.PreservesColimitsOfShape
    ((Opens.grothendieckTopology X).Cover U)ᵒᵖ
    (forget₂ (ModuleCat.{w} k) AddCommGrpCat.{w} ⋙ forget AddCommGrpCat.{w}))

/-- Every section of the first plus construction has one raw singular cochain representative
on the whole open set. -/
theorem singularCochainPresheaf_toPlus_surjective (U : Opens X) (n : ℕ) :
    Function.Surjective
      (((Opens.grothendieckTopology X).toPlus
        ((X.singularCochainPresheafComplex R k M).X n)).app (op U)) := by
  intro y
  obtain ⟨S, x, rfl⟩ := GrothendieckTopology.Plus.exists_rep y
  obtain ⟨φ, hφ⟩ := X.singularCochainPresheaf_exists_extension R k M S n x
  refine ⟨φ, ?_⟩
  rw [GrothendieckTopology.Plus.toPlus_mk S φ]
  congr 1
  apply Meq.ext
  exact hφ

/-- Every first-plus singular-cochain presheaf is flasque. This is a statement about the
separated presheaf and does not assert flasqueness after sheafification. -/
instance singularCochainPresheafComplex_X_plus_isFlasque (n : ℕ) :
    Presheaf.IsFlasque ((Opens.grothendieckTopology X).plusObj
      ((X.singularCochainPresheafComplex R k M).X n)) where
  epi {U V} i := by
    have : Epi (((Opens.grothendieckTopology X).toPlus
        ((X.singularCochainPresheafComplex R k M).X n)).app V) :=
      (ModuleCat.epi_iff_surjective _).2
        (X.singularCochainPresheaf_toPlus_surjective R k M V.unop n)
    exact CategoryTheory.epi_of_epi_fac
      (((Opens.grothendieckTopology X).toPlus
        ((X.singularCochainPresheafComplex R k M).X n)).naturality i).symm

end Plus

end Descent

end TopCat
