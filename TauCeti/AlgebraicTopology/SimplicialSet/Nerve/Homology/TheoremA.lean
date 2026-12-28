/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Terminal
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import TauCeti.Algebra.Homology.Functor.AsFunctor
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.CostructuredArrow
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.DerivedColimit
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Homotopy
import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Quillen's Theorem A in homology

Let `F : C ⥤ D` be a functor and `R` an object of an abelian category `A` with exact coproducts. If
the nerve of `CostructuredArrow F d`, the category of arrows `F c ⟶ d`, has the homology of a point
with coefficients in `R` for every object `d` of `D`, then `F` induces isomorphisms on the homology
of nerves with coefficients in `R`.

This is the homological form of Quillen's Theorem A. The hypothesis and the conclusion only involve
homology with coefficients in `R`, so it also applies when the nerves of the categories
`CostructuredArrow F d` are not weakly contractible. The form for weak homotopy equivalences is in
`TauCeti.AlgebraicTopology.ClassifyingSpace.Category.TheoremA`.

The proof compares `F` with the identity functor of `D`. The complexes of functors on `D` given by
`d ↦ C(nerve (CostructuredArrow F d); R)` and `d ↦ C(nerve (CostructuredArrow (𝟭 D) d); R)` are
quasi-isomorphic, because both have the homology of a point at every `d`. Their terms are retracts
of coproducts of free functors on objects of `D`, one for each string `x₀ ⟶ ⋯ ⟶ x_q` of `C`, free at
the image of `x_q`. So the terms have no category homology in positive degrees, and the colimit
functor preserves the quasi-isomorphism
(`TauCeti.quasiIso_map_colim_of_isZero_categoryHomology`). The colimits are the chain complexes of
the nerves of `C` and of `D`, by `CategoryTheory.Functor.isColimitNerveCostructuredArrowCocone`.

## Main results

* `CategoryTheory.Functor.quasiIso_chainComplexMap_nerveMap_of_costructuredArrow`: `F` induces a
  quasi-isomorphism of chain complexes of nerves.
* `CategoryTheory.Functor.isIso_homologyMap_nerveMap_of_costructuredArrow`: `F` induces isomorphisms
  on the homology of nerves.

## References

* D. Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in Math.
  341, Springer, 1973, §1, Theorem A, pp. 93–96.
* P. Gabriel and M. Zisman, *Calculus of Fractions and Homotopy Theory* (1967), Appendix II, §3.
-/

public section

noncomputable section

open CategoryTheory Category Limits Opposite Simplicial HomologicalComplex TauCeti

universe u v u' v'

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {A : Type u'} [Category.{v'} A]
  [HasCoproducts.{max u v} A]

local instance (q : ℕ) : HasCoproductsOfShape (ComposableArrows C q) A :=
  inferInstanceAs (HasCoproductsOfShape ((nerve C) _⦋q⦌) A)

local instance (a b : D) : HasCoproductsOfShape (a ⟶ b) A :=
  hasCoproductsOfShape_of_small.{max u v} A _

local instance [Abelian A] : HasColimitsOfShape D A :=
  have := has_colimits_of_hasCoequalizers_and_coproducts.{max u v} (C := A)
  hasColimitsOfShape_of_essentiallySmall.{max u v} D A

namespace CategoryTheory.Functor

section Chains

variable [Preadditive A] (F : C ⥤ D) (R : A)

/-- The chain complexes of the nerves of the categories `CostructuredArrow F d`. -/
private abbrev costructuredArrowChains : D ⥤ ChainComplex A ℕ :=
  CostructuredArrow.functor F ⋙ nerveFunctor ⋙ (SSet.chainComplexFunctor A).obj R

/-- The functor of chains in degree `q` of the nerves of the categories `CostructuredArrow F d`. -/
private def costructuredArrowChainsX (q : ℕ) : D ⥤ A :=
  costructuredArrowChains F R ⋙ HomologicalComplex.eval A _ q

variable {F R} in
/-- The summand `R` of the chains in degree `q` at `d` given by a string of `CostructuredArrow F d`.
-/
private def ιCostructuredArrowChains {q : ℕ} {d : D}
    (s : ComposableArrows (CostructuredArrow F d) q) :
    R ⟶ (costructuredArrowChainsX F R q).obj d :=
  (nerve (CostructuredArrow F d)).ιChainComplex s

variable {F R} in
private lemma costructuredArrowChains_hom_ext {q : ℕ} {d : D} {X : A}
    {φ ψ : (costructuredArrowChainsX F R q).obj d ⟶ X}
    (h : ∀ s : ComposableArrows (CostructuredArrow F d) q,
      ιCostructuredArrowChains s ≫ φ = ιCostructuredArrowChains s ≫ ψ) : φ = ψ :=
  SSet.chainComplex_hom_ext (X := nerve (CostructuredArrow F d)) h

variable {F R} in
@[reassoc]
private lemma ιCostructuredArrowChains_map {q : ℕ} {d d' : D} (f : d ⟶ d')
    (s : ComposableArrows (CostructuredArrow F d) q) :
    ιCostructuredArrowChains s ≫
      (costructuredArrowChainsX F R q).map f =
        ιCostructuredArrowChains (s ⋙ CostructuredArrow.map f) :=
  -- By definition `costructuredArrowChainsX F R q` sends `f` to the map of `q`-chains given by
  -- `nerveMap (CostructuredArrow.map f)`, which composes strings with `CostructuredArrow.map f`.
  SSet.ι_chainComplexMap_f _ _ (nerveMap (CostructuredArrow.map f)) R s

variable {F R} in
/-- A morphism out of the chains in degree `q` at `d`, given on the summands. -/
private def costructuredArrowChainsDesc {q : ℕ} {d : D} {X : A}
    (φ : ComposableArrows (CostructuredArrow F d) q → (R ⟶ X)) :
    (costructuredArrowChainsX F R q).obj d ⟶ X :=
  Cofan.IsColimit.desc ((nerve (CostructuredArrow F d)).isColimitChainComplexXCofan R q) φ

variable {F R} in
@[reassoc]
private lemma ιCostructuredArrowChains_desc {q : ℕ} {d : D} {X : A}
    (φ : ComposableArrows (CostructuredArrow F d) q → (R ⟶ X))
    (s : ComposableArrows (CostructuredArrow F d) q) :
    ιCostructuredArrowChains s ≫ costructuredArrowChainsDesc φ = φ s :=
  Cofan.IsColimit.fac _ _ _

/-- For a string `x₀ ⟶ ⋯ ⟶ x_q` of `C`, the free functor on `R` at the object `F x_q` of `D`. -/
private abbrev freeChains (q : ℕ) (s : ComposableArrows C q) : D ⥤ A :=
  (evaluationLeftAdjoint A (F.obj (s.obj (Fin.last q)))).obj R

/-- The map sending the summand of a string `s` of `CostructuredArrow F d` to the summand of the
free functor of the underlying string of `C` given by the last structure map of `s`. -/
private def costructuredArrowChainsSection (q : ℕ) :
    costructuredArrowChainsX F R q ⟶ ∐ freeChains F R q where
  app d := costructuredArrowChainsDesc fun s ↦
    ιEvaluationLeftAdjoint R (s.obj (Fin.last q)).hom ≫
      (Sigma.ι (freeChains F R q) (s ⋙ CostructuredArrow.proj F d)).app d
  naturality d d' f := by
    refine costructuredArrowChains_hom_ext fun s ↦ ?_
    rw [ιCostructuredArrowChains_map_assoc, ιCostructuredArrowChains_desc,
      ιCostructuredArrowChains_desc_assoc, assoc, ← NatTrans.naturality]
    -- `CostructuredArrow.map f` keeps the underlying string and composes structure maps with `f`.
    exact (ιEvaluationLeftAdjoint_map_assoc R (s.obj (Fin.last q)).hom f _).symm

/-- The map sending the summand of `g : F x_q ⟶ d` in the free functor of a string `x₀ ⟶ ⋯ ⟶ x_q` to
the summand of the string of the arrows `F xᵢ ⟶ F x_q ⟶ d`. -/
private def costructuredArrowChainsRetraction (q : ℕ) :
    ∐ freeChains F R q ⟶ costructuredArrowChainsX F R q :=
  Sigma.desc fun s ↦
    { app d := evaluationLeftAdjointDesc fun g ↦ ιCostructuredArrowChains
        (ComposableArrows.frontCostructuredArrow s F (Fin.last q) ⋙ CostructuredArrow.map g)
      naturality d d' f := by
        refine evaluationLeftAdjoint_hom_ext fun g ↦ ?_
        rw [ιEvaluationLeftAdjoint_map_assoc, ιEvaluationLeftAdjoint_desc,
          ιEvaluationLeftAdjoint_desc_assoc, ιCostructuredArrowChains_map]
        -- `CostructuredArrow.functor F` sends `g` to `CostructuredArrow.map g` by definition.
        exact congrArg _ (congrArg (_ ⋙ ·)
          congr(($((CostructuredArrow.functor F).map_comp g f)).toFunctor)) }

private lemma costructuredArrowChainsSection_comp_retraction (q : ℕ) :
    costructuredArrowChainsSection F R q ≫ costructuredArrowChainsRetraction F R q = 𝟙 _ := by
  ext d
  refine costructuredArrowChains_hom_ext fun s ↦ ?_
  rw [NatTrans.comp_app, costructuredArrowChainsSection, ιCostructuredArrowChains_desc_assoc,
    assoc, costructuredArrowChainsRetraction, ← NatTrans.comp_app, Sigma.ι_comp_desc,
    ιEvaluationLeftAdjoint_desc, NatTrans.id_app, comp_id,
    ComposableArrows.frontCostructuredArrow_last_comp_map F s]

end Chains

variable [Abelian A] (F : C ⥤ D) (R : A)

/-- The terms of the complex of functors `d ↦ C(nerve (CostructuredArrow F d); R)` are retracts of
coproducts of free functors, so they have no category homology in positive degrees. -/
private lemma isZero_categoryHomology_costructuredArrowChains (q n : ℕ) :
    IsZero (categoryHomology ((costructuredArrowChains F R).asHomologicalComplex.X q) (n + 1)) := by
  -- The term in degree `q` is `costructuredArrowChainsX F R q` by definition.
  change IsZero (categoryHomology (costructuredArrowChainsX F R q) (n + 1))
  let r : Retract (costructuredArrowChainsX F R q) (∐ freeChains F R q) :=
    ⟨costructuredArrowChainsSection F R q, costructuredArrowChainsRetraction F R q,
      costructuredArrowChainsSection_comp_retraction F R q⟩
  exact ObjectProperty.prop_of_retract IsZero (r.map (categoryHomologyFunctor D A (n + 1)))
    (isZero_categoryHomology_succ_sigma_evaluationLeftAdjoint _ _ n)

/-- The chains in degree `q` of the nerve of `C` as a cocone under those of the nerves of the
categories `CostructuredArrow F d`. -/
private abbrev costructuredArrowChainsCocone (q : ℕ) :
    Cocone ((costructuredArrowChains F R).asHomologicalComplex.X q) :=
  (HomologicalComplex.eval A _ q).mapCocone
    (((SSet.chainComplexFunctor A).obj R).mapCocone F.nerveCostructuredArrowCocone)

/-- The chains in degree `q` of the nerve of `C` are the colimit of those of the nerves of the
categories `CostructuredArrow F d`. -/
private def isColimitCostructuredArrowChainsCocone (q : ℕ) :
    IsColimit (costructuredArrowChainsCocone F R q) :=
  isColimitOfPreserves _ (isColimitOfPreserves _ F.isColimitNerveCostructuredArrowCocone)

/-- The comparison of the colimit of the chain complexes of the nerves of the categories
`CostructuredArrow F d` with the chain complex of the nerve of `C`. -/
private def colimCostructuredArrowChains :
    ((colim : (D ⥤ A) ⥤ A).mapHomologicalComplex _).obj
      (costructuredArrowChains F R).asHomologicalComplex ⟶ (nerve C).chainComplex R where
  f q := colimit.desc _ (costructuredArrowChainsCocone F R q)
  comm' p q _ := by
    refine colimit.hom_ext fun d ↦ ?_
    -- The terms of the source are by definition the colimits of the functors of `q`-chains, and its
    -- differentials the maps of colimits. The point of the cocone in degree `q` is by definition
    -- the term of the chain complex of `nerve C`.
    refine (colimit.ι_desc_assoc (costructuredArrowChainsCocone F R p) d _).trans ?_
    refine Eq.trans ?_ (colimit.ι_map_assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg _ (colimit.ι_desc (costructuredArrowChainsCocone F R q) d).symm)
    -- By `asHomologicalComplex_d_app` the differential at `d` is that of the chain complex of
    -- `nerve (CostructuredArrow F d)`, and the leg of the cocone at `d` is the chain map given by
    -- `F.nerveCostructuredArrowProj d`, by definition.
    exact (SSet.chainComplexMap (F.nerveCostructuredArrowProj d) R).comm p q

@[reassoc]
private lemma ι_colimCostructuredArrowChains (q : ℕ) (d : D) :
    colimit.ι ((costructuredArrowChains F R).asHomologicalComplex.X q) d ≫
      (colimCostructuredArrowChains F R).f q =
        (SSet.chainComplexMap (F.nerveCostructuredArrowProj d) R).f q :=
  colimit.ι_desc _ _

private instance : IsIso (colimCostructuredArrowChains F R) := by
  have (q : ℕ) : IsIso ((colimCostructuredArrowChains F R).f q) :=
    ((colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitCostructuredArrowChainsCocone F R q)).isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The map of the chain complexes of the categories `CostructuredArrow F d` to those of the
categories `Over d`. -/
private def costructuredArrowChainsMap :
    costructuredArrowChains F R ⟶ costructuredArrowChains (𝟭 D) R :=
  whiskerRight (CostructuredArrow.preFunctor F (𝟭 D))
    (nerveFunctor ⋙ (SSet.chainComplexFunctor A).obj R)

private lemma map_comp_colimCostructuredArrowChains :
    ((colim : (D ⥤ A) ⥤ A).mapHomologicalComplex _).map
        (asHomologicalComplexMap (costructuredArrowChainsMap F R)) ≫
      colimCostructuredArrowChains (𝟭 D) R =
        colimCostructuredArrowChains F R ≫ SSet.chainComplexMap (nerveMap F) R := by
  ext q : 1
  refine colimit.hom_ext fun d ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    colimit.ι_map_assoc, ι_colimCostructuredArrowChains, ι_colimCostructuredArrowChains_assoc]
  -- By `asHomologicalComplexMap_f_app` the first map at `d` is the chain map given by
  -- `CostructuredArrow.pre F (𝟭 D) d`, by definition of `costructuredArrowChainsMap`.
  exact (SSet.chainComplexMap_f_comp _ _ R q).trans
    (congr((SSet.chainComplexMap
      $((𝟭 D).nerveMap_pre_comp_nerveCostructuredArrowProj F d) R).f q).trans
        (SSet.chainComplexMap_f_comp _ _ R q).symm)

variable {F R}

/-- **Quillen's Theorem A in homology**, for chain complexes: if for every object `d` of `D` the
nerve of the category `CostructuredArrow F d` of arrows `F c ⟶ d` has the homology of a point with
coefficients in `R`, then `F` induces a quasi-isomorphism of the chain complexes of nerves with
coefficients in `R`. -/
theorem quasiIso_chainComplexMap_nerveMap_of_costructuredArrow [AB4OfSize.{max u v} A]
    (h : ∀ (d : D) (n : ℕ),
      IsIso (SSet.homologyMap (terminal.from (nerve (CostructuredArrow F d))) R n)) :
    QuasiIso (SSet.chainComplexMap (nerveMap F) R) := by
  have : QuasiIso (asHomologicalComplexMap (costructuredArrowChainsMap F R)) := by
    refine (quasiIso_asHomologicalComplexMap_iff _).2 fun d ↦ ⟨fun n ↦ ?_⟩
    rw [quasiIsoAt_iff_isIso_homologyMap]
    -- Both nerves have the homology of a point; `F ⋙ 𝟭 D` is `F` by definition.
    have : IsIso (SSet.homologyMap (terminal.from (nerve (CostructuredArrow (F ⋙ 𝟭 D) d))) R n) :=
      h d n
    have : IsIso (SSet.homologyMap (terminal.from (nerve (CostructuredArrow (𝟭 D) d))) R n) :=
      CostructuredArrow.mkIdTerminal.isIso_homologyMap_terminal_nerve R n
    have : IsIso (SSet.homologyMap (nerveMap (CostructuredArrow.pre F (𝟭 D) d)) R n) :=
      IsIso.of_isIso_fac_right (SSet.homologyMap_comp_homologyMap_terminal _ R n)
    -- The value of `costructuredArrowChainsMap F R` at `d` is by definition the map of chain
    -- complexes given by `CostructuredArrow.pre F (𝟭 D) d`.
    exact this
  have := quasiIso_map_colim_of_isZero_categoryHomology
    (asHomologicalComplexMap (costructuredArrowChainsMap F R))
    (isZero_categoryHomology_costructuredArrowChains F R)
    (isZero_categoryHomology_costructuredArrowChains (𝟭 D) R)
  rw [← quasiIso_iff_comp_left (colimCostructuredArrowChains F R),
    ← map_comp_colimCostructuredArrowChains]
  infer_instance

/-- **Quillen's Theorem A in homology**: if for every object `d` of `D` the nerve of the category
`CostructuredArrow F d` of arrows `F c ⟶ d` has the homology of a point with coefficients in `R`,
then `F` induces isomorphisms on the homology of nerves with coefficients in `R`. -/
theorem isIso_homologyMap_nerveMap_of_costructuredArrow [AB4OfSize.{max u v} A]
    (h : ∀ (d : D) (n : ℕ),
      IsIso (SSet.homologyMap (terminal.from (nerve (CostructuredArrow F d))) R n)) (n : ℕ) :
    IsIso (SSet.homologyMap (nerveMap F) R n) := by
  have := quasiIso_chainComplexMap_nerveMap_of_costructuredArrow h
  infer_instance

end CategoryTheory.Functor
