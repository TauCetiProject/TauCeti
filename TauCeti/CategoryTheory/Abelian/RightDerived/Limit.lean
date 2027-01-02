/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import TauCeti.CategoryTheory.Abelian.RightDerived.Acyclic
public import TauCeti.CategoryTheory.Preadditive.FunctorCategory
public import TauCeti.CategoryTheory.Preadditive.Injective.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Injective.Basic
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Yoneda.Injective
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import TauCeti.Algebra.Category.Grp.AB
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence
import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Opposite
import TauCeti.CategoryTheory.Comma.StructuredArrow.Discrete
import TauCeti.CategoryTheory.Functor.KanExtension.EpiMono
import TauCeti.CategoryTheory.Functor.KanExtension.Opposite
import TauCeti.CategoryTheory.Preadditive.Yoneda

/-!
# Higher inverse limits of morphisms from an exact colimit to an injective object

Let `D : J ⥤ C` be a diagram in an abelian category and let `I` be an injective object of `C`. The
groups `Hom(D j, I)` form an inverse system `Jᵒᵖ ⥤ AddCommGrpCat`. If `J` is small, colimits of
shape `J` are exact in `C`, and `C` has coproducts indexed by the morphisms of `J` with a given
target, then the higher inverse limits of this system vanish. These conditions hold for a small
filtered `J` and a Grothendieck abelian category `C`.

## Main results

* `CategoryTheory.Functor.rightAcyclic_lim_of_isRightKanExtension`: a right Kan extension along
  `L : A ⥤ B` of a functor acyclic for `lim` is acyclic for `lim`, if limits over each
  `StructuredArrow Y L` are exact and the two functor categories have enough injectives.
* `CategoryTheory.Functor.rightAcyclic_lim_op_comp_preadditiveYoneda_obj`: the inverse system
  `j ↦ Hom(D j, I)` is acyclic for `lim`, under the conditions above.

## References

* C. A. Weibel, *An introduction to homological algebra*, §3.5 (the case of towers).
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Prop. VII.1.6.
-/

public section

open CategoryTheory Limits Opposite

universe w w' v u

namespace CategoryTheory

section RightKanExtension

variable {A B E : Type*} [Category* A] [Category* B] [Category* E] [Abelian E]

/-- Let `M` be a right Kan extension of `N` along `L : A ⥤ B`. If `N` is acyclic for the limit, then
`M` is acyclic for the limit, provided that limits over each `StructuredArrow Y L` are exact, and
that `A ⥤ E` and `B ⥤ E` have enough injectives. -/
theorem Functor.rightAcyclic_lim_of_isRightKanExtension (L : A ⥤ B)
    [∀ Y, HasLimitsOfShape (StructuredArrow Y L) E]
    [∀ Y, HasExactLimitsOfShape (StructuredArrow Y L) E] [HasLimitsOfShape A E]
    [HasLimitsOfShape B E] [EnoughInjectives (A ⥤ E)] [EnoughInjectives (B ⥤ E)]
    {M : B ⥤ E} {N : A ⥤ E} (α : L ⋙ M ⟶ N) [hM : M.IsRightKanExtension α]
    (hN : (lim : (A ⥤ E) ⥤ E).rightAcyclic N) : (lim : (B ⥤ E) ⥤ E).rightAcyclic M := by
  rw [Functor.rightAcyclic_iff] at hN
  let R := L.ran (H := E)
  let adj := L.ranAdjunction E
  have : R.Additive := adj.right_adjoint_additive
  have : PreservesLimits R := adj.rightAdjoint_preservesLimits
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  have : R.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels R
  have h := rightAcyclic_obj_of_comp R lim (A := N)
    ((R.rightAcyclic_iff N).2 (R.isZero_rightDerived_succ N))
    (((R ⋙ lim).rightAcyclic_iff N).2 fun q ↦
      (hN q).of_iso ((NatIso.rightDerived L.ranCompLimIso (q + 1)).app N))
  exact ObjectProperty.prop_of_iso _ (rightKanExtensionUnique _ (L.ranCounit.app N) M α) h

end RightKanExtension

section Discrete

variable {J : Type w} [Category.{w'} J]

/-- The inclusion of the discrete category on the objects of `J`. -/
private abbrev objIncl (J : Type w) [Category.{w'} J] : Discrete J ⥤ J := Discrete.functor id

variable [Small.{v} J] [LocallySmall.{v} J]

private instance (Y : Jᵒᵖ) :
    HasExactLimitsOfShape (StructuredArrow Y (objIncl J).op) AddCommGrpCat.{v} :=
  .of_domain_equivalence _ (Discrete.sigmaEquivalenceStructuredArrowOp id Y)

end Discrete

variable {J : Type w} [Category.{w'} J] {C : Type u} [Category.{v} C]

variable [Abelian C] (I : C)

/-- The functor which sends a diagram `D` to the inverse system `j ↦ Hom(D j, I)`. -/
private abbrev homDiagram (J : Type w) [Category.{w'} J] :
    (J ⥤ C)ᵒᵖ ⥤ Jᵒᵖ ⥤ AddCommGrpCat.{v} :=
  Functor.opHom J C ⋙ (Functor.whiskeringRight _ _ _).obj (preadditiveYoneda.obj I)

private instance : (homDiagram I J).PreservesZeroMorphisms where
  map_zero _ _ := by ext; simp

variable [Injective I]

private lemma shortExact_homDiagram {S : ShortComplex (J ⥤ C)} (hS : S.ShortExact) :
    (S.op.map (homDiagram I J)).ShortExact := by
  have : PreservesFiniteColimits (preadditiveYoneda.obj I) := by
    rw [preadditiveYoneda_obj]
    infer_instance
  have : (Functor.opHom J C).IsEquivalence := (Functor.opUnopEquiv J C).isEquivalence_functor
  have : PreservesFiniteLimits (homDiagram I J) := ⟨fun _ _ _ ↦ inferInstance⟩
  have : PreservesFiniteColimits (homDiagram I J) := ⟨fun _ _ _ ↦ inferInstance⟩
  exact hS.op.map_of_exact _

variable [Small.{v} J] [LocallySmall.{v} J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

/-- A compatible family of morphisms `K j ⟶ I` extends along a monomorphism `K ⟶ P`. -/
private lemma epi_lim_map_homDiagram {K P : J ⥤ C} (f : K ⟶ P) [Mono f] :
    Epi (lim.map ((homDiagram I J).map f.op)) := by
  let G := preadditiveYoneda.obj I
  have := preservesLimitsOfShape_preadditiveYoneda_obj I Jᵒᵖ
  have : HasColimitsOfShape Jᵒᵖᵒᵖ C := hasColimitsOfShape_of_equivalence (opOpEquivalence J).symm
  have : HasExactColimitsOfShape Jᵒᵖᵒᵖ C := .of_domain_equivalence C (opOpEquivalence J).symm
  have := hasExactLimitsOfShape_opposite C Jᵒᵖ
  have := (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj I).1 ‹_›
  have : ((Functor.whiskeringRight Jᵒᵖ _ _).obj G ⋙ lim).PreservesEpimorphisms :=
    .of_iso (preservesLimitNatIso (J := Jᵒᵖ) G)
  have : (Functor.opHom J C).IsEquivalence := (Functor.opUnopEquiv J C).isEquivalence_functor
  exact ((Functor.whiskeringRight Jᵒᵖ _ _).obj G ⋙ lim).map_epi ((Functor.opHom J C).map f.op)

variable [∀ j : J, HasCoproductsOfShape (Σ i : J, (i ⟶ j)) C]

omit [Injective I] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] in
/-- There is a short exact sequence of diagrams `0 ⟶ K ⟶ P ⟶ D ⟶ 0` such that the inverse system
`j ↦ Hom(P j, I)` is acyclic for the limit. -/
private lemma exists_shortExact_rightAcyclic (D : J ⥤ C) :
    ∃ S : ShortComplex (J ⥤ C), S.ShortExact ∧ S.X₃ = D ∧
      (lim : (Jᵒᵖ ⥤ AddCommGrpCat.{v}) ⥤ AddCommGrpCat.{v}).rightAcyclic
        (S.X₂.op ⋙ preadditiveYoneda.obj I) := by
  -- `P` is the left Kan extension of the family of objects of `D`.
  have (j : J) : HasColimitsOfShape (CostructuredArrow (objIncl J) j) C :=
    hasColimitsOfShape_of_equivalence (J := Discrete (Σ i : J, (i ⟶ j)))
      (Discrete.sigmaEquivalenceCostructuredArrow id j)
  let p := ((objIncl J).lanAdjunction C).counit.app D
  have (j : J) : Epi (p.app j) := epi_of_epi_fac
    ((objIncl J).lanUnit_app_app_lanAdjunction_counit_app_app D ⟨j⟩)
  have : Epi p := NatTrans.epi_of_epi_app p
  refine ⟨.mk (kernel.ι p) p (kernel.condition p),
    .mk' (ShortComplex.exact_kernel p) inferInstance inferInstance, rfl, ?_⟩
  have (Y : Jᵒᵖ) : PreservesLimitsOfShape (StructuredArrow Y (objIncl J).op)
      (preadditiveYoneda.obj I) := preservesLimitsOfShape_preadditiveYoneda_obj I _
  have h := ((Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _
    ((objIncl J).lanUnit.app (objIncl J ⋙ D))).op.postcompose
      (preadditiveYoneda.obj I)).isRightKanExtension
  have : HasExactLimitsOfShape (Discrete J)ᵒᵖ AddCommGrpCat.{v} :=
    .of_domain_equivalence _ (Discrete.opposite J).symm
  exact Functor.rightAcyclic_lim_of_isRightKanExtension _ _ (hM := h)
    ((Functor.rightAcyclic_iff _ _).2 (Functor.isZero_rightDerived_succ _ _))

/-- **Higher inverse limits of `Hom(D j, I)` vanish.** Let `I` be an injective object of an abelian
category `C`, and let `J` be a category which is small relative to the morphisms of `C`. Suppose
that colimits of shape `J` are exact in `C`, and that `C` has coproducts indexed by the morphisms of
`J` with target `j`, for each `j`. Then, for every diagram `D : J ⥤ C`, the inverse system
`j ↦ Hom(D j, I)` of abelian groups is acyclic for the limit functor. -/
theorem Functor.rightAcyclic_lim_op_comp_preadditiveYoneda_obj
    (D : J ⥤ C) : (lim : (Jᵒᵖ ⥤ AddCommGrpCat.{v}) ⥤ AddCommGrpCat.{v}).rightAcyclic
      (D.op ⋙ preadditiveYoneda.obj I) := by
  refine (Functor.rightAcyclic_iff _ _).2 fun q ↦ ?_
  induction q generalizing D with
  | zero =>
    obtain ⟨S, hS, rfl, hP⟩ := exists_shortExact_rightAcyclic I D
    rw [Functor.rightAcyclic_iff] at hP
    have := hS.mono_f
    have : Epi (lim.map (S.op.map (homDiagram I J)).g) := epi_lim_map_homDiagram I S.f
    exact (isZero_cokernel_of_epi _).of_iso
      (lim.rightDerivedOneIsoCokernelOfIsZero (shortExact_homDiagram I hS) (hP 0))
  | succ q ih =>
    obtain ⟨S, hS, rfl, hP⟩ := exists_shortExact_rightAcyclic I D
    rw [Functor.rightAcyclic_iff] at hP
    exact (ih S.X₁).of_iso (lim.rightDerivedδIso (shortExact_homDiagram I hS) (q + 1) (q + 2) rfl
      (hP q) (hP (q + 1))).symm

end CategoryTheory
