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
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Yoneda.Injective
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence
import TauCeti.CategoryTheory.Functor.KanExtension.Opposite

/-!
# Higher inverse limits of morphisms from an exact colimit to an injective object

Let `D : J ⥤ C` be a diagram in an abelian category and let `I` be an injective object of `C`. The
groups `Hom(D j, I)` form an inverse system `Jᵒᵖ ⥤ AddCommGrpCat`. If `J` is small, colimits of
shape `J` are exact in `C`, and `C` has coproducts indexed by the morphisms of `J` with a given
target, then the higher inverse limits of this system vanish. These conditions hold for a small
filtered `J` and a Grothendieck abelian category `C`.

## Main results

* `CategoryTheory.Functor.rightAcyclic_lim_of_isRightKanExtension`: a right Kan extension along
  `L : A ⥤ B` is acyclic for `lim`, if limits over `A` and over each `StructuredArrow Y L` are exact
  and the two functor categories have enough injectives.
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

variable {A B E : Type*} [Category* A] [Category* B] [Category* E] [Abelian E] (L : A ⥤ B)
  [∀ Y, HasLimitsOfShape (StructuredArrow Y L) E]
  [∀ Y, HasExactLimitsOfShape (StructuredArrow Y L) E]

/-- Right Kan extension along `L` preserves epimorphisms if limits over each `StructuredArrow Y L`
are exact. -/
instance Functor.preservesEpimorphisms_ran : (L.ran (H := E)).PreservesEpimorphisms where
  preserves {M N} f hf := by
    have (Y : B) : Epi ((L.ran.map f).app Y) := by
      let φ := whiskerLeft (StructuredArrow.proj Y L) f
      have h : (L.ran.map f).app Y =
          (L.ranObjObjIsoLimit M Y).hom ≫ lim.map φ ≫ (L.ranObjObjIsoLimit N Y).inv := by
        rw [← Category.assoc, Iso.eq_comp_inv]
        refine limit.hom_ext fun g ↦ ?_
        have := NatTrans.congr_app (L.ranCounit.naturality f) g.right
        simp only [comp_map, whiskeringLeft_obj_map, NatTrans.comp_app, whiskerLeft_app,
          id_map] at this
        simp only [Category.assoc, ranObjObjIsoLimit_hom_π, lim_map, limMap_π,
          ranObjObjIsoLimit_hom_π_assoc, φ, whiskerLeft_app]
        rw [← NatTrans.naturality_assoc]
        exact congrArg _ this
      have (k : StructuredArrow Y L) : Epi (φ.app k) := inferInstanceAs (Epi (f.app _))
      have := NatTrans.epi_of_epi_app φ
      exact h ▸ inferInstance
    exact NatTrans.epi_of_epi_app _

/-- A right Kan extension `M` along `L : A ⥤ B` is acyclic for the limit, if limits over `A` and
over each `StructuredArrow Y L` are exact, and `A ⥤ E` and `B ⥤ E` have enough injectives. -/
theorem Functor.rightAcyclic_lim_of_isRightKanExtension [HasLimitsOfShape A E]
    [HasExactLimitsOfShape A E] [HasLimitsOfShape B E] [EnoughInjectives (A ⥤ E)]
    [EnoughInjectives (B ⥤ E)] {M : B ⥤ E} {N : A ⥤ E} (α : L ⋙ M ⟶ N)
    [hM : M.IsRightKanExtension α] : (lim : (B ⥤ E) ⥤ E).rightAcyclic M := by
  let R := L.ran (H := E)
  let adj := L.ranAdjunction E
  have : R.Additive := adj.right_adjoint_additive
  have : PreservesLimits R := adj.rightAdjoint_preservesLimits
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  have : R.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels R
  have : PreservesFiniteColimits (R ⋙ lim) := preservesFiniteColimits_of_natIso L.ranCompLimIso.symm
  have h := rightAcyclic_obj_of_comp R lim (A := N)
    ((R.rightAcyclic_iff N).2 (R.isZero_rightDerived_succ N))
    (((R ⋙ lim).rightAcyclic_iff N).2 ((R ⋙ lim).isZero_rightDerived_succ N))
  exact ObjectProperty.prop_of_iso _ (rightKanExtensionUnique _ (L.ranCounit.app N) M α) h

end RightKanExtension

section Discrete

variable {J : Type w} [Category.{w'} J]

/-- The inclusion of the discrete category on the objects of `J`. -/
private abbrev objIncl (J : Type w) [Category.{w'} J] : Discrete J ⥤ J := Discrete.functor id

/-- The objects of `J` over `j`, as a functor from a discrete category. -/
private abbrev sigmaToCostructuredArrow (j : J) :
    Discrete (Σ i : J, (i ⟶ j)) ⥤ CostructuredArrow (objIncl J) j :=
  Discrete.functor fun p ↦ CostructuredArrow.mk (S := objIncl J) (Y := Discrete.mk p.1) p.2

private instance (j : J) : (sigmaToCostructuredArrow j).IsEquivalence where
  faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  full := ⟨by
    rintro ⟨⟨i, p⟩⟩ ⟨⟨i', p'⟩⟩ f
    obtain rfl : i = i' := Discrete.eq_of_hom f.left
    obtain rfl : p = p' := by
      have h := CostructuredArrow.w f
      rw [show f.left = 𝟙 _ from Subsingleton.elim _ _, Functor.map_id, Category.id_comp] at h
      exact h.symm
    exact ⟨𝟙 _, CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩⟩
  essSurj := ⟨fun X ↦ ⟨⟨⟨X.left.as, X.hom⟩⟩, ⟨CostructuredArrow.isoMk (Iso.refl _)⟩⟩⟩

/-- The objects of `Jᵒᵖ` under `Y`, as the opposite of a discrete category. -/
private noncomputable def sigmaEquivStructuredArrow (Y : Jᵒᵖ) :
    (Discrete (Σ i : J, (i ⟶ Y.unop)))ᵒᵖ ≌ StructuredArrow Y (objIncl J).op :=
  (sigmaToCostructuredArrow Y.unop).asEquivalence.op.trans
    (costructuredArrowOpEquivalence (objIncl J) Y.unop)

private lemma hasExactLimitsOfShape_discrete_op (X : Type*) [Small.{v} X] :
    HasExactLimitsOfShape (Discrete X)ᵒᵖ AddCommGrpCat.{v} :=
  .of_domain_equivalence _ ((Discrete.equivalence (equivShrink X)).symm.trans
    (Discrete.opposite X).symm)

variable [Small.{v} J] [LocallySmall.{v} J]

private instance (Y : Jᵒᵖ) :
    HasLimitsOfShape (StructuredArrow Y (objIncl J).op) AddCommGrpCat.{v} :=
  hasLimitsOfShape_of_equivalence (sigmaEquivStructuredArrow Y)

private instance (Y : Jᵒᵖ) :
    HasExactLimitsOfShape (StructuredArrow Y (objIncl J).op) AddCommGrpCat.{v} :=
  have := hasExactLimitsOfShape_discrete_op.{v} (Σ i : J, (i ⟶ Y.unop))
  .of_domain_equivalence _ (sigmaEquivStructuredArrow Y)

end Discrete

variable {J : Type w} [Category.{w'} J] {C : Type u} [Category.{v} C]

private lemma preservesLimitsOfShape_preadditiveYoneda_obj [Preadditive C] (I : C) (K : Type*)
    [Category* K] [EssentiallySmall.{v} K] : PreservesLimitsOfShape K (preadditiveYoneda.obj I) :=
  preservesLimitsOfShape_of_equiv (equivSmallModel.{v} K).symm _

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
  have := (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj I).1 ‹_›
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (preadditiveYoneda.obj I)
  have := Functor.preservesFiniteColimits_of_preservesHomology (preadditiveYoneda.obj I)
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
  let Φ := homDiagram I J
  let e (D : J ⥤ C) := (isLimitOfPreserves G (colimit.isColimit D).op).conePointUniqueUpToIso
    (limit.isLimit (Φ.obj (op D)))
  have he (D : J ⥤ C) (j : Jᵒᵖ) : (e D).hom ≫ limit.π (Φ.obj (op D)) j =
      G.map (colimit.ι D j.unop).op :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ (limit.isLimit (Φ.obj (op D))) j
  have h : lim.map (Φ.map f.op) = (e P).inv ≫ G.map (colim.map f).op ≫ (e K).hom := by
    rw [Iso.eq_inv_comp]
    refine limit.hom_ext fun j ↦ ?_
    simp only [lim_map, Category.assoc, limMap_π]
    rw [reassoc_of% (he P j), he K j]
    simp [← Functor.map_comp, ← op_comp, G, Φ]
  have := (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj I).1 ‹_›
  have : Epi (G.map (colim.map f).op) := inferInstance
  exact h ▸ inferInstance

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
    hasColimitsOfShape_of_equivalence (sigmaToCostructuredArrow j).asEquivalence
  let p := ((objIncl J).lanAdjunction C).counit.app D
  have (j : J) : Epi (p.app j) := epi_of_epi_fac
    ((objIncl J).lanUnit_app_app_lanAdjunction_counit_app_app D ⟨j⟩)
  have : Epi p := NatTrans.epi_of_epi_app p
  refine ⟨.mk (kernel.ι p) p (kernel.condition p),
    .mk' (ShortComplex.exact_kernel p) inferInstance inferInstance, rfl, ?_⟩
  have (Y : Jᵒᵖ) : PreservesLimitsOfShape (StructuredArrow Y (objIncl J).op)
      (preadditiveYoneda.obj I) :=
    have := (essentiallySmall_congr (sigmaEquivStructuredArrow Y)).1 inferInstance
    preservesLimitsOfShape_preadditiveYoneda_obj I _
  have h := (((objIncl J).isPointwiseLeftKanExtensionLeftKanExtensionUnit
    (objIncl J ⋙ D)).op.postcompose (preadditiveYoneda.obj I)).isRightKanExtension
  have := hasExactLimitsOfShape_discrete_op.{v} J
  exact Functor.rightAcyclic_lim_of_isRightKanExtension _ _ (hM := h)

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
