/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.FullSubcategory
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Comod
public import TauCeti.CategoryTheory.Monoidal.Comod.Exhaustion
public import TauCeti.CategoryTheory.Monoidal.Comon.Colimits
public import TauCeti.CategoryTheory.Monoidal.Opposite

/-!
# Relative reconstruction from a representable exhaustion

Let a monoidal category `A` act on `M`, and let `F : M ⥤ A` be a lax left-linear functor. Suppose
that `M` is the union of an increasing family of full subcategories `P j`, stable under the action,
such that the restriction of `F` to `P j` is represented by an object `m j` of `P j`, in the
`A`-enriched sense, and that `F.obj (m j)` has a right dual. The objects `F.obj (m j)` are then
monoids, the internal endomorphisms of `m j`; by the Yoneda lemma there are transition morphisms
`m k ⟶ m j` for `j ≤ k`, so that the duals of the `F.obj (m j)` form a directed system of comonoids.

Let `ι : A ⥤ D` be a fully faithful strong monoidal functor, such as the inclusion of `A` in its
category of ind-objects, and let `H` be the colimit of this system in `D`. This file constructs a
functor from `M` to right `H`-comodules in `D` with underlying functor `F ⋙ ι`, and shows that it is
an equivalence onto the right `H`-comodules whose underlying object comes from `A`, when `F`
satisfies the monadicity hypotheses on each `P j`, the objects of `A` are finitely presentable in
`D`, and the tensor product of `D` commutes with the colimits in question.

This is the reconstruction of the coalgebra in the relative Tannakian theorem of Fargues and
Scholze. The multiplication and the antipode of `H`, which come from a tensor structure on `M`, are
not treated here.

As in `TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Comod`, right comodules over `H` in `D`
are the objects of `TauCeti.Comod Dᴹᵒᵖ (mop H)`.

## Main definitions and results

All names are in the namespace `CategoryTheory.MonoidalCategory.MonoidalLeftAction`.

* `RepresentableExhaustion`: the data of the subcategories `P j` and of the representing objects.
* `RepresentableExhaustion.transition`: the morphism `m k ⟶ m j`, characterized by
  `RepresentableExhaustion.internalEndOne_comp_map_transition`.
* `RepresentableExhaustion.endDual`: the directed system of comonoids.
* `RepresentableExhaustion.toComod`: the functor to comodules over a colimit of the system.
* `RepresentableExhaustion.isEquivalence_lift_toComod`: the reconstruction theorem.
* `RepresentableExhaustion.equivalenceComod`: the resulting equivalence, over the colimit comonoid.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VI.10.2 and its proof.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.9–7.10.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalOpposite TauCeti Functor.LaxLeftLinear
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction A M]

/-- Let `A` act on `M`, and let `F : M ⥤ A` be a lax left-linear functor. A representable exhaustion
of `M` is an increasing family of full subcategories `P j` with union `M`, stable under the action,
such that `F` is represented on `P j` by an object `obj j`, as an `A`-enriched functor, together
with a right dual of the object `F.obj (obj j).obj` of internal endomorphisms. -/
structure RepresentableExhaustion (F : M ⥤ A) [F.LaxLeftLinear A] (J : Type w) [Preorder J] where
  /-- The full subcategories exhausting `M`. -/
  P : J → ObjectProperty M
  [isStable (j : J) : (P j).IsStableUnderLeftAction A]
  /-- The subcategories increase with `j`. -/
  monotone : Monotone P
  /-- Every object of `M` lies in one of the subcategories. -/
  exists_mem (X : M) : ∃ j, P j X
  /-- The object of `P j` representing the restriction of `F`. -/
  obj (j : J) : (P j).FullSubcategory
  /-- The restriction of `F` to `P j` is the internal Hom out of `obj j`. -/
  adj (j : J) : actionRight A (obj j) ⊣ (P j).ι ⋙ F
  /-- The representation is compatible with the action: the comparison between tensoring an internal
  Hom and acting on its target is the lineator of `F`. -/
  tensorStrength (j : J) (X : A) (Y : (P j).FullSubcategory) :
    internalHomTensorStrength (adj j) X Y = μₗ F X Y.obj
  /-- The right dual of the internal endomorphism object `F.obj (obj j).obj`. -/
  dual (j : J) : A
  /-- The duality between `F.obj (obj j).obj` and `dual j`. -/
  pairing (j : J) : ExactPairing (F.obj (obj j).obj) (dual j)

namespace RepresentableExhaustion

variable {F : M ⥤ A} [F.LaxLeftLinear A] {J : Type w} [Preorder J]
  (E : RepresentableExhaustion F J)

attribute [instance] isStable

section Transition

variable {i j : J} (h : i ≤ j)

/-- The restriction of `F` to `E.P i` is that of the restriction of `F` to `E.P j`. -/
private def restrictHom : (E.P i).ι ⋙ F ⟶ ObjectProperty.ιOfLE (E.monotone h) ⋙ (E.P j).ι ⋙ F where
  app Y := 𝟙 (F.obj Y.obj)
  naturality _ _ f := (Category.comp_id (F.map f.hom)).trans (Category.id_comp (F.map f.hom)).symm

/-- The transition morphism `E.obj j ⟶ E.obj i` between the representing objects, for `i ≤ j`: it
corresponds to the inclusion of `E.P i` in `E.P j`, by the Yoneda lemma for internal Homs. -/
noncomputable def transition : E.obj j ⟶ (ObjectProperty.ιOfLE (E.monotone h)).obj (E.obj i) :=
  internalHomMapPoint (E.adj i) (E.adj j) (E.restrictHom h)

private theorem internalHomMap_transition :
    internalHomMap (E.adj i) (E.adj j) (E.transition h) = E.restrictHom h :=
  internalHomMap_internalHomMapPoint _ _ _ fun X => by
    rw [E.tensorStrength, E.tensorStrength]
    simp [restrictHom]

/-- The transition morphism is the one which preserves the units of the internal endomorphism
objects. -/
@[reassoc (attr := simp)]
theorem internalEndOne_comp_map_transition :
    internalEndOne (E.adj j) ≫ F.map (E.transition h).hom = internalEndOne (E.adj i) := by
  have := internalEndOne_comp_internalHomMap (E.adj i) (E.adj j) (E.transition h)
  rw [E.internalHomMap_transition h] at this
  exact this.symm.trans (Category.comp_id _)

/-- Morphisms out of `E.obj j` in the `j`-th subcategory agree when they agree on the unit. -/
private theorem obj_hom_ext {Y : (E.P j).FullSubcategory} {f g : E.obj j ⟶ Y}
    (h : internalEndOne (E.adj j) ≫ F.map f.hom = internalEndOne (E.adj j) ≫ F.map g.hom) :
    f = g :=
  hom_ext_of_internalEndOne_comp (E.adj j) h

/-- The transition morphism for `j ≤ j` is the identity. -/
@[simp]
theorem transition_refl_hom (j : J) : (E.transition (le_refl j)).hom = 𝟙 (E.obj j).obj :=
  congrArg (E.P j).ι.map (E.obj_hom_ext (f := E.transition (le_refl j)) (g := 𝟙 (E.obj j)) <| by
    rw [E.internalEndOne_comp_map_transition]
    exact ((congrArg _ (F.map_id _)).trans (Category.comp_id _)).symm)

/-- The transition morphisms compose. -/
theorem transition_trans_hom {k : J} (h' : j ≤ k) :
    (E.transition (h.trans h')).hom = (E.transition h').hom ≫ (E.transition h).hom :=
  congrArg (E.P k).ι.map (E.obj_hom_ext (f := E.transition (h.trans h'))
    (g := E.transition h' ≫ (ObjectProperty.ιOfLE (E.monotone h')).map (E.transition h)) <| by
      rw [E.internalEndOne_comp_map_transition]
      refine Eq.symm (Eq.trans (congrArg _ (F.map_comp (E.transition h').hom _)) ?_)
      rw [E.internalEndOne_comp_map_transition_assoc]
      exact E.internalEndOne_comp_map_transition h)

/-- The comparison of internal Homs defined by the transition morphism is invertible: its components
are identities. -/
instance isIso_internalHomMap_transition :
    IsIso (internalHomMap (E.adj i) (E.adj j) (E.transition h)) := by
  have (Y : (E.P i).FullSubcategory) : IsIso ((E.restrictHom h).app Y) :=
    inferInstanceAs (IsIso (𝟙 (F.obj Y.obj)))
  rw [E.internalHomMap_transition]
  exact NatIso.isIso_of_isIso_app _

/-- The transition morphism between the internal endomorphism objects is the image under `F` of the
transition morphism between the representing objects. -/
@[simp]
theorem internalEndTransition_transition :
    internalEndTransition (E.adj i) (E.adj j) (E.transition h) = F.map (E.transition h).hom := by
  rw [← cancel_mono ((internalHomMap (E.adj i) (E.adj j) (E.transition h)).app (E.obj i)),
    internalEndTransition_comp_internalHomMap, E.internalHomMap_transition h]
  exact (Category.comp_id _).symm

/-- The dual transition morphism is the mate of the image of the transition morphism. -/
private theorem internalEndDualTransition_transition :
    internalEndDualTransition (E.adj i) (E.adj j) (E.transition h) (E.pairing i) (E.pairing j) =
      (@MonoidalOpposite.exactPairing A _ _ _ _ (E.pairing j)).leftMate
        (@MonoidalOpposite.exactPairing A _ _ _ _ (E.pairing i))
        (F.map (E.transition h).hom).mop := by
  rw [internalEndDualTransition_def, E.internalEndTransition_transition]
  rfl

end Transition

/-- The right duals of the internal endomorphism objects `F.obj (E.obj j).obj`, as a directed system
of comonoids. -/
@[expose, simps! obj_X map_hom]
noncomputable def endDual : J ⥤ Comon Aᴹᵒᵖ where
  obj j :=
    letI := internalEndDualComonObj (E.adj j) (E.pairing j)
    { X := mop (E.dual j) }
  map {i j} f :=
    letI := internalEndDualComonObj (E.adj i) (E.pairing i)
    letI := internalEndDualComonObj (E.adj j) (E.pairing j)
    { hom := internalEndDualTransition (E.adj i) (E.adj j) (E.transition (leOfHom f))
        (E.pairing i) (E.pairing j) }
  map_id j := by
    refine Comon.Hom.ext ((E.internalEndDualTransition_transition (le_refl j)).trans ?_)
    rw [E.transition_refl_hom, F.map_id]
    exact ExactPairing.leftMate_id _
  map_comp {i j k} f g := by
    refine Comon.Hom.ext ((E.internalEndDualTransition_transition
      ((leOfHom f).trans (leOfHom g))).trans ?_)
    rw [E.transition_trans_hom (leOfHom f) (leOfHom g), F.map_comp, mop_comp]
    exact (ExactPairing.comp_leftMate _ (@MonoidalOpposite.exactPairing A _ _ _ _ (E.pairing j))
      _ _ _).trans (congrArg₂ (· ≫ ·) (E.internalEndDualTransition_transition (leOfHom f)).symm
        (E.internalEndDualTransition_transition (leOfHom g)).symm)

/-- The functors from the subcategories `E.P j` to comodules over the duals of the internal
endomorphism objects, as an exhaustion of `M` by comodules. -/
@[expose, simps P piece]
noncomputable def comodExhaustion : Comod.Exhaustion (F ⋙ mopFunctor A) E.endDual where
  P := E.P
  monotone := E.monotone
  exists_mem := E.exists_mem
  piece j := internalHomRightComodFunctor (E.adj j) (E.pairing j)
  pieceForgetIso j := NatIso.ofComponents (fun X => Iso.refl (mop (F.obj X.obj))) fun f =>
    (Category.comp_id (F.map f.hom).mop).trans (Category.id_comp (F.map f.hom).mop).symm
  coact_comp {i j} h {X} hX := by
    let _ := internalEndDualComonObj (E.adj i) (E.pairing i)
    let _ := internalEndDualComonObj (E.adj j) (E.pairing j)
    let e := (internalHomRightComodTransitionIso (E.adj i) (E.adj j) (E.transition h)
      (E.pairing i) (E.pairing j)).hom.app ⟨X, hX⟩
    have he : e.hom = 𝟙 (mop (F.obj X)) :=
      (internalHomRightComodTransitionIso_hom_app_hom _ _ _ _ _ _).trans
        (congrArg (fun f => (f.app ⟨X, hX⟩).mop) (E.internalHomMap_transition h))
    have h₁ := e.hom_coact
    rw [he] at h₁
    refine (Category.id_comp _).trans (h₁.symm.trans ?_)
    refine congrArg (𝟙 (mop (F.obj X)) ≫ ·) ?_
    exact (Eq.trans (congrArg (_ ≫ ·) (actionHomRight_id _ _)) (Category.comp_id _)).symm

variable {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] (ι : A ⥤ D) [ι.Monoidal]
  [IsDirectedOrder J] (c : Cocone (E.endDual ⋙ ι.opMop.mapComon))

/-- The functor from `M` to right comodules in `D` over the colimit of the comonoids
`ι.obj (E.dual j)`. Its underlying functor is `F ⋙ ι`. -/
@[expose]
noncomputable def toComod : M ⥤ Comod Dᴹᵒᵖ c.pt.X :=
  (E.comodExhaustion.map ι.opMop).glue c

/-- The underlying functor of `E.toComod ι c` is `F ⋙ ι`, with values in the monoidal opposite. -/
theorem toComod_comp_forget : E.toComod ι c ⋙ Comod.forget Dᴹᵒᵖ c.pt.X = F ⋙ ι ⋙ mopFunctor D :=
  (rfl)

end RepresentableExhaustion

section Reconstruction

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v₁} M] [MonoidalLeftAction A M]
  {F : M ⥤ A} [F.LaxLeftLinear A] {J : Type w} [Preorder J] [IsDirectedOrder J] [Nonempty J]
  (E : RepresentableExhaustion F J)
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] (ι : A ⥤ D) [ι.Monoidal] [ι.Full]
  [ι.Faithful]
  [∀ j, Monad.HasCoequalizerOfIsSplitPair ((E.P j).ι ⋙ F)]
  [∀ j, Monad.PreservesColimitOfIsSplitPair ((E.P j).ι ⋙ F)]
  [∀ j, Monad.ReflectsColimitOfIsSplitPair ((E.P j).ι ⋙ F)]
  [∀ (j : J) (X : A), IsIso (μₗ F X (E.obj j).obj)]
  [∀ X : D, PreservesColimitsOfShape J (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfShape J (tensorRight X)]
  [∀ X : A, IsFinitelyPresentable.{w} (ι.obj X)]

/-- **Relative reconstruction** (Fargues–Scholze, Proposition VI.10.2, for the coalgebra).
Let `E` be a representable exhaustion of `M` for `F : M ⥤ A`, and suppose that each `E.P j` has, and
`F` preserves and reflects on it, coequalizers of `F`-split pairs, and that the lineators of `F` at
`E.obj j` are invertible, for instance because `A` is rigid. Let `ι : A ⥤ D` be fully faithful and
strong monoidal, with finitely presentable values, where the tensor product of `D` commutes with
colimits of shape `J` in each variable. Then the functor from `M` to right comodules in `D` over the
colimit of the comonoids `ι.obj (E.dual j)` is an equivalence onto the comodules whose underlying
object is in the essential image of `ι`. -/
theorem RepresentableExhaustion.isEquivalence_lift_toComod
    {c : Cocone (E.endDual ⋙ ι.opMop.mapComon)} (hc : IsColimit ((Comon.forget Dᴹᵒᵖ).mapCocone c)) :
    ((ι.opMop.essImage.inverseImage (Comod.forget Dᴹᵒᵖ c.pt.X)).lift (E.toComod ι c)
      fun X => ι.opMop.obj_mem_essImage (mop (F.obj X))).IsEquivalence := by
  have : ι.opMop.Full := inferInstanceAs ((unmopEquiv A).functor ⋙ ι ⋙ (mopEquiv D).functor).Full
  have : ι.opMop.Faithful :=
    inferInstanceAs ((unmopEquiv A).functor ⋙ ι ⋙ (mopEquiv D).functor).Faithful
  have (X : Dᴹᵒᵖ) : PreservesColimitsOfShape J (actionRight Dᴹᵒᵖ X) :=
    inferInstanceAs (PreservesColimitsOfShape J
      ((unmopEquiv D).functor ⋙ tensorLeft (unmop X) ⋙ (mopEquiv D).functor))
  have (X : Dᴹᵒᵖ) : PreservesColimitsOfShape J (actionLeft Dᴹᵒᵖ X) :=
    inferInstanceAs (PreservesColimitsOfShape J
      ((unmopEquiv D).functor ⋙ tensorRight (unmop X) ⋙ (mopEquiv D).functor))
  have (j : J) : ((E.comodExhaustion).piece j).IsEquivalence := by
    have (X : A) : IsIso (internalHomTensorStrength (E.adj j) X (E.obj j)) := by
      rw [E.tensorStrength]
      infer_instance
    exact isEquivalence_internalHomRightComodFunctor_of_isSplitPair (E.adj j) (E.pairing j)
  have (j : J) : ((E.comodExhaustion.map ι.opMop).piece j).Full :=
    inferInstanceAs (E.comodExhaustion.piece j ⋙ ι.opMop.mapComod _).Full
  have (j : J) : ((E.comodExhaustion.map ι.opMop).piece j).Faithful :=
    inferInstanceAs (E.comodExhaustion.piece j ⋙ ι.opMop.mapComod _).Faithful
  refine (E.comodExhaustion.map ι.opMop).isEquivalence_lift_glue hc (Q := ι.opMop.essImage)
    ?_ (fun X => ι.opMop.obj_mem_essImage (mop (F.obj X))) ?_
  · rintro X ⟨Y, ⟨e⟩⟩
    have : IsFinitelyPresentable.{w} (ι.opMop.obj Y) :=
      inferInstanceAs (IsFinitelyPresentable.{w} ((mopEquiv D).functor.obj (ι.obj (unmop Y))))
    exact isCardinalPresentable_of_iso e _
  · intro j N hN
    obtain ⟨N', ⟨e⟩⟩ := (ι.opMop.essImage_mapComod_iff _ N).2 hN
    exact ⟨(E.comodExhaustion.piece j).objPreimage N',
      ⟨(ι.opMop.mapComod _).mapIso ((E.comodExhaustion.piece j).objObjPreimageIso N') ≪≫ e⟩⟩

/-- The equivalence of `RepresentableExhaustion.isEquivalence_lift_toComod`, for the colimit of the
comonoids `ι.obj (E.dual j)`. This colimit exists as soon as `D` has colimits of shape `J`. -/
noncomputable def RepresentableExhaustion.equivalenceComod [HasColimitsOfShape J D] :
    have : HasColimitsOfShape J Dᴹᵒᵖ :=
      Adjunction.hasColimitsOfShape_of_equivalence (mopEquiv D).inverse
    M ≌ (ι.opMop.essImage.inverseImage (Comod.forget Dᴹᵒᵖ
      (colimit (E.endDual ⋙ ι.opMop.mapComon)).X)).FullSubcategory :=
  have : HasColimitsOfShape J Dᴹᵒᵖ :=
    Adjunction.hasColimitsOfShape_of_equivalence (mopEquiv D).inverse
  have := E.isEquivalence_lift_toComod ι
    (isColimitOfPreserves (Comon.forget Dᴹᵒᵖ) (colimit.isColimit _))
  ((ι.opMop.essImage.inverseImage (Comod.forget Dᴹᵒᵖ _)).lift (E.toComod ι (colimit.cocone _))
    fun X => ι.opMop.obj_mem_essImage (mop (F.obj X))).asEquivalence

end Reconstruction

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
