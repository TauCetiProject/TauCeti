/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Colimits
public import TauCeti.CategoryTheory.Monoidal.Action.FullSubcategory
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Comod
public import TauCeti.CategoryTheory.Monoidal.Comod.Exhaustion
public import TauCeti.CategoryTheory.Monoidal.Comon.Colimits
public import TauCeti.CategoryTheory.Monoidal.Opposite
public import TauCeti.CategoryTheory.Monoidal.Opposite.Transfer

/-!
# Relative reconstruction from a representable exhaustion

Let a monoidal category `A` act on `M`, and let `F : M ⥤ A` be a lax left-linear functor. Suppose
that `M` is the union of an increasing family of full subcategories `P j`, stable under the action,
such that the restriction of `F` to `P j` is represented by an object `m j` of `P j`, in the
`A`-enriched sense, and that `F.obj (m j)` has a right dual. The objects `F.obj (m j)` are then
monoids, the internal endomorphisms of `m j`; by the Yoneda lemma there are transition morphisms
`m k ⟶ m j` for `j ≤ k`, so that the duals of the `F.obj (m j)` form a diagram of comonoids indexed
by the same preorder as the family `P j`.

Let `ι : A ⥤ D` be an oplax monoidal functor, such as the inclusion of `A` in its category of
ind-objects, let the preorder be directed, and let `H` be the point of a cocone on the image of this
diagram in `D`. This file constructs a functor from `M` to right `H`-comodules in `D` with
underlying functor `F ⋙ ι`. It is an equivalence onto the right `H`-comodules whose underlying
object comes from `A`, when

* the preorder `J` which indexes the family `P j` is also nonempty, and `H` is the colimit, computed
  on underlying objects, as is automatic if the diagram of underlying objects has a colimit in `D`;
* `ι` is fully faithful with invertible cotensorators, for instance a fully faithful strong monoidal
  functor, and its values `ι.obj X` are finitely presentable in `D`;
* `F` satisfies the monadicity hypotheses, on coequalizers of `F`-split pairs, on each `P j`;
* the lineators of `F` at the objects `m j` are invertible, which is automatic when `A` is rigid;
* the tensor product of `D` preserves colimits of shape `J` in each variable.

This is the reconstruction of the coalgebra in the relative Tannakian theorem of Fargues and
Scholze. The multiplication of `H`, which comes from compatible monoidal structures on `M` and `F`,
and its antipode, which comes from the rigidity of `M`, are not treated here.

As in `TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Comod`, right comodules over `H` in `D`
are the objects of `TauCeti.Comod Dᴹᵒᵖ (mop H)`.

## Main definitions and results

All names are in the namespace `TauCeti`.

* `RepresentableExhaustion`: the data of the subcategories `P j` and of the representing objects.
* `RepresentableExhaustion.transition`: the morphism `m k ⟶ m j`, characterized by
  `RepresentableExhaustion.internalEndOne_comp_map_transition`.
* `RepresentableExhaustion.endDual`: the diagram of comonoids formed by the duals.
* `RepresentableExhaustion.toComod`: the functor to comodules over the point of a cocone on the
  image of this diagram in `D`, with `RepresentableExhaustion.toComod_obj_coact` for its coaction.
* `RepresentableExhaustion.isEquivalence_lift_toComod`: the reconstruction theorem.
* `RepresentableExhaustion.equivalenceComod`: the resulting equivalence, over the colimit comonoid.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VI.10.2 and its proof.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.9–7.10.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
  Functor.LaxLeftLinear

namespace TauCeti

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
  internalHomTensorStrength_eq (j : J) (X : A) (Y : (P j).FullSubcategory) :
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
private def restrictHom : (E.P i).ι ⋙ F ⟶ ObjectProperty.ιOfLE (E.monotone h) ⋙ (E.P j).ι ⋙ F :=
  Functor.whiskerRight (ObjectProperty.ιOfLECompιIso (E.monotone h)).inv F

private theorem restrictHom_app (Y : (E.P i).FullSubcategory) :
    (E.restrictHom h).app Y = 𝟙 (F.obj Y.obj) :=
  -- The components of `ObjectProperty.ιOfLECompιIso` are identities.
  F.map_id Y.obj

/-- The transition morphism `E.obj j ⟶ E.obj i` between the representing objects, for `i ≤ j`: it
corresponds to the inclusion of `E.P i` in `E.P j`, by the Yoneda lemma for internal Homs. -/
noncomputable def transition : E.obj j ⟶ (ObjectProperty.ιOfLE (E.monotone h)).obj (E.obj i) :=
  internalHomMapPoint (E.adj i) (E.adj j) (E.restrictHom h)

private theorem internalHomMap_transition :
    internalHomMap (E.adj i) (E.adj j) (E.transition h) = E.restrictHom h :=
  internalHomMap_internalHomMapPoint _ _ _ fun X => by
    rw [E.internalHomTensorStrength_eq, E.internalHomTensorStrength_eq]
    simp [restrictHom_app]

/-- The transition morphism is the one which preserves the units of the internal endomorphism
objects. -/
@[reassoc (attr := simp)]
theorem internalEndOne_comp_map_transition :
    internalEndOne (E.adj j) ≫ F.map (E.transition h).hom = internalEndOne (E.adj i) := by
  have := internalEndOne_comp_internalHomMap (E.adj i) (E.adj j) (E.transition h)
  rw [E.internalHomMap_transition h, restrictHom_app] at this
  -- The functor `(E.P j).ι ⋙ F` is `F` on the underlying objects and morphisms.
  exact this.symm.trans (Category.comp_id (internalEndOne (E.adj i)))

/-- The transition morphism for `j ≤ j` is the identity. -/
@[simp]
theorem transition_refl_hom (j : J) : (E.transition (le_refl j)).hom = 𝟙 (E.obj j).obj := by
  -- The inclusion of `E.P j` in itself is the identity on objects.
  have : (E.transition (le_refl j) : E.obj j ⟶ E.obj j) = 𝟙 (E.obj j) :=
    (E.adj j).hom_ext_of_internalEndOne_comp <| by
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      -- The functor `(E.P j).ι ⋙ F` is `F` on the underlying objects and morphisms.
      exact E.internalEndOne_comp_map_transition (le_refl j)
  exact congrArg (fun f => f.hom) this

/-- The transition morphisms compose. -/
theorem transition_trans_hom {k : J} (h' : j ≤ k) :
    (E.transition (h.trans h')).hom = (E.transition h').hom ≫ (E.transition h).hom := by
  -- The composite of the inclusions of `E.P i` in `E.P j` and of `E.P j` in `E.P k` is, on objects,
  -- the inclusion of `E.P i` in `E.P k`.
  have : E.transition (h.trans h') =
      E.transition h' ≫ (ObjectProperty.ιOfLE (E.monotone h')).map (E.transition h) :=
    (E.adj k).hom_ext_of_internalEndOne_comp <| by
      rw [Functor.map_comp]
      -- The functor `(E.P k).ι ⋙ F` is `F` on the underlying objects and morphisms, and the
      -- inclusion of `E.P j` in `E.P k` does not change the underlying morphisms.
      exact (E.internalEndOne_comp_map_transition (h.trans h')).trans
        ((E.internalEndOne_comp_map_transition_assoc h' _).trans
          (E.internalEndOne_comp_map_transition h)).symm
  exact congrArg (fun f => f.hom) this

/-- The transition morphism is the one for which the comparison of internal Homs is the identity: on
`Y` in the `i`-th subcategory, both internal Homs are `F.obj Y.obj`. -/
@[simp]
theorem internalHomMap_transition_app (Y : (E.P i).FullSubcategory) :
    (internalHomMap (E.adj i) (E.adj j) (E.transition h)).app Y = 𝟙 (F.obj Y.obj) := by
  rw [E.internalHomMap_transition, restrictHom_app]

/-- The comparison of internal Homs defined by the transition morphism is invertible: its components
are identities. -/
instance isIso_internalHomMap_transition :
    IsIso (internalHomMap (E.adj i) (E.adj j) (E.transition h)) := by
  have (Y : (E.P i).FullSubcategory) : IsIso ((E.restrictHom h).app Y) := by
    rw [restrictHom_app]
    exact IsIso.id (F.obj Y.obj)
  rw [E.internalHomMap_transition]
  exact NatIso.isIso_of_isIso_app _

/-- The transition morphism between the internal endomorphism objects is the image under `F` of the
transition morphism between the representing objects. -/
@[simp]
theorem internalEndTransition_transition :
    internalEndTransition (E.adj i) (E.adj j) (E.transition h) = F.map (E.transition h).hom := by
  rw [← cancel_mono ((internalHomMap (E.adj i) (E.adj j) (E.transition h)).app (E.obj i)),
    internalEndTransition_comp_internalHomMap, E.internalHomMap_transition h, restrictHom_app]
  -- The functor `(E.P j).ι ⋙ F` is `F` on the underlying objects and morphisms.
  exact (Category.comp_id (F.map (E.transition h).hom)).symm

/-- The duality between `E.dual j` and `F.obj (E.obj j).obj` in the monoidal opposite. -/
private abbrev opPairing (j : J) : ExactPairing (mop (E.dual j)) (mop (F.obj (E.obj j).obj)) :=
  letI := E.pairing j
  MonoidalOpposite.exactPairing (F.obj (E.obj j).obj) (E.dual j)

/-- The dual transition morphism is the mate of the image of the transition morphism. -/
private theorem internalEndDualTransition_transition :
    internalEndDualTransition (E.adj i) (E.adj j) (E.transition h) (E.pairing i) (E.pairing j) =
      (E.opPairing j).leftMate (E.opPairing i) (F.map (E.transition h).hom).mop := by
  rw [internalEndDualTransition_def, E.internalEndTransition_transition]
  -- The two sides differ by writing `F.obj (E.obj j).obj` as a value of `(E.P j).ι ⋙ F`.
  rfl

end Transition

/-- The right duals of the internal endomorphism objects `F.obj (E.obj j).obj`, as a diagram of
comonoids indexed by the preorder `J`. -/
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
    rw [E.transition_refl_hom, F.map_id, mop_id, Comon.id_hom']
    exact ExactPairing.leftMate_id _
  map_comp {i j k} f g := by
    refine Comon.Hom.ext ((E.internalEndDualTransition_transition
      ((leOfHom f).trans (leOfHom g))).trans ?_)
    rw [E.transition_trans_hom (leOfHom f) (leOfHom g), F.map_comp, mop_comp,
      Comon.comp_hom']
    exact (ExactPairing.comp_leftMate _ (E.opPairing j) _ _ _).trans
      (congrArg₂ (· ≫ ·) (E.internalEndDualTransition_transition (leOfHom f)).symm
        (E.internalEndDualTransition_transition (leOfHom g)).symm)

/-- The comonoid structure on `E.endDual.obj j` is that of the right dual of the internal
endomorphism monoid of `E.obj j`. -/
theorem endDual_obj_comon (j : J) :
    (E.endDual.obj j).comon = internalEndDualComonObj (E.adj j) (E.pairing j) :=
  (rfl)

/-- The functors from the subcategories `E.P j` to comodules over the duals of the internal
endomorphism objects, as an exhaustion of `M` by comodules. -/
@[expose, simps P piece]
noncomputable def comodExhaustion : Comod.Exhaustion (F ⋙ mopFunctor A) E.endDual where
  P := E.P
  monotone := E.monotone
  exists_mem := E.exists_mem
  piece j := internalHomRightComodFunctor (E.adj j) (E.pairing j)
  -- Both functors act on morphisms by `(F.map f.hom).mop`, by
  -- `internalHomRightComodFunctor_map_hom` and `Comod.forget_map`. The objects are values of
  -- composite functors, so rewriting with these lemmas is not type correct.
  pieceForgetIso j := NatIso.ofComponents (fun X => Iso.refl (mop (F.obj X.obj))) fun f =>
    (Category.comp_id (F.map f.hom).mop).trans (Category.id_comp (F.map f.hom).mop).symm
  coact_comp {i j} h {X} hX := by
    let _ := internalEndDualComonObj (E.adj i) (E.pairing i)
    let _ := internalEndDualComonObj (E.adj j) (E.pairing j)
    let e := (internalHomRightComodTransitionIso (E.adj i) (E.adj j) (E.transition h)
      (E.pairing i) (E.pairing j)).hom.app ⟨X, hX⟩
    have he : e.hom = 𝟙 (mop (F.obj X)) := by
      rw [internalHomRightComodTransitionIso_hom_app_hom]
      exact congrArg (fun f => f.mop) (E.internalHomMap_transition_app h ⟨X, hX⟩)
    have h₁ := e.hom_coact
    rw [he] at h₁
    have key {Y Z : Aᴹᵒᵖ} {a b : Y ⟶ Z ⊙ₗ Y} (h : 𝟙 Y ≫ b = a ≫ Z ⊴ₗ 𝟙 Y) :
        𝟙 Y ≫ a ≫ Z ⊴ₗ 𝟙 Y = 𝟙 Y ≫ b ≫ Z ⊴ₗ 𝟙 Y := by
      rw [← h, MonoidalLeftAction.actionHomRight_id, Category.comp_id, Category.id_comp]
    -- The components of `pieceForgetIso` are identities, and the coaction of the source of `e` is
    -- the corestriction along `E.endDual.map (homOfLE h)`, by `Comod.corestrict_obj_coact`. The
    -- objects are values of composite functors, so rewriting with these facts is not type correct;
    -- `key` is stated for all objects instead.
    exact key h₁

/-- The identification of the underlying functor of the `j`-th functor with `F` is the identity. -/
@[simp]
theorem comodExhaustion_pieceForgetIso_hom_app (j : J) (X : (E.P j).FullSubcategory) :
    (E.comodExhaustion.pieceForgetIso j).hom.app X = 𝟙 (mop (F.obj X.obj)) :=
  (rfl)

/-- The inverse of the identification of the underlying functor of the `j`-th functor with `F` is
the identity. -/
@[simp]
theorem comodExhaustion_pieceForgetIso_inv_app (j : J) (X : (E.P j).FullSubcategory) :
    (E.comodExhaustion.pieceForgetIso j).inv.app X = 𝟙 (mop (F.obj X.obj)) :=
  (rfl)

/-- The coaction of `E.dual j` on `F.obj X`, for `X` in the `j`-th subcategory, is that of the
comodule of internal Homs out of `E.obj j`. -/
@[simp]
theorem comodExhaustion_coact {j : J} {X : M} (hX : E.comodExhaustion.P j X) :
    letI := internalEndDualComonObj (E.adj j) (E.pairing j)
    E.comodExhaustion.coact hX =
      ((internalHomRightComodFunctor (E.adj j) (E.pairing j)).obj ⟨X, hX⟩).coact := by
  have key {Y Z : Aᴹᵒᵖ} (a : Y ⟶ Z ⊙ₗ Y) : 𝟙 Y ≫ a ≫ Z ⊴ₗ 𝟙 Y = a := by simp
  rw [Comod.Exhaustion.coact_def]
  -- The components of `pieceForgetIso` are identities, by the two lemmas above. Their sources and
  -- targets are values of composite functors, which prevents rewriting with these lemmas.
  exact key _

variable {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] (ι : A ⥤ D)
  [ι.OplaxMonoidal] [IsDirectedOrder J] (c : Cocone (E.endDual ⋙ ι.opMop.mapComon))

-- The body is exposed because `toComod_map_hom` and `toComod_obj_coact` can only be stated when the
-- underlying object of `(E.toComod ι c).obj X` unfolds to `mop (ι.obj (F.obj X))`.
/-- The functor from `M` to right comodules in `D` over the point of a cocone `c` on the diagram of
comonoids `ι.obj (E.dual j)`, for instance over its colimit. Its underlying functor is `F ⋙ ι`. -/
@[expose]
noncomputable def toComod : M ⥤ Comod Dᴹᵒᵖ c.pt.X :=
  (E.comodExhaustion.map ι.opMop).glue c

/-- The underlying functor of `E.toComod ι c` is `F ⋙ ι`, with values in the monoidal opposite. -/
theorem toComod_comp_forget : E.toComod ι c ⋙ Comod.forget Dᴹᵒᵖ c.pt.X = F ⋙ ι ⋙ mopFunctor D :=
  -- By `glue_comp_forget`, the left side is `(F ⋙ mopFunctor A) ⋙ ι.opMop`. By `Functor.opMop_obj`
  -- and `Functor.opMop_map`, which hold by definition, this has the values of the right side.
  ((E.comodExhaustion.map ι.opMop).glue_comp_forget c).trans rfl

/-- The underlying object of the comodule attached to `X` is `ι.obj (F.obj X)`. -/
@[simp]
theorem toComod_obj_X (X : M) : ((E.toComod ι c).obj X).X = mop (ι.obj (F.obj X)) :=
  (rfl)

/-- The functor to comodules acts on morphisms by `F ⋙ ι`. -/
@[simp]
theorem toComod_map_hom {X Y : M} (f : X ⟶ Y) :
    ((E.toComod ι c).map f).hom = (ι.map (F.map f)).mop :=
  (rfl)

/-- For `X` in the `j`-th subcategory, the coaction on `ι.obj (F.obj X)` is the image under `ι` of
the coaction of `E.dual j` on the internal Hom `F.obj X`, followed by the coprojection of the
cocone. -/
theorem toComod_obj_coact {j : J} {X : M} (hX : E.P j X) :
    letI := internalEndDualComonObj (E.adj j) (E.pairing j)
    ((E.toComod ι c).obj X).coact =
      (ι.opMop.map ((internalHomRightComodFunctor (E.adj j) (E.pairing j)).obj ⟨X, hX⟩).coact ≫
        Functor.OplaxMonoidal.δ ι.opMop (mop (E.dual j)) (mop (F.obj X))) ≫
          (c.ι.app j).hom ⊵ₗ mop (ι.obj (F.obj X)) := by
  have hX' : (E.comodExhaustion.map ι.opMop).P j X := hX
  refine ((E.comodExhaustion.map ι.opMop).glue_obj_coact c hX').trans ?_
  rw [Comod.Exhaustion.map_coact, comodExhaustion_coact]
  -- Both sides are the same composite, with `mop (ι.obj (F.obj X))` written in two ways.
  rfl

end RepresentableExhaustion

section Reconstruction

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v₁} M] [MonoidalLeftAction A M]
  {F : M ⥤ A} [F.LaxLeftLinear A] {J : Type w} [Preorder J] [IsDirectedOrder J] [Nonempty J]
  (E : RepresentableExhaustion F J)
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] (ι : A ⥤ D) [ι.OplaxMonoidal]
  [∀ X Y : A, IsIso (Functor.OplaxMonoidal.δ ι X Y)] [ι.Full] [ι.Faithful]
  [∀ j, Monad.HasCoequalizerOfIsSplitPair ((E.P j).ι ⋙ F)]
  [∀ j, Monad.PreservesColimitOfIsSplitPair ((E.P j).ι ⋙ F)]
  [∀ j, Monad.ReflectsColimitOfIsSplitPair ((E.P j).ι ⋙ F)]
  [∀ (j : J) (X : A), IsIso (μₗ F X (E.obj j).obj)]
  [∀ X : D, PreservesColimitsOfShape J (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfShape J (tensorRight X)]
  [∀ X : A, IsFinitelyPresentable.{w} (ι.obj X)]

/-- **Relative reconstruction** (Fargues–Scholze, Proposition VI.10.2, for the coalgebra). Let `E`
be a representable exhaustion of `M` for `F : M ⥤ A`, indexed by a nonempty directed preorder `J`.
Suppose that each `E.P j` has, and `F` preserves and reflects on it, coequalizers of `F`-split
pairs, and that the lineators of `F` at `E.obj j` are invertible, for instance because `A` is rigid.
Let `ι : A ⥤ D` be a fully faithful oplax monoidal functor with invertible cotensorators, for
instance a strong monoidal one, and with finitely presentable values, where the tensor product of
`D` commutes with colimits of shape `J` in each variable. Then the functor from `M` to right
comodules in `D` over the colimit of the comonoids `ι.obj (E.dual j)`, computed on underlying
objects, is an equivalence onto the comodules whose underlying object is in the essential image of
`ι`. -/
theorem RepresentableExhaustion.isEquivalence_lift_toComod
    {c : Cocone (E.endDual ⋙ ι.opMop.mapComon)} (hc : IsColimit ((Comon.forget Dᴹᵒᵖ).mapCocone c)) :
    ((ι.opMop.essImage.inverseImage (Comod.forget Dᴹᵒᵖ c.pt.X)).lift (E.toComod ι c)
      fun X => ι.opMop.obj_mem_essImage (mop (F.obj X))).IsEquivalence := by
  have (j : J) : (E.comodExhaustion.piece j).IsEquivalence := by
    have (X : A) : IsIso (internalHomTensorStrength (E.adj j) X (E.obj j)) := by
      rw [E.internalHomTensorStrength_eq]
      infer_instance
    exact isEquivalence_internalHomRightComodFunctor_of_isSplitPair (E.adj j) (E.pairing j)
  refine (E.comodExhaustion.map ι.opMop).isEquivalence_lift_glue hc (Q := ι.opMop.essImage)
    ?_ (fun X => ι.opMop.obj_mem_essImage (mop (F.obj X))) ?_
  · rintro X ⟨Y, ⟨e⟩⟩
    have : IsFinitelyPresentable.{w} (ι.opMop.obj Y) := by
      rw [Functor.opMop_obj]
      infer_instance
    exact isCardinalPresentable_of_iso e _
  · intro j N hN
    rw [Comod.Exhaustion.map_piece]
    exact (Functor.essImage_comp_apply_of_essSurj (F := E.comodExhaustion.piece j)
      (G := ι.opMop.mapComod _)).2 ((ι.opMop.essImage_mapComod_iff _ N).2 hN)

/-- The equivalence of `RepresentableExhaustion.isEquivalence_lift_toComod`, for the colimit of the
comonoids `ι.obj (E.dual j)`. This colimit exists as soon as `D` has colimits of shape `J`. -/
noncomputable def RepresentableExhaustion.equivalenceComod [HasColimitsOfShape J D] :
    M ≌ (ι.opMop.essImage.inverseImage (Comod.forget Dᴹᵒᵖ
      (colimit (E.endDual ⋙ ι.opMop.mapComon)).X)).FullSubcategory :=
  have := E.isEquivalence_lift_toComod ι
    (isColimitOfPreserves (Comon.forget Dᴹᵒᵖ) (colimit.isColimit _))
  ((ι.opMop.essImage.inverseImage (Comod.forget Dᴹᵒᵖ _)).lift (E.toComod ι (colimit.cocone _))
    fun X => ι.opMop.obj_mem_essImage (mop (F.obj X))).asEquivalence

/-- The functor of the reconstruction equivalence is `RepresentableExhaustion.toComod`, for the
colimit cocone. -/
@[simp]
theorem RepresentableExhaustion.equivalenceComod_functor [HasColimitsOfShape J D] :
    (E.equivalenceComod ι).functor =
      (ι.opMop.essImage.inverseImage (Comod.forget Dᴹᵒᵖ
        (colimit (E.endDual ⋙ ι.opMop.mapComon)).X)).lift (E.toComod ι (colimit.cocone _))
          fun X => ι.opMop.obj_mem_essImage (mop (F.obj X)) :=
  (rfl)

/-- The reconstruction equivalence is compatible with the underlying functors: the underlying object
of the comodule attached to `X` is `ι.obj (F.obj X)`. -/
theorem RepresentableExhaustion.equivalenceComod_functor_comp_forget [HasColimitsOfShape J D] :
    (E.equivalenceComod ι).functor ⋙ ObjectProperty.ι _ ⋙ Comod.forget Dᴹᵒᵖ _ =
      F ⋙ ι ⋙ mopFunctor D := by
  rw [equivalenceComod_functor]
  -- The lift to the full subcategory followed by the inclusion is `E.toComod ι (colimit.cocone _)`.
  exact E.toComod_comp_forget ι (colimit.cocone _)

end Reconstruction

end TauCeti
