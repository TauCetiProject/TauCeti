/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.Tensor
public import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import TauCeti.CategoryTheory.Functor.Basic

/-!
# Mapping spaces and level smash products

The isomorphism `mappingSpaceLevelSmashIso` identifies `Map(X ∧ K, E)` with
`Map_*(K, Map(X, E))` naturally in the spectrum `X`, pointed simplicial set `K`, and target
`E`. Precompose by the free-module comparison `Mod.tensorFreeIso`, curry internally by
Daniel Carranza's `MonoidalClosed.ihomCurryIso`, then evaluate the cotensor at level zero.

The free-source precedents are `Mod.tensorLeftFreeIso`, `levelSmashFreeIso` and
`mappingSpaceFreeIso`; the level smash comparison there uses
`SymmetricSequence.freeTensorFreeZeroIso`. The corner
`Functor.PushoutObjObj.mappingSpacePullbackObjObj` identifies mapping out of a pushout product
with the corresponding pullback-hom. See
`Spectra/MappingSpace/Lifting.lean` for the lifting tests and `Spectra/PullbackHom.lean` for
the application to free horns and boundary cells.

## References

* Hovey, Shipley and Smith, *Symmetric spectra*, Propositions 1.3.1(1) and 1.3.2(3).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti.MonoidalClosed

namespace TauCeti.SymmetricSpectrum

/-- The based mapping space turns a level smash product in the source into an internal hom
in pointed simplicial sets: `Map(X ∧ K, E) ≅ Map_*(K, Map(X, E))`. -/
noncomputable def mappingSpaceLevelSmashIso (X : SymmetricSpectrum) (K : PointedSSet.{0}) :
    mappingSpace ((levelSmash X).obj K) ≅ mappingSpace X ⋙ CategoryTheory.ihom K :=
  Functor.isoWhiskerRight
    (MonoidalClosed.internalHom.mapIso
      ((Mod.tensorFreeIso X).app ((SymmetricSequence.free 0).obj K)).op ≪≫
      ihomCurryNatIso X ((free 0).obj K)) (evaluation 0) ≪≫
  NatIso.ofComponents (fun E ↦ cotensorLevelIso K ((CategoryTheory.ihom X).obj E) 0)
    (fun f ↦ cotensorLevelIso_hom_naturality K ((CategoryTheory.ihom X).map f) 0)

/-- Component formula in terms of balanced smash, internal currying and the cotensor. -/
@[reassoc]
lemma mappingSpaceLevelSmashIso_hom_app (X : SymmetricSpectrum) (K : PointedSSet.{0})
    (E : SymmetricSpectrum) :
    (mappingSpaceLevelSmashIso X K).hom.app E =
      (evaluation 0).map
        ((MonoidalClosed.pre ((Mod.tensorFreeIso X).hom.app
          ((SymmetricSequence.free 0).obj K))).app E ≫ (ihomCurryIso X ((free 0).obj K) E).hom) ≫
      (cotensorLevelIso K ((CategoryTheory.ihom X).obj E) 0).hom := by
  -- Whiskering evaluates the composite at level zero. The level smash and
  -- cotensor endpoints are definitionally the corresponding module objects.
  unfold mappingSpaceLevelSmashIso
  erw [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, @NatIso.ofComponents_hom_app]
  -- The internal hom of the opposite arrow acts by precomposition.
  erw [Iso.trans_hom,
    NatTrans.comp_app, Functor.mapIso_hom, Iso.op_hom, Iso.app_hom,
    MonoidalClosed.internalHom_map, Quiver.Hom.unop_op, ihomCurryNatIso_hom_app]
  rfl

/-- The inverse component undoes the cotensor comparison, uncurries and precomposes with
the inverse free-module comparison. -/
@[reassoc]
lemma mappingSpaceLevelSmashIso_inv_app (X : SymmetricSpectrum) (K : PointedSSet.{0})
    (E : SymmetricSpectrum) :
    (mappingSpaceLevelSmashIso X K).inv.app E =
      (cotensorLevelIso K ((CategoryTheory.ihom X).obj E) 0).inv ≫
        (evaluation 0).map ((ihomCurryIso X ((free 0).obj K) E).inv ≫
          (MonoidalClosed.pre ((Mod.tensorFreeIso X).inv.app
            ((SymmetricSequence.free 0).obj K))).app E) := by
  -- Whiskering evaluates the composite at level zero. The level smash and
  -- cotensor endpoints are definitionally the corresponding module objects.
  unfold mappingSpaceLevelSmashIso
  erw [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, @NatIso.ofComponents_inv_app]
  -- The internal hom of the opposite arrow acts by precomposition.
  erw [Iso.trans_inv,
    NatTrans.comp_app, Functor.mapIso_inv, Iso.op_inv, Iso.app_inv,
    MonoidalClosed.internalHom_map, Quiver.Hom.unop_op, ihomCurryNatIso_inv_app]
  rfl

/-- Transport a square over the balanced smash comparison through internal currying. -/
private lemma mappingSpaceLevelSmashIso_naturality {X Y : SymmetricSpectrum}
    {K L : PointedSSet.{0}} (f : X ⟶ Y) (g : K ⟶ L) (E : SymmetricSpectrum)
    (h : (levelSmash X).obj K ⟶ (levelSmash Y).obj L)
    (w : (Mod.tensorFreeIso X).hom.app ((SymmetricSequence.free 0).obj K) ≫ h =
      (f ⊗ₘ (free 0).map g) ≫ (Mod.tensorFreeIso Y).hom.app ((SymmetricSequence.free 0).obj L)) :
    (mappingSpaceBifunctor.map h.op).app E ≫ (mappingSpaceLevelSmashIso X K).hom.app E =
      (mappingSpaceLevelSmashIso Y L).hom.app E ≫
        (CategoryTheory.ihom L).map ((mappingSpaceBifunctor.map f.op).app E) ≫
        (MonoidalClosed.pre g).app ((mappingSpace X).obj E) := by
  have hc := TauCeti.MonoidalClosed.pre_app_comp_ihomCurryIso_hom_of_comm
    (A := X) (A' := Y)
    (B := (free 0).obj K) (B' := (free 0).obj L)
    ((Mod.tensorFreeIso X).hom.app ((SymmetricSequence.free 0).obj K))
    ((Mod.tensorFreeIso Y).hom.app ((SymmetricSequence.free 0).obj L))
    f ((free 0).map g) h w E
  have h₁ := (CommSq.mk hc).map (evaluation 0)
  have h₂ := (CommSq.mk (cotensorLevelIso_hom_naturality L
    ((MonoidalClosed.pre f).app E) 0)).horiz_comp
    (CommSq.mk (cotensorLevelIso_hom_naturality_left g ((CategoryTheory.ihom X).obj E) 0))
  rw [(evaluation 0).map_comp ((CategoryTheory.ihom ((free 0).obj L)).map
    ((MonoidalClosed.pre f).app E))] at h₁
  simp only [mappingSpaceBifunctor_map_app, Quiver.Hom.unop_op, mappingSpaceLevelSmashIso_hom_app]
  exact (h₁.vert_comp h₂).w

/-- Naturality in the smashed spectrum. -/
@[reassoc]
lemma mappingSpaceLevelSmashIso_hom_app_naturality_left
    {X Y : SymmetricSpectrum} (f : X ⟶ Y) (K : PointedSSet.{0}) (E : SymmetricSpectrum) :
    (mappingSpaceBifunctor.map ((levelSmashRight K).map f).op).app E ≫
      (mappingSpaceLevelSmashIso X K).hom.app E =
    (mappingSpaceLevelSmashIso Y K).hom.app E ≫
      (CategoryTheory.ihom K).map ((mappingSpaceBifunctor.map f.op).app E) := by
  have w := (Mod.tensorRightFreeIso ((SymmetricSequence.free 0).obj K)).hom.naturality f
  rw [Mod.tensorRightFreeIso_hom_app, Mod.tensorRightFreeIso_hom_app] at w
  have h := mappingSpaceLevelSmashIso_naturality f (𝟙 K) E ((levelSmashRight K).map f)
    (by rw [CategoryTheory.Functor.map_id, tensorHom_id]; exact w.symm)
  -- The mapping-space functor at X unfolds to the target of precomposition by f.
  erw [pre_id, NatTrans.id_app, Category.comp_id] at h
  exact h

/-- Naturality in the pointed simplicial set. -/
@[reassoc]
lemma mappingSpaceLevelSmashIso_hom_app_naturality_middle
    (X : SymmetricSpectrum) {K K' : PointedSSet.{0}} (g : K ⟶ K') (E : SymmetricSpectrum) :
    (mappingSpaceBifunctor.map ((levelSmash X).map g).op).app E ≫
      (mappingSpaceLevelSmashIso X K).hom.app E =
    (mappingSpaceLevelSmashIso X K').hom.app E ≫
      (MonoidalClosed.pre g).app ((mappingSpace X).obj E) := by
  have w := (Mod.tensorFreeIso X).hom.naturality ((SymmetricSequence.free 0).map g)
  have h := mappingSpaceLevelSmashIso_naturality (𝟙 X) g E ((levelSmash X).map g)
    (by rw [id_tensorHom]; exact w.symm)
  -- The identity of the mapping-space bifunctor at X is the identity on Map(X, E).
  erw [op_id, mappingSpaceBifunctor.map_id, NatTrans.id_app,
    (CategoryTheory.ihom K').map_id, Category.id_comp] at h
  exact h

/-- Inverse naturality in the spectrum being smashed. -/
@[reassoc]
lemma mappingSpaceLevelSmashIso_inv_app_naturality_left
    {X Y : SymmetricSpectrum} (f : X ⟶ Y) (K : PointedSSet.{0}) (E : SymmetricSpectrum) :
    (mappingSpaceLevelSmashIso Y K).inv.app E ≫
      (mappingSpaceBifunctor.map ((levelSmashRight K).map f).op).app E =
    (CategoryTheory.ihom K).map ((mappingSpaceBifunctor.map f.op).app E) ≫
      (mappingSpaceLevelSmashIso X K).inv.app E :=
  (CommSq.mk (mappingSpaceLevelSmashIso_hom_app_naturality_left f K E) :
    CommSq ((mappingSpaceBifunctor.map ((levelSmashRight K).map f).op).app E)
      ((mappingSpaceLevelSmashIso Y K).app E).hom ((mappingSpaceLevelSmashIso X K).app E).hom
      ((CategoryTheory.ihom K).map ((mappingSpaceBifunctor.map f.op).app E))).vert_inv.w.symm

/-- Inverse naturality in the pointed simplicial set. -/
@[reassoc]
lemma mappingSpaceLevelSmashIso_inv_app_naturality_middle
    (X : SymmetricSpectrum) {K K' : PointedSSet.{0}} (g : K ⟶ K') (E : SymmetricSpectrum) :
    (mappingSpaceLevelSmashIso X K').inv.app E ≫
      (mappingSpaceBifunctor.map ((levelSmash X).map g).op).app E =
    (MonoidalClosed.pre g).app ((mappingSpace X).obj E) ≫
      (mappingSpaceLevelSmashIso X K).inv.app E :=
  (CommSq.mk (mappingSpaceLevelSmashIso_hom_app_naturality_middle X g E) :
    CommSq ((mappingSpaceBifunctor.map ((levelSmash X).map g).op).app E)
      ((mappingSpaceLevelSmashIso X K').app E).hom ((mappingSpaceLevelSmashIso X K).app E).hom
      ((MonoidalClosed.pre g).app ((mappingSpace X).obj E))).vert_inv.w.symm

end TauCeti.SymmetricSpectrum

namespace CategoryTheory.Functor.PushoutObjObj

open TauCeti TauCeti.SymmetricSpectrum

/-- Mapping out of a pushout-product gives a based pullback-hom corner. Its comparison map
is precomposition with the pushout-product after the inverse mapping-space isomorphism. -/
-- Expose the corner point so the projections can be used without transports.
@[expose]
noncomputable def mappingSpacePullbackObjObj
    {X Y E : SymmetricSpectrum} {i : X ⟶ Y} {K L : PointedSSet.{0}} {j : K ⟶ L}
    (Q : levelSmashBifunctor.PushoutObjObj i j) :
    MonoidalClosed.internalHom.PullbackObjObj j ((mappingSpaceBifunctor.map i.op).app E) where
  pt := (mappingSpace Q.pt).obj E
  fst := (mappingSpaceBifunctor.map Q.inl.op).app E ≫ (mappingSpaceLevelSmashIso Y K).hom.app E
  snd := (mappingSpaceBifunctor.map Q.inr.op).app E ≫ (mappingSpaceLevelSmashIso X L).hom.app E
  isPullback :=
    (Q.isPushout.op.flip.map (mappingSpaceBifunctor.flip.obj E)).of_iso
      (Iso.refl _) ((mappingSpaceLevelSmashIso Y K).app E)
      ((mappingSpaceLevelSmashIso X L).app E) ((mappingSpaceLevelSmashIso X K).app E)
      (Category.id_comp _).symm (Category.id_comp _).symm
      (mappingSpaceLevelSmashIso_hom_app_naturality_left i K E)
      (mappingSpaceLevelSmashIso_hom_app_naturality_middle X j E)
  π := (mappingSpaceLevelSmashIso Y L).inv.app E ≫ (mappingSpaceBifunctor.map Q.ι.op).app E
  π_fst := Functor.inv_comp_map_comp (mappingSpaceBifunctor.flip.obj E)
    (a := Q.ι.op) (b := Q.inl.op) (congrArg Quiver.Hom.op Q.inl_ι)
    ((mappingSpaceLevelSmashIso Y L).app E) ((mappingSpaceLevelSmashIso Y K).app E)
    (mappingSpaceLevelSmashIso_hom_app_naturality_middle Y j E)
  π_snd := Functor.inv_comp_map_comp (mappingSpaceBifunctor.flip.obj E)
    (a := Q.ι.op) (b := Q.inr.op) (congrArg Quiver.Hom.op Q.inr_ι)
    ((mappingSpaceLevelSmashIso Y L).app E) ((mappingSpaceLevelSmashIso X L).app E)
    (mappingSpaceLevelSmashIso_hom_app_naturality_left i L E)

section

variable {X Y E : SymmetricSpectrum} {i : X ⟶ Y} {K L : PointedSSet.{0}} {j : K ⟶ L}
  (Q : levelSmashBifunctor.PushoutObjObj i j)

/-- The corner object is the mapping space out of the pushout. -/
@[simp]
lemma mappingSpacePullbackObjObj_pt :
    (mappingSpacePullbackObjObj (E := E) Q).pt = (mappingSpace Q.pt).obj E := by rfl

/-- The first projection restricts along the left coprojection and curries. -/
@[reassoc]
lemma mappingSpacePullbackObjObj_fst :
    (mappingSpacePullbackObjObj (E := E) Q).fst =
      (mappingSpaceBifunctor.map Q.inl.op).app E ≫ (mappingSpaceLevelSmashIso Y K).hom.app E :=
  rfl

/-- The second projection restricts along the right coprojection and curries. -/
@[reassoc]
lemma mappingSpacePullbackObjObj_snd :
    (mappingSpacePullbackObjObj (E := E) Q).snd =
      (mappingSpaceBifunctor.map Q.inr.op).app E ≫ (mappingSpaceLevelSmashIso X L).hom.app E :=
  rfl

/-- Under the identification of the corner object, its map is uncurrying followed by
precomposition with the pushout product. -/
@[reassoc, simp]
lemma mappingSpacePullbackObjObj_π :
    (mappingSpacePullbackObjObj (E := E) Q).π =
      (mappingSpaceLevelSmashIso Y L).inv.app E ≫ (mappingSpaceBifunctor.map Q.ι.op).app E := by rfl

end

end CategoryTheory.Functor.PushoutObjObj
