/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.Tensor
public import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Mapping spaces and level smash products

The isomorphism `mappingSpaceLevelSmashIso` identifies `Map(X ∧ K, E)` with
`Map_*(K, Map(X, E))` naturally in the spectrum `X`, pointed simplicial set `K`, and target
`E`. Precompose by the free-module comparison `Mod.tensorFreeIso`, curry internally by
Daniel Carranza's `MonoidalClosed.ihomCurryIso`, then evaluate the cotensor at level zero.

The free-source precedents are `Mod.tensorLeftFreeIso`, `levelSmashFreeIso` and
`mappingSpaceFreeIso`; the level smash comparison there uses
`SymmetricSequence.freeTensorFreeZeroIso`. The pullback-hom corner and lifting tests for
free horns and boundary cells are in `Spectra/PullbackHom.lean`.

## References

* Hovey, Shipley and Smith, *Symmetric spectra*, Propositions 1.3.1(1) and 1.3.2(3).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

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
  rw [← ihomCurryNatIso_hom_app]
  rfl

/-- Transport a square over a tensor product to a square of internal homs, before
specializing to spectra and taking the zeroth level. -/
private lemma curry_square {C : Type*} [Category* C] [MonoidalCategory C]
    {A B A' B' M N : C} [Closed A] [Closed B] [Closed A'] [Closed B']
    [Closed (A ⊗ B)] [Closed (A' ⊗ B')] [Closed M] [Closed N]
    (a : A ⊗ B ⟶ M) (b : A' ⊗ B' ⟶ N) (f : A ⟶ A') (g : B ⟶ B') (h : M ⟶ N)
    (w : a ≫ h = (f ⊗ₘ g) ≫ b) (E : C) :
    (MonoidalClosed.pre h).app E ≫ (MonoidalClosed.pre a).app E ≫ (ihomCurryIso A B E).hom =
      ((MonoidalClosed.pre b).app E ≫ (ihomCurryIso A' B' E).hom) ≫
        (CategoryTheory.ihom B').map ((MonoidalClosed.pre f).app E) ≫
          (MonoidalClosed.pre g).app ((CategoryTheory.ihom A).obj E) := by
  have hw := NatTrans.congr_app (congrArg (fun k ↦ MonoidalClosed.pre k) w) E
  simp only [pre_map, NatTrans.comp_app] at hw
  rw [← Category.assoc, hw, Category.assoc, pre_tensorHom_app_comp_ihomCurryIso_hom,
    Category.assoc _ (ihomCurryIso _ _ _).hom]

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
  have hc := curry_square (A := X) (A' := Y)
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
  rw [mappingSpaceLevelSmashIso_hom_app, mappingSpaceLevelSmashIso_hom_app]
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

end TauCeti.SymmetricSpectrum
