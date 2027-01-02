/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.CategoryTheory.Comma.Over.LeftPullback
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Slice

/-!
# Base change in the over category of schemes

Mathlib proves stability of `LocallyOfFiniteType` and `QuasiCompact` under `Limits.pullback`,
which yields `LocallyOfFiniteType (pullback.snd Y.hom f)` and `CompactSpace (pullback Y.hom f)`
directly. Because `CategoryTheory.Over.pullback` is not reducible, typeclass search on objects of
`Over S'` obtained via `(Over.pullback f).obj Y` does not unfold the underlying scheme or
structure morphism automatically. This file registers the corresponding instances on
`((Over.pullback f).obj Y).hom` and `((Over.pullback f).obj Y).left` for arbitrary base-change
morphisms of schemes.

The left-ordered presentation `Over.mk (pullback.fst g f)` inherits properness,
relative smooth dimension, and geometric connectedness from `f`.

## Main declarations

* `TauCeti.AlgebraicGeometry.locallyOfFiniteType_over_pullback_obj_hom`: base change along any
  morphism of schemes preserves `LocallyOfFiniteType` on structure morphisms in `Over`.
* `TauCeti.AlgebraicGeometry.flat_over_pullback_obj_hom`: base change along any morphism of
  schemes preserves `Flat` on structure morphisms in `Over`.
* `TauCeti.AlgebraicGeometry.geometricallyIntegral_over_pullback_obj_hom`: base change along any
  morphism of schemes preserves `GeometricallyIntegral` on structure morphisms in `Over`.
* `TauCeti.AlgebraicGeometry.compactSpace_over_pullback_obj_left`: base change along a
  quasi-compact morphism of schemes preserves `CompactSpace` on underlying schemes in `Over`.
* The scoped diagram-object instances transfer compactness and quasi-separatedness to the
  underlying diagrams of slice schemes, including after base change. The scoped instances
  `TauCeti.AlgebraicGeometry.isAffineHom_comp_over_forget_map` and
  `TauCeti.AlgebraicGeometry.isAffineHom_comp_over_pullback_forget_map` do the same for affine
  transition maps.
* `Over.Hom.pullbackMapLeftIsoMorphismRestrict` compares base change along an open immersion
  with restriction via `Scheme.Hom.morphismRestrictArrowIso`.
* `Over.Hom.isIso_pullback_map_iff_of_isOpenImmersion` applies this comparison to isomorphisms.
* `Over.pullback_map_injective_of_isSchemeTheoreticallyDominant` uses schematic density and
  separatedness to prove injectivity on morphisms.
* `Over.universallyClosed_whiskerLeft_left`: left whiskering preserves universal closedness
  on the underlying morphisms.
* `CategoryTheory.Over.exists_isPullback_lift_map_toUnit_comp_counit`: every point of `X` is a point
  `a` with values in a field `K`, and the fibre over `a` of the projection `X ×_S Y ⟶ X` is the base
  change `Y_K`.
* `TauCeti.AlgebraicGeometry.isFinite_of_isPullback_of_comp_eq`: if `X'` and `Y'` are the base
  changes of `X` and `Y` along `S' ⟶ S`, then the base change `f' : X' ⟶ Y'` of a finite
  `S`-morphism `f : X ⟶ Y` is finite.
* `CategoryTheory.Over.flat_tensorHom_left`, `CategoryTheory.Over.surjective_tensorHom_left` and
  `CategoryTheory.Over.locallyOfFinitePresentation_tensorHom_left`: the tensor product `a ⊗ₘ b` over
  the base inherits these properties of the underlying morphisms of `a` and `b`. They are instances,
  so instance search finds them for iterated tensor powers of an fppf cover.
* `CategoryTheory.Over.exists_preimage_leftPullback`: a pair of points of `V` and `Z` with the
  same image in `Y` comes from a point of the fibre product `Over.leftPullback v g`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

universe u

/-- The underlying morphism of left whiskering in the slice is universally closed whenever the
underlying morphism being whiskered is universally closed. -/
instance CategoryTheory.Over.universallyClosed_whiskerLeft_left {S : Scheme.{u}}
    (G : Over S) {C T : Over S} (p : C ⟶ T) [UniversallyClosed p.left] :
    UniversallyClosed (G ◁ p).left :=
  MorphismProperty.of_isPullback (P := @UniversallyClosed) (Over.isPullback_whiskerLeft G p)
    inferInstance

/-- Left whiskering in the slice preserves finiteness on underlying morphisms. -/
instance CategoryTheory.Over.isFinite_whiskerLeft_left {S : Scheme.{u}}
    (G : Over S) {C T : Over S} (p : C ⟶ T) [IsFinite p.left] : IsFinite (G ◁ p).left :=
  MorphismProperty.of_isPullback (P := @IsFinite) (Over.isPullback_whiskerLeft G p) inferInstance

/-- Left whiskering in the slice preserves flatness on underlying morphisms. -/
instance CategoryTheory.Over.flat_whiskerLeft_left {S : Scheme.{u}}
    (G : Over S) {C T : Over S} (p : C ⟶ T) [Flat p.left] : Flat (G ◁ p).left :=
  MorphismProperty.of_isPullback (P := @Flat) (Over.isPullback_whiskerLeft G p) inferInstance

/-- Left whiskering in the slice preserves local finite presentation on underlying morphisms. -/
instance CategoryTheory.Over.locallyOfFinitePresentation_whiskerLeft_left {S : Scheme.{u}}
    (G : Over S) {C T : Over S} (p : C ⟶ T) [LocallyOfFinitePresentation p.left] :
    LocallyOfFinitePresentation (G ◁ p).left :=
  MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    (Over.isPullback_whiskerLeft G p) inferInstance

/-- Left whiskering in the slice preserves open immersions on underlying morphisms. -/
instance CategoryTheory.Over.isOpenImmersion_whiskerLeft_left {S : Scheme.{u}}
    (G : Over S) {C T : Over S} (p : C ⟶ T) [IsOpenImmersion p.left] :
    IsOpenImmersion (G ◁ p).left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (Over.isPullback_whiskerLeft G p)
    inferInstance

/-- **Every point of a scheme is a point with values in a field.** Every point `x` of `X` is the
image of a point `a : Spec K ⟶ X` over `S` with values in a field `K`, and the base change `Y_K` is
the fibre of the projection `X ×_S Y ⟶ X` over `a`, by the slice `y ↦ (a, y)`. The underlying
morphism of `a` is called `b`. -/
theorem CategoryTheory.Over.exists_isPullback_lift_map_toUnit_comp_counit {S : Scheme.{u}}
    (X Y : Over S) (x : X.left) :
    ∃ (K : Type u) (_ : Field K) (s : Spec (.of K) ⟶ S)
      (a : (Over.map s).obj (𝟙_ (Over (Spec (.of K)))) ⟶ X) (b : Spec (.of K) ⟶ X.left),
      IsPullback
        (CartesianMonoidalCategory.lift
          ((Over.map s).map (SemiCartesianMonoidalCategory.toUnit _) ≫ a)
          ((Over.mapPullbackAdj s).counit.app Y)).left
        ((Over.pullback s).obj Y).hom (pullback.fst X.hom Y.hom) b ∧
      a.left = b ∧ b (IsLocalRing.closedPoint K) = x ∧
        s (IsLocalRing.closedPoint K) = X.hom x := by
  obtain ⟨K, _, b, hb⟩ : ∃ (K : Type u) (_ : Field K) (b : Spec (.of K) ⟶ X.left),
      b (IsLocalRing.closedPoint K) = x :=
    ⟨_, inferInstance, X.left.fromSpecResidueField x, Scheme.fromSpecResidueField_apply _ _⟩
  obtain ⟨a, ha⟩ : ∃ a : (Over.map (b ≫ X.hom)).obj (𝟙_ (Over (Spec (.of K)))) ⟶ X, a.left = b :=
    ⟨Over.homMk b (by simp), Over.homMk_left _ _⟩
  have H := Over.isPullback_lift_map_toUnit_comp_counit (Y := Y) (b ≫ X.hom) a
  rw [ha, Over.fst_left] at H
  exact ⟨K, inferInstance, b ≫ X.hom, a, b, H, ha, hb,
    (Scheme.Hom.comp_apply _ _ _).trans (congrArg (fun y ↦ X.hom y) hb)⟩

/-- The tensor product of morphisms over `S` with flat underlying morphisms has flat underlying
morphism. -/
instance CategoryTheory.Over.flat_tensorHom_left {S : Scheme.{u}} {X Y U V : Over S}
    (a : X ⟶ Y) (b : U ⟶ V) [Flat a.left] [Flat b.left] : Flat (a ⊗ₘ b).left :=
  MorphismProperty.tensorHom_left _ inferInstance inferInstance

/-- The tensor product of morphisms over `S` with surjective underlying morphisms has surjective
underlying morphism. -/
instance CategoryTheory.Over.surjective_tensorHom_left {S : Scheme.{u}} {X Y U V : Over S}
    (a : X ⟶ Y) (b : U ⟶ V) [Surjective a.left] [Surjective b.left] :
    Surjective (a ⊗ₘ b).left :=
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  MorphismProperty.tensorHom_left _ inferInstance inferInstance

/-- The tensor product of morphisms over `S` whose underlying morphisms are locally of finite
presentation has underlying morphism locally of finite presentation. -/
instance CategoryTheory.Over.locallyOfFinitePresentation_tensorHom_left {S : Scheme.{u}}
    {X Y U V : Over S} (a : X ⟶ Y) (b : U ⟶ V) [LocallyOfFinitePresentation a.left]
    [LocallyOfFinitePresentation b.left] : LocallyOfFinitePresentation (a ⊗ₘ b).left :=
  MorphismProperty.tensorHom_left _ inferInstance inferInstance

namespace CategoryTheory.Over.Hom

variable {T S : Scheme.{u}} {X Y : Over S} (m : X ⟶ Y) (j : T ⟶ S) [IsOpenImmersion j]

/-- The underlying arrow of base change along an open immersion `j` is isomorphic to
the restriction of the underlying arrow of `m` over the inverse image of `j.opensRange`. -/
noncomputable def pullbackMapLeftIsoMorphismRestrict :
    Arrow.mk ((Over.pullback j).map m).left ≅ Arrow.mk (m.left ∣_ Y.hom ⁻¹ᵁ j.opensRange) :=
  let sq := Over.isPullback_pullback_map_left j m
  (m.left.morphismRestrictArrowIso _ sq.w.symm
    (Scheme.preimage_opensRange_of_isPullback sq)).symm ≪≫
      morphismRestrictEq m.left
        (Scheme.preimage_opensRange_of_isPullback (IsPullback.of_hasPullback Y.hom j).flip).symm

/-- The inverse comparison on sources respects the projections to `X.left`. -/
@[reassoc (attr := simp)]
theorem pullbackMapLeftIsoMorphismRestrict_inv_left_fst :
    (m.pullbackMapLeftIsoMorphismRestrict j).inv.left ≫ pullback.fst X.hom j =
      (m.left ⁻¹ᵁ (Y.hom ⁻¹ᵁ j.opensRange)).ι := by
  have sq := Over.isPullback_pullback_map_left j m
  have h (U : Y.left.Opens) (e : (pullback.fst Y.hom j).opensRange = U) :
      ((m.left.morphismRestrictArrowIso _ sq.w.symm
        (Scheme.preimage_opensRange_of_isPullback sq)).symm ≪≫
        morphismRestrictEq m.left e).inv.left ≫ pullback.fst X.hom j = (m.left ⁻¹ᵁ U).ι := by
    subst U
    simp only [morphismRestrictEq, eqToIso_refl, Iso.trans_refl, Iso.symm_inv,
      Scheme.Hom.morphismRestrictArrowIso_hom_left_comp]
  exact h _ _

/-- The inverse comparison on targets respects the projections to `Y.left`. -/
@[reassoc (attr := simp)]
theorem pullbackMapLeftIsoMorphismRestrict_inv_right_fst :
    (m.pullbackMapLeftIsoMorphismRestrict j).inv.right ≫ pullback.fst Y.hom j =
      (Y.hom ⁻¹ᵁ j.opensRange).ι := by
  have sq := Over.isPullback_pullback_map_left j m
  have h (U : Y.left.Opens) (e : (pullback.fst Y.hom j).opensRange = U) :
      ((m.left.morphismRestrictArrowIso _ sq.w.symm
        (Scheme.preimage_opensRange_of_isPullback sq)).symm ≪≫
        morphismRestrictEq m.left e).inv.right ≫ pullback.fst Y.hom j = U.ι := by
    subst U
    simp only [morphismRestrictEq, eqToIso_refl, Iso.trans_refl, Iso.symm_inv,
      Scheme.Hom.morphismRestrictArrowIso_hom_right_comp]
  exact h _ _

/-- Base change of `m` along the open immersion `j` is an isomorphism exactly when its
underlying morphism restricts to an isomorphism over the inverse image of `j.opensRange`. -/
theorem isIso_pullback_map_iff_of_isOpenImmersion :
    IsIso ((Over.pullback j).map m) ↔ IsIso (m.left ∣_ Y.hom ⁻¹ᵁ j.opensRange) := by
  have h : IsIso ((Over.pullback j).map m).left ↔ IsIso ((Over.pullback j).map m) := by
    simpa only [Over.forget_map] using
      isIso_iff_of_reflects_iso ((Over.pullback j).map m) (Over.forget _)
  exact h.symm.trans (Arrow.isIso_iff_isIso_of_isIso (m.pullbackMapLeftIsoMorphismRestrict j).hom)

end CategoryTheory.Over.Hom

/-- Base change is injective on morphisms from a scheme with schematically dense pullback
to a separated target over the same base. -/
theorem CategoryTheory.Over.pullback_map_injective_of_isSchemeTheoreticallyDominant
    {T S : Scheme.{u}} (j : T ⟶ S) {X Y : Over S} [IsSeparated Y.hom]
    [IsSchemeTheoreticallyDominant (pullback.fst X.hom j)] :
    Function.Injective ((Over.pullback j).map : (X ⟶ Y) → _) := by
  intro f g h
  exact Over.OverMorphism.ext (TauCeti.ext_of_isSchemeTheoreticallyDominant (pullback.fst X.hom j)
    Y.hom ((Over.w f).trans (Over.w g).symm) ((Over.pullback_map_eq_map_iff j f g).mp h))

/-- Every pair of points of `V` and `Z` with the same image in `Y` comes from a point of the
fibre product `V ×_Y Z = Over.leftPullback v g` of morphisms of `S`-schemes. -/
theorem CategoryTheory.Over.exists_preimage_leftPullback {S : Scheme.{u}} {V Y Z : Over S}
    (v : V ⟶ Y) (g : Z ⟶ Y) {p : V.left} {z : Z.left} (h : v.left p = g.left z) :
    ∃ w : (Over.leftPullback v g).left,
      (Over.leftPullbackFst v g).left w = p ∧ (Over.leftPullbackSnd v g).left w = z :=
  Scheme.Pullback.exists_preimage_pullback p z h

namespace TauCeti

namespace AlgebraicGeometry

/-- The structure morphism of a left-ordered base change of a proper map is proper. -/
instance isProper_over_mk_pullback_fst_hom {S T X : Scheme.{u}} (g : T ⟶ S) (f : X ⟶ S)
    [IsProper f] : IsProper (Over.mk (pullback.fst g f)).hom :=
  inferInstanceAs (IsProper (pullback.fst g f))

/-- The structure morphism of a left-ordered base change retains its smooth relative dimension. -/
instance smoothOfRelativeDimension_over_mk_pullback_fst_hom {S T X : Scheme.{u}}
    {n : ℕ} (g : T ⟶ S) (f : X ⟶ S) [SmoothOfRelativeDimension n f] :
    SmoothOfRelativeDimension n (Over.mk (pullback.fst g f)).hom :=
  inferInstanceAs (SmoothOfRelativeDimension n (pullback.fst g f))

/-- A left-ordered base change of a geometrically connected map has geometrically connected
structure morphism. -/
instance geometricallyConnected_over_mk_pullback_fst_hom {S T X : Scheme.{u}}
    (g : T ⟶ S) (f : X ⟶ S) [GeometricallyConnected f] :
    GeometricallyConnected (Over.mk (pullback.fst g f)).hom :=
  inferInstanceAs (GeometricallyConnected (pullback.fst g f))

/-- Base change along any morphism of schemes preserves `LocallyOfFiniteType` of the structure
morphism of an object in `Over S`. -/
instance locallyOfFiniteType_over_pullback_obj_hom {S S' : Scheme.{u}} (f : S' ⟶ S)
    (Y : Over S) [LocallyOfFiniteType Y.hom] :
    LocallyOfFiniteType ((Over.pullback f).obj Y).hom := by
  dsimp only [Over.pullback, Over.mk_hom]
  infer_instance

/-- The base change of a proper structure morphism in `Over` is proper. -/
instance isProper_over_pullback_obj_hom {S S' : Scheme.{u}} (f : S' ⟶ S)
    (Y : Over S) [IsProper Y.hom] :
    IsProper ((Over.pullback f).obj Y).hom := by
  dsimp only [Over.pullback, Over.mk_hom]
  infer_instance

/-- The base change of a flat structure morphism in `Over` is flat. -/
instance flat_over_pullback_obj_hom {S S' : Scheme.{u}} (f : S' ⟶ S)
    (Y : Over S) [Flat Y.hom] : Flat ((Over.pullback f).obj Y).hom := by
  dsimp only [Over.pullback, Over.mk_hom]
  infer_instance

/-- The base change in `Over` of a geometrically integral structure morphism is geometrically
integral. -/
instance geometricallyIntegral_over_pullback_obj_hom {S S' : Scheme.{u}} (f : S' ⟶ S)
    (Y : Over S) [GeometricallyIntegral Y.hom] :
    GeometricallyIntegral ((Over.pullback f).obj Y).hom :=
  inferInstanceAs (GeometricallyIntegral (Limits.pullback.snd Y.hom f))

/-- The base change of a locally finitely presented structure morphism in `Over` is
locally finitely presented. -/
instance locallyOfFinitePresentation_over_pullback_obj_hom {S S' : Scheme.{u}} (f : S' ⟶ S)
    (Y : Over S) [LocallyOfFinitePresentation Y.hom] :
    LocallyOfFinitePresentation ((Over.pullback f).obj Y).hom := by
  dsimp only [Over.pullback, Over.mk_hom]
  infer_instance

/-- The base change of a quasi-compact structure morphism in `Over` is quasi-compact. -/
instance quasiCompact_over_pullback_obj_hom {S S' : Scheme.{u}} (f : S' ⟶ S)
    (Y : Over S) [QuasiCompact Y.hom] :
    QuasiCompact ((Over.pullback f).obj Y).hom := by
  dsimp only [Over.pullback, Over.mk_hom]
  infer_instance

/-- The base change of a quasi-separated structure morphism in `Over` is quasi-separated. -/
instance quasiSeparated_over_pullback_obj_hom {S S' : Scheme.{u}} (f : S' ⟶ S)
    (Y : Over S) [QuasiSeparated Y.hom] :
    QuasiSeparated ((Over.pullback f).obj Y).hom := by
  dsimp only [Over.pullback, Over.mk_hom]
  infer_instance

/-- A base change of a quasi-compact object in `Over` to a quasi-compact scheme has
quasi-compact underlying space. -/
instance compactSpace_over_pullback_obj_left_of_quasiCompact {S S' : Scheme.{u}}
    (f : S' ⟶ S) (Y : Over S) [QuasiCompact Y.hom] [CompactSpace S'] :
    CompactSpace ((Over.pullback f).obj Y).left :=
  QuasiCompact.compactSpace_of_compactSpace ((Over.pullback f).obj Y).hom

/-- A base change of a quasi-separated object in `Over` to a quasi-separated scheme has
quasi-separated underlying space. -/
instance quasiSeparatedSpace_over_pullback_obj_left_of_quasiSeparated {S S' : Scheme.{u}}
    (f : S' ⟶ S) (Y : Over S) [QuasiSeparated Y.hom] [QuasiSeparatedSpace S'] :
    QuasiSeparatedSpace ((Over.pullback f).obj Y).left :=
  quasiSeparatedSpace_of_quasiSeparated ((Over.pullback f).obj Y).hom

/-- Base change along a quasi-compact morphism of schemes preserves quasi-compactness of the
underlying topological space of an object in `Over S`. -/
instance compactSpace_over_pullback_obj_left {S S' : Scheme.{u}} (f : S' ⟶ S) [QuasiCompact f]
    (Y : Over S) [CompactSpace Y.left] :
    CompactSpace ((Over.pullback f).obj Y).left := by
  dsimp only [Over.pullback, Over.mk_left]
  exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst Y.hom f)

/-- Base change along a quasi-separated morphism preserves quasi-separatedness of the
underlying scheme of an object of the slice. -/
instance quasiSeparatedSpace_over_pullback_obj_left {S S' : Scheme.{u}}
    (f : S' ⟶ S) [QuasiSeparated f] (Y : Over S) [QuasiSeparatedSpace Y.left] :
    QuasiSeparatedSpace ((Over.pullback f).obj Y).left := by
  dsimp only [Over.pullback, Over.mk_left]
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst Y.hom f)

/-- Forgetting the structure morphisms preserves compactness at a stage of a slice diagram. -/
scoped instance compactSpace_comp_over_forget_obj {I : Type*} [Category I] {S : Scheme.{u}}
    (D : I ⥤ Over S) (i : I) [CompactSpace (D.obj i).left] :
    CompactSpace ((D ⋙ Over.forget S).obj i) :=
  inferInstanceAs (CompactSpace (D.obj i).left)

/-- Forgetting the structure morphisms preserves quasi-separatedness at a stage. -/
scoped instance quasiSeparatedSpace_comp_over_forget_obj {I : Type*} [Category I] {S : Scheme.{u}}
    (D : I ⥤ Over S) (i : I) [QuasiSeparatedSpace (D.obj i).left] :
    QuasiSeparatedSpace ((D ⋙ Over.forget S).obj i) :=
  inferInstanceAs (QuasiSeparatedSpace (D.obj i).left)

/-- Base change by a quasi-compact morphism preserves compactness at a stage. -/
scoped instance compactSpace_comp_over_pullback_forget_obj {I : Type*} [Category I]
    {S X : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] (D : I ⥤ Over S) (i : I)
    [CompactSpace (D.obj i).left] : CompactSpace ((D ⋙ Over.pullback f ⋙ Over.forget X).obj i) :=
  compactSpace_over_pullback_obj_left f (D.obj i)

/-- Base change by a quasi-separated morphism preserves quasi-separatedness at a stage. -/
scoped instance quasiSeparatedSpace_comp_over_pullback_forget_obj {I : Type*} [Category I]
    {S X : Scheme.{u}} (f : X ⟶ S) [QuasiSeparated f] (D : I ⥤ Over S) (i : I)
    [QuasiSeparatedSpace (D.obj i).left] :
    QuasiSeparatedSpace ((D ⋙ Over.pullback f ⋙ Over.forget X).obj i) :=
  quasiSeparatedSpace_over_pullback_obj_left f (D.obj i)

/-- Forgetting the structure maps of a slice diagram preserves affine transition maps. -/
scoped instance isAffineHom_comp_over_forget_map {I : Type*} [Category I] {S : Scheme.{u}}
    (D : I ⥤ Over S) {i j : I} (g : i ⟶ j) [IsAffineHom (D.map g).left] :
    IsAffineHom ((D ⋙ Over.forget S).map g) :=
  inferInstanceAs (IsAffineHom (D.map g).left)

/-- Base change followed by forgetting the structure maps preserves affine transition maps. -/
scoped instance isAffineHom_comp_over_pullback_forget_map {I : Type*} [Category I]
    {S X : Scheme.{u}} (f : X ⟶ S) (D : I ⥤ Over S) {i j : I} (g : i ⟶ j)
    [IsAffineHom (D.map g).left] : IsAffineHom ((D ⋙ Over.pullback f ⋙ Over.forget X).map g) :=
  inferInstanceAs (IsAffineHom ((Over.pullback f).map (D.map g)).left)

/-- **A finite morphism stays finite after base change of the base scheme**, in particular after
extending the constants along a field extension `K'/K`. If `X' = X ×_S S'` and `Y' = Y ×_S S'`
along `p : S' ⟶ S`, and the `S'`-morphism `f' : X' ⟶ Y'` satisfies `πY ∘ f' = f ∘ πX`, then the
square formed by `πX`, `f'`, `f` and `πY` is cartesian (`CategoryTheory.IsPullback.of_bot`), so
`f'` is finite when `f` is. -/
theorem isFinite_of_isPullback_of_comp_eq {S S' X Y X' Y' : Scheme.{u}} [X.Over S] [Y.Over S]
    [X'.Over S'] [Y'.Over S'] {p : S' ⟶ S} {πX : X' ⟶ X} {πY : Y' ⟶ Y} {f : X ⟶ Y} [f.IsOver S]
    {f' : X' ⟶ Y'} [f'.IsOver S'] (hX : IsPullback πX (X' ↘ S') (X ↘ S) p)
    (hY : IsPullback πY (Y' ↘ S') (Y ↘ S) p) (w : πX ≫ f = f' ≫ πY) [IsFinite f] :
    IsFinite f' :=
  MorphismProperty.of_isPullback (IsPullback.of_bot (by simpa only [comp_over] using hX) w hY) ‹_›

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

/-- The canonical comparison for two successive base changes is a pullback square. -/
theorem isPullback_pullbackLeftPullbackSndIso_inv_fst
    {S T Z L : Scheme.{u}} (z : Z ⟶ S) (d : T ⟶ S) (t : L ⟶ T) :
    IsPullback
      ((pullbackLeftPullbackSndIso z d t).inv ≫
        pullback.fst (pullback.snd z d) t)
      (pullback.snd z (t ≫ d)) (pullback.snd z d) t := by
  refine IsPullback.of_iso_pullback ⟨?_⟩
    (pullbackLeftPullbackSndIso z d t).symm rfl ?_
  · simp [Category.assoc]
  · exact pullbackLeftPullbackSndIso_inv_snd_snd z d t


/-- Restricting the square for two successive base changes along compatible opens gives a
pullback square, compatibly with both open inclusions. -/
theorem restricted_composite_projection_square
    {S T Z L : Scheme.{u}} (z : Z ⟶ S) (d : T ⟶ S) (t : L ⟶ T)
    (VB : (pullback z d).Opens) (VL : (pullback z (t ≫ d)).Opens) (W : S.Opens)
    (hVL : VL = ((pullbackLeftPullbackSndIso z d t).inv ≫
      pullback.fst (pullback.snd z d) t) ⁻¹ᵁ VB)
    (q : VB.toScheme ⟶ (d ⁻¹ᵁ W).toScheme)
    (hq : q ≫ (d ⁻¹ᵁ W).ι = VB.ι ≫ pullback.snd z d) :
    let WL := t ⁻¹ᵁ (d ⁻¹ᵁ W)
    ∃ (nV : VL.toScheme ⟶ VB.toScheme) (qL : VL.toScheme ⟶ WL.toScheme),
      IsPullback nV qL q (t.resLE (d ⁻¹ᵁ W) WL le_rfl) ∧
      nV ≫ VB.ι = VL.ι ≫ (pullbackLeftPullbackSndIso z d t).inv ≫
        pullback.fst (pullback.snd z d) t ∧
      qL ≫ WL.ι = VL.ι ≫ pullback.snd z (t ≫ d) := by
  let WT := d ⁻¹ᵁ W
  let WL := t ⁻¹ᵁ WT
  let n := (pullbackLeftPullbackSndIso z d t).inv ≫ pullback.fst (pullback.snd z d) t
  have hn₂ : n ≫ pullback.snd z d = pullback.snd z (t ≫ d) ≫ t := by simp [n]
  have eVB : VB ≤ (pullback.snd z d) ⁻¹ᵁ WT := by
    intro x hx
    have hh := congrArg (fun k ↦ k ⟨x, hx⟩) hq
    -- Expose the underlying points of the open inclusions in the commutative square.
    change (q ⟨x, hx⟩).val = pullback.snd z d x at hh
    -- Expose preimage membership to use the pointwise square equality.
    change pullback.snd z d x ∈ WT
    rw [← hh]
    exact (q ⟨x, hx⟩).property
  have eVL : VL ≤ (pullback.snd z (t ≫ d)) ⁻¹ᵁ WL := by
    rw [hVL]
    have hh := congrArg (fun k ↦ k ⁻¹ᵁ WT) hn₂
    have hh' : n ⁻¹ᵁ ((pullback.snd z d) ⁻¹ᵁ WT) =
        (pullback.snd z (t ≫ d)) ⁻¹ᵁ (t ⁻¹ᵁ WT) := by
      simpa only [Scheme.Hom.comp_preimage] using hh
    exact (n.preimage_mono eVB).trans_eq hh'
  have hq' : (pullback.snd z d).resLE WT VB eVB = q := by
    rw [← cancel_mono WT.ι]
    exact (Scheme.Hom.resLE_comp_ι _ _).trans hq.symm
  refine ⟨n.resLE VB VL hVL.le, (pullback.snd z (t ≫ d)).resLE WL VL eVL, ?_, ?_,
    Scheme.Hom.resLE_comp_ι _ _⟩
  · have h := Scheme.Hom.isPullback_resLE
      (Scheme.Hom.isPullback_pullbackLeftPullbackSndIso_inv_fst z d t)
      (le_rfl : WL ≤ t ⁻¹ᵁ WT) eVB (UY := VL)
      (by rw [← hVL, inf_eq_left.mpr eVL])
    rw [hq'] at h
    exact h
  · simpa only [n, Category.assoc] using Scheme.Hom.resLE_comp_ι n hVL.le

/-- Restriction of an over-morphism commutes with a further base change, as an isomorphism
of arrows. -/
theorem restricted_composite_base_change
    {S T : Scheme.{u}} (d : T ⟶ S)
    (X₀ Y₀ : Over S) (f₀ : X₀ ⟶ Y₀)
    (V : Y₀.left.Opens) (W : S.Opens)
    (q : ((pullback.fst Y₀.hom d) ⁻¹ᵁ V).toScheme ⟶ (d ⁻¹ᵁ W).toScheme)
    (hq : q ≫ (d ⁻¹ᵁ W).ι =
      ((pullback.fst Y₀.hom d) ⁻¹ᵁ V).ι ≫ pullback.snd Y₀.hom d)
    (L : Scheme.{u}) (t : L ⟶ T) :
    let g := (((Over.pullback d).map f₀).left) ∣_
      ((pullback.fst Y₀.hom d) ⁻¹ᵁ V)
    let s := t.resLE (d ⁻¹ᵁ W) _ le_rfl
    Nonempty
      (Arrow.mk ((((Over.pullback (t ≫ d)).map f₀).left) ∣_
        ((pullback.fst Y₀.hom (t ≫ d)) ⁻¹ᵁ V)) ≅
      Arrow.mk (pullback.map (g ≫ q) s q s g (𝟙 _) (𝟙 _)
        (by simp) (by simp))) := by
  dsimp only
  let fT := ((Over.pullback d).map f₀).left
  let fL := ((Over.pullback (t ≫ d)).map f₀).left
  let VB := (pullback.fst Y₀.hom d) ⁻¹ᵁ V
  let UC := fT ⁻¹ᵁ VB
  let VL := (pullback.fst Y₀.hom (t ≫ d)) ⁻¹ᵁ V
  let UL := fL ⁻¹ᵁ VL
  let WT := d ⁻¹ᵁ W
  let WL := t ⁻¹ᵁ WT
  let nY := (pullbackLeftPullbackSndIso Y₀.hom d t).inv ≫
    pullback.fst (pullback.snd Y₀.hom d) t
  let nX := (pullbackLeftPullbackSndIso X₀.hom d t).inv ≫
    pullback.fst (pullback.snd X₀.hom d) t
  have hn : nX ≫ fT = fL ≫ nY := by
    apply pullback.hom_ext <;> simp [nX, nY, fT, fL, Over.pullback_map_left]
  have hqc : ((fT ∣_ VB) ≫ q) ≫ WT.ι = UC.ι ≫ pullback.snd X₀.hom d := by
    simp only [Category.assoc]
    -- Expose the local WT and VB aliases in the supplied restriction equation.
    rw [show q ≫ WT.ι = VB.ι ≫ pullback.snd Y₀.hom d from hq]
    simp only [morphismRestrict_ι_assoc, fT, Over.pullback_map_left, pullback.lift_snd]
    rfl
  have hVL : VL = nY ⁻¹ᵁ VB := by
    dsimp [VL, VB]
    rw [← Scheme.Hom.comp_preimage]
    simp [nY]
  have hUL : UL = nX ⁻¹ᵁ UC := by
    change fL ⁻¹ᵁ VL = nX ⁻¹ᵁ (fT ⁻¹ᵁ VB) -- Expose the source inverse images.
    rw [hVL]
    exact (congrArg (fun k ↦ k ⁻¹ᵁ VB) hn).symm
  obtain ⟨nB, qB, hB, hnB, hqB⟩ :=
    restricted_composite_projection_square Y₀.hom d t VB VL W hVL q hq
  obtain ⟨nC, qC, hC, hnC, hqC⟩ :=
    restricted_composite_projection_square X₀.hom d t UC UL W hUL ((fT ∣_ VB) ≫ q) hqc
  have hRT : (fT ∣_ VB) ≫ VB.ι = UC.ι ≫ fT := morphismRestrict_ι fT VB
  have hRL : (fL ∣_ VL) ≫ VL.ι = UL.ι ≫ fL := morphismRestrict_ι fL VL
  refine ⟨Arrow.isoMk hC.isoPullback hB.isoPullback ?_⟩
  dsimp only [Arrow.mk_hom]
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
    rw [reassoc_of% hC.isoPullback_hom_fst, hB.isoPullback_hom_fst]
    rw [← cancel_mono VB.ι]
    simp only [Category.assoc]
    rw [hRT, reassoc_of% hnC, hnB, reassoc_of% hRL]
    simpa only [nX, nY, Category.assoc] using congrArg (fun k ↦ UL.ι ≫ k) hn
  · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
    rw [hC.isoPullback_hom_snd, hB.isoPullback_hom_snd]
    rw [← cancel_mono WL.ι]
    rw [hqC, Category.assoc, hqB, reassoc_of% hRL]
    simp [fL, Over.pullback_map_left]

end AlgebraicGeometry.Scheme.Hom
