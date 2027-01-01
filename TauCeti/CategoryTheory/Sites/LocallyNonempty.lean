/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.CoversTop

/-!
# Functors of sites that preserve locally nonempty sheaves

A sheaf of sets `F` on a site `(D, K)` is locally nonempty if the objects over which it has a
section cover the site (`CategoryTheory.GrothendieckTopology.CoversTop`). For a functor
`u : C ⥤ D` to `(D, K)` from a site `(C, J)`, the presheaf `F ∘ u` on `C` need not be locally
nonempty. This file defines the class `CategoryTheory.Functor.PreservesLocallyNonempty u J K` of
functors for which it is, for all locally nonempty sheaves `F`. If `u` is continuous, so that
`F ∘ u` is again a sheaf, this condition suffices for torsors on `D` to restrict to torsors on `C`
(`CategoryTheory.Sheaf.Torsor.restrict`).

Cocontinuous functors satisfy it. So do the continuous functors whose pushforward preserves locally
surjective morphisms of sheaves of sets, since a sheaf is locally nonempty exactly when its morphism
to the constant sheaf with value a point is locally surjective.
This second criterion covers functors that are not cocontinuous, such as base change along a finite
étale morphism of schemes on the big sites of a topology at least as fine as the étale topology.

## Main declarations

* `CategoryTheory.Functor.PreservesLocallyNonempty`: the class.
* `CategoryTheory.Functor.PreservesLocallyNonempty.of_isLocallySurjective`: the criterion by locally
  surjective morphisms.
* `CategoryTheory.Functor.PreservesLocallyNonempty.comp` and
  `CategoryTheory.Functor.PreservesLocallyNonempty.of_natTrans`: stability under composition, and
  under natural transformations to a functor in the class.
* `CategoryTheory.Functor.PreservesLocallyNonempty.overPullback_comp`: on slice sites, if base
  change along `f` and along `g` are in the class, so is base change along `g ≫ f`.
* `CategoryTheory.GrothendieckTopology.coversTop_iff_isLocallySurjective`: a presheaf of sets is
  locally nonempty exactly when its morphism to the constant presheaf with value a point is locally
  surjective.
-/

public section

open CategoryTheory Opposite

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- The objects over which a presheaf of sets `F` has a section cover the site if and only if the
morphism from `F` to the constant presheaf with value a point is locally surjective. -/
theorem GrothendieckTopology.coversTop_iff_isLocallySurjective (J : GrothendieckTopology C)
    {F : Cᵒᵖ ⥤ Type w} (φ : F ⟶ (Functor.const _).obj PUnit) :
    (J.CoversTop fun U : {U : C // Nonempty (F.obj (op U))} ↦ U.val) ↔
      Presheaf.IsLocallySurjective J φ := by
  have h (U : C) (s : PUnit) : Presheaf.imageSieve φ (U := U) s =
      Sieve.ofObjects (fun V : {V : C // Nonempty (F.obj (op V))} ↦ V.val) U := by
    ext V f
    exact ⟨fun ⟨t, _⟩ ↦ ⟨⟨V, ⟨t⟩⟩, ⟨𝟙 V⟩⟩, fun ⟨⟨_, ⟨t⟩⟩, ⟨g⟩⟩ ↦ ⟨F.map g.op t, rfl⟩⟩
  exact ⟨fun hF ↦ ⟨fun {U} s ↦ h U s ▸ hF U⟩,
    fun _ U ↦ h U PUnit.unit ▸ Presheaf.imageSieve_mem J φ (U := op U) PUnit.unit⟩

namespace Functor

/-- A functor `u : C ⥤ D` between sites `(C, J)` and `(D, K)` preserves locally nonempty sheaves
of sets in `Type w` if, for every sheaf `F` on `D` such that the objects over which `F` has a
section cover `D`, the objects `U` of `C` such that `F` has a section over `u(U)` cover `C`. -/
class PreservesLocallyNonempty.{w', v, v', o, o'} {C : Type o} [Category.{v} C] {D : Type o'}
    [Category.{v'} D] (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D) :
    Prop where
  /-- If `F` is locally nonempty, then so is `F ∘ u`. -/
  coversTop (F : Sheaf K (Type w')) :
    (K.CoversTop fun V : {V : D // Nonempty (F.obj.obj (op V))} ↦ V.val) →
      J.CoversTop fun U : {U : C // Nonempty (F.obj.obj (op (u.obj U)))} ↦ U.val

namespace PreservesLocallyNonempty

variable (u : C ⥤ D) (v : D ⥤ E) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (L : GrothendieckTopology E)

/-- A cocontinuous functor preserves locally nonempty sheaves. -/
instance of_isCocontinuous [u.IsCocontinuous J K] : PreservesLocallyNonempty.{w} u J K where
  coversTop F hF := hF.of_isCocontinuous u F.obj

/-- A composite of functors that preserve locally nonempty sheaves, the second of them continuous,
preserves locally nonempty sheaves. -/
theorem comp [v.IsContinuous K L] [PreservesLocallyNonempty.{w} u J K]
    [PreservesLocallyNonempty.{w} v K L] : PreservesLocallyNonempty.{w} (u ⋙ v) J L where
  coversTop F hF := coversTop (u := u) ((v.sheafPushforwardContinuous (Type w) K L).obj F)
    (coversTop (u := v) F hF)

variable {u J K} in
/-- A functor with a natural transformation to one that preserves locally nonempty sheaves preserves
them too: sections over `u(U)` restrict to sections over `u'(U)`. -/
theorem of_natTrans {u' : C ⥤ D} (τ : u' ⟶ u) [PreservesLocallyNonempty.{w} u J K] :
    PreservesLocallyNonempty.{w} u' J K where
  coversTop F hF U := by
    refine J.superset_covering ?_ (coversTop (u := u) F hF U)
    rintro V - ⟨⟨W, ⟨x⟩⟩, ⟨g⟩⟩
    exact ⟨⟨W, ⟨F.obj.map (τ.app W).op x⟩⟩, ⟨g⟩⟩

variable {u J K} in
/-- A continuous functor whose pushforward preserves locally surjective morphisms of sheaves of
sets preserves locally nonempty sheaves. -/
theorem of_isLocallySurjective [u.IsContinuous J K]
    (h : ∀ {F G : Sheaf K (Type w)} (φ : F ⟶ G) [Sheaf.IsLocallySurjective φ],
      Sheaf.IsLocallySurjective ((u.sheafPushforwardContinuous (Type w) J K).map φ)) :
    PreservesLocallyNonempty.{w} u J K where
  coversTop F hF := by
    let G : Sheaf K (Type w) := ⟨(Functor.const _).obj PUnit,
      Presheaf.isSheaf_of_isTerminal K Limits.Types.isTerminalPUnit⟩
    let φ : F ⟶ G := ⟨{ app := fun _ ↦ ↾fun _ ↦ PUnit.unit }⟩
    have : Sheaf.IsLocallySurjective φ := (K.coversTop_iff_isLocallySurjective φ.hom).1 hF
    -- The pushforward of the constant sheaf `G` is constant by definition.
    exact (J.coversTop_iff_isLocallySurjective
      (F := ((u.sheafPushforwardContinuous (Type w) J K).obj F).obj)
      (((u.sheafPushforwardContinuous (Type w) J K).map φ).hom)).2 (h φ)

section OverPullback

variable [Limits.HasPullbacks C] {X Y Z : C}

/-- If base change along `f` and base change along `g` preserve locally nonempty sheaves on the
slice sites, so does base change along `g ≫ f`. -/
theorem overPullback_comp (f : Y ⟶ X) (g : Z ⟶ Y)
    [PreservesLocallyNonempty.{w} (Over.pullback f) (J.over X) (J.over Y)]
    [PreservesLocallyNonempty.{w} (Over.pullback g) (J.over Y) (J.over Z)] :
    PreservesLocallyNonempty.{w} (Over.pullback (g ≫ f)) (J.over X) (J.over Z) :=
  have := comp.{w} (Over.pullback f) (Over.pullback g) (J.over X) (J.over Y) (J.over Z)
  .of_natTrans (Over.pullbackComp g f).hom

/-- Base change along an identity preserves locally nonempty sheaves on the slice site. -/
instance overPullback_id :
    PreservesLocallyNonempty.{w} (Over.pullback (𝟙 X)) (J.over X) (J.over X) :=
  .of_natTrans Over.pullbackId.hom

end OverPullback

end PreservesLocallyNonempty

end Functor

end CategoryTheory
