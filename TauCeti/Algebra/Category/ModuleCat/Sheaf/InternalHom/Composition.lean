/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Composition
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor

import TauCeti.CategoryTheory.Monoidal.Closed.Naturality

/-!
# Composition of internal Hom comparisons for pullback

The internal Hom comparison for pullback of sheaves of modules along a composite morphism
of ringed spaces agrees with the successive comparisons. The canonical composition
isomorphism of pullback identifies the source, the target and the argument of the two
comparisons. This gives the composition law for flat base change of sheaf Hom
(Stacks Project, Tag 0C6I) at the level of morphisms, for arbitrary sheaves of modules.

The proof uses `CategoryTheory.Functor.ihomComparison_comp` and transports that comparison
along the monoidal natural isomorphism `SheafOfModules.pullbackComp`.
-/

public section

open CategoryTheory MonoidalClosed TopologicalSpace

universe u

namespace TauCeti.SheafOfModules

open _root_.SheafOfModules

noncomputable section

variable {X Y Z : TopCat.{u}}
  {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}}
  {𝒪Z : Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u}}
  {f : Y ⟶ X} {g : Z ⟶ Y}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))
  (ψ : ringCatSheaf 𝒪Y ⟶
    ((Opens.map g).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Z))
  [(pushforward.{u} φ).IsRightAdjoint] [(pushforward.{u} ψ).IsRightAdjoint]

/-- The internal Hom comparison along the composite of two morphisms of ringed spaces agrees
with the two successive comparisons through the canonical composition isomorphism of pullback. -/
@[reassoc]
theorem pullback_ihomComparison_comp (M N : _root_.SheafOfModules.{u} (ringCatSheaf 𝒪X)) :
    let F := pullback.{u} φ
    let G := pullback.{u} ψ
    let H := pullback.{u} (F := Opens.map f ⋙ Opens.map g) (R := ringCatSheaf 𝒪Z)
      (φ ≫ ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).map ψ)
    letI : H.LaxMonoidal :=
      (pullbackCompBraided (𝒪X := 𝒪X) (𝒪Y := 𝒪Y) (𝒪Z := 𝒪Z) φ ψ).toLaxMonoidal
    let e := pullbackComp.{u} φ ψ
    G.map ((F.ihomComparison M).app N) ≫
        (G.ihomComparison (F.obj M)).app (F.obj N) ≫
        (ihom ((F ⋙ G).obj M)).map (e.hom.app N) =
      e.hom.app ((ihom M).obj N) ≫ (H.ihomComparison M).app N ≫
        (pre (e.hom.app M)).app (H.obj N) := by
  dsimp only
  have h := (pullback.{u} φ ⋙ pullback.{u} ψ).ihomComparison_app_comp_map _
    (pullbackComp.{u} φ ψ).hom M N
    (NatTrans.IsMonoidal.tensor (τ := (pullbackComp.{u} φ ψ).hom) M ((ihom M).obj N))
  rw [Functor.ihomComparison_comp, Category.assoc] at h
  exact h

end

end TauCeti.SheafOfModules
