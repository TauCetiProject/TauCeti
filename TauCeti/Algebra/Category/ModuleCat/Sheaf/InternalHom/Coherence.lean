/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Composition
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import TauCeti.CategoryTheory.Monoidal.Closed.Naturality

/-!
# Iterated pullback of internal Hom on ringed spaces

The two successive internal-Hom comparisons agree with the comparison along the composite
after transporting both arguments by the canonical pullback isomorphism. In particular,
for endomorphisms of a finite locally free module, passage to a fibre gives the same
identification whether performed directly or through an intermediate base change.

This extends `TauCeti.AlgebraicGeometry.pullback_ihomComparison_comp` to ringed spaces
using the monoidality of
`SheafOfModules.pullbackComp` and `CategoryTheory.Functor.ihomComparison_app_comp_map`.
-/

public section

open CategoryTheory MonoidalClosed TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace SheafOfModules

universe u

variable {X Y Z : TopCat.{u}}
  {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}}
  {𝒪Z : Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u}}
  {f : Y ⟶ X} {g : Z ⟶ Y}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))
  (ψ : ringCatSheaf 𝒪Y ⟶
    ((Opens.map g).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Z))

/-- The internal-Hom comparison respects composition of morphisms of ringed spaces,
without flatness or finiteness assumptions on either step. -/
@[reassoc]
theorem pullback_ihomComparison_comp (M N : SheafOfModules.{u} (ringCatSheaf 𝒪X)) :
    (pullback ψ).map (((pullback φ).ihomComparison M).app N) ≫
        ((pullback ψ).ihomComparison ((pullback φ).obj M)).app ((pullback φ).obj N) ≫
        (ihom ((pullback ψ).obj ((pullback φ).obj M))).map ((pullbackComp φ ψ).hom.app N) =
      (pullbackComp φ ψ).hom.app ((ihom M).obj N) ≫
        ((pullback (pushforwardCompHom φ ψ)).ihomComparison M).app N ≫
        (pre ((pullbackComp φ ψ).hom.app M)).app ((pullback (pushforwardCompHom φ ψ)).obj N) := by
  rw [← Category.assoc, ← Functor.ihomComparison_comp]
  exact Functor.ihomComparison_app_comp_map _ _ (pullbackComp φ ψ).hom M N
    (NatTrans.IsMonoidal.tensor (τ := (pullbackComp φ ψ).hom) _ _)

end SheafOfModules
