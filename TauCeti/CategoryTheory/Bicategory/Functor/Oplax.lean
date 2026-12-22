/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Oplax

/-!
# Extensionality for oplax bicategory functors

Equality of the underlying prelax functors and of the comparison maps determines the functor.
-/

public section

universe u₁ v₁ w₁ u₂ v₂ w₂

namespace CategoryTheory.OplaxFunctor

open scoped Bicategory

/-- Functors with equal underlying prelax functors and heterogeneously equal comparison
maps are equal. -/
theorem hext {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] {F G : B ⥤ᵒᵖᴸ C}
    (hpre : F.toPrelaxFunctor = G.toPrelaxFunctor)
    (hid : ∀ a : B, HEq (F.mapId a) (G.mapId a))
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), HEq (F.mapComp f g) (G.mapComp f g)) :
    F = G := by
  cases F with | mk Fpre Fid Fcomp =>
  cases G with | mk Gpre Gid Gcomp =>
  dsimp only at hpre
  subst hpre
  have hid' : @Fid = @Gid := by funext a; exact eq_of_heq (hid a)
  subst hid'
  have hcomp' : @Fcomp = @Gcomp := by funext a b c f g; exact eq_of_heq (hcomp f g)
  subst hcomp'
  rfl

end CategoryTheory.OplaxFunctor
