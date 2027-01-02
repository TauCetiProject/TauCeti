/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.Algebra.Category.GradedModuleCat.Opposite
public import TauCeti.Algebra.Homology.Ext.Map.Iso

/-!
# Internal shifts of extensions over the ordinary double opposite

The natural comparison between shifting and restricting scalars also commutes
with the induced action on extensions. This is the compatibility required for
products with shifted targets.

Adapted from the unpublished `KoszulLeftShiftTransport.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace TauCeti.InternalGrading

open CategoryTheory CategoryTheory.Abelian GradedModuleCat

universe w w' z u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ)

local notation "GG" => G.opposite.opposite
local notation "F₀" => leftDoubleEquivalence G

variable [h₂ : HasExt.{w} (GradedModuleCat.{z} G.opposite.opposite.piece)]
  [h₀ : HasExt.{w'} (GradedModuleCat.{z} G.piece)]

include h₂ h₀

/-- Transporting an already shifted class and shifting its transported class agree after the
canonical comparison on both endpoints. -/
theorem leftDoubleShift_mapExt (p : ℤ) {M N : GradedModuleCat.{z} (GG).piece} {n : ℕ}
    (x : Ext.{w} M N n) :
    extAddEquivOfIso (leftDoubleShift G p M) (leftDoubleShift G p N) n
        (((x.mapExactFunctor (shiftFunctor (𝒜 := (GG).piece) p) :
          Ext.{w} (M.shiftObj p) (N.shiftObj p) n).mapExactFunctor (F₀).functor) : Ext.{w'} _ _ n) =
      ((x.mapExactFunctor (F₀).functor : Ext.{w'} _ _ n).mapExactFunctor
        (shiftFunctor (𝒜 := G.piece) p) : Ext.{w'} _ _ n) := by
  rw [← Ext.comp_mapExactFunctor x (shiftFunctor p) (F₀).functor,
    ← Ext.comp_mapExactFunctor x (F₀).functor (shiftFunctor p)]
  exact (leftDoubleShiftIso G p).extAddEquivOfIso_mapExactFunctor x

end TauCeti.InternalGrading
