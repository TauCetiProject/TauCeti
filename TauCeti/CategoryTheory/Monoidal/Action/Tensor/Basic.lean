/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Action.Basic

/-!
# Tensor compatibility for coherent actions

`TauCeti.TensorAction` equips a coherent left action with strong monoidal action functors.
Its action on morphisms, associator and unit comparison are monoidal natural transformations.
The underlying coherence is Mathlib's `MonoidalLeftAction`; no strictness is imposed.
For a group `G`, an action of `Discrete G` therefore acts by tensor autoequivalences.
The action associator points from the translate by `g * h` to the successive translates;
its inverse is the multiplication comparison of a coherent group action.

The convention follows Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories* (2015),
Definitions 2.7.1 and 4.15.1. This interface allows algebra objects to be transported coherently
by the action functors.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TauCeti

variable (S C : Type*) [Category* S] [MonoidalCategory S] [Category* C]
  [MonoidalCategory C] [MonoidalLeftAction S C]

/-- Tensor compatibility for a coherent left action. The action functors are strong monoidal;
the action on arrows of the acting category and both coherence comparisons are monoidal.
For `S = Discrete G`, this is a coherent action of `G` by tensor autoequivalences. -/
class TensorAction where
  /-- The strong monoidal structure of each action functor. -/
  monoidal (s : S) : (actionLeft C s).Monoidal
  /-- Arrows of the acting category act by monoidal natural transformations. -/
  map_isMonoidal {s t : S} (f : s ⟶ t) :
    letI := monoidal s
    letI := monoidal t
    NatTrans.IsMonoidal ((curriedAction S C).map f)
  /-- The action associator respects the tensorators and tensor units. -/
  assoc_isMonoidal (s t : S) :
    letI := monoidal (s ⊗ t)
    letI := monoidal s
    letI := monoidal t
    NatTrans.IsMonoidal (actionLeftTensorIso C s t).hom
  /-- The action unit comparison respects the tensorator and tensor unit. -/
  unit_isMonoidal :
    letI := monoidal (𝟙_ S)
    NatTrans.IsMonoidal (actionUnitNatIso S C).hom

attribute [instance_reducible] TensorAction.monoidal
attribute [instance] TensorAction.monoidal TensorAction.map_isMonoidal
  TensorAction.assoc_isMonoidal TensorAction.unit_isMonoidal

end TauCeti
