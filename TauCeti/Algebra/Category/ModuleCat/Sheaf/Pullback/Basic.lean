/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additivity of pullback of sheaves of modules

Pullback of sheaves of modules along a morphism of ringed spaces is additive, since it is a
left adjoint and therefore preserves binary coproducts. The instance
`SheafOfModules.additive_pullback` requires no flatness hypothesis.

Along a final continuous functor of sites, pullback of sheaves of modules preserves the unit:
`TauCeti.SheafOfModules.pullbackObjUnitIso φ` is the isomorphism `φ^* S ≅ R` given by Mathlib's
comparison map `SheafOfModules.pullbackObjUnitToUnit φ`.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace TauCeti

noncomputable section

namespace SheafOfModules

section Unit

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(_root_.SheafOfModules.pushforward.{u} φ).IsRightAdjoint] [F.Final]

/-- Pullback of sheaves of modules along a final continuous functor of sites preserves the unit:
`φ^* S ≅ R`, the isomorphism being Mathlib's comparison map
`SheafOfModules.pullbackObjUnitToUnit φ`. -/
@[expose] def pullbackObjUnitIso :
    (_root_.SheafOfModules.pullback.{u} φ).obj (_root_.SheafOfModules.unit S) ≅
      _root_.SheafOfModules.unit R :=
  asIso (_root_.SheafOfModules.pullbackObjUnitToUnit φ)

@[simp]
lemma pullbackObjUnitIso_hom :
    (pullbackObjUnitIso φ).hom = _root_.SheafOfModules.pullbackObjUnitToUnit φ :=
  rfl

end Unit

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))
  [(_root_.SheafOfModules.pushforward.{u} φ).IsRightAdjoint]

/-- Pullback of sheaves of modules along a morphism of ringed spaces is additive. -/
instance _root_.SheafOfModules.additive_pullback :
    (_root_.SheafOfModules.pullback φ).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (_root_.SheafOfModules.pullback φ)
  Functor.additive_of_preservesBinaryBiproducts _

end SheafOfModules

end

end TauCeti
