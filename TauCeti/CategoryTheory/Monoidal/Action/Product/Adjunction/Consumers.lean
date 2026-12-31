/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Product.Adjunction.Basic
public import TauCeti.CategoryTheory.Monoidal.Center.Basic

/-!
# Consumers of product-action adjunctions

These ordinary-import declarations exercise both one-sided rigidity variants on an arbitrary
`C`-`D` bimodule category, represented by its product action.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction
open CategoryTheory.Functor.LaxLeftLinear CategoryTheory.Functor.OplaxLeftLinear

namespace TauCeti

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction (C × Dᴹᵒᵖ) M]

/-- The identity adjunction of a `C`-`D` bimodule category acquires its left-adjoint bimodule
structure from left rigidity of `C` and right rigidity of `D`. -/
@[instance_reducible]
noncomputable def regularBimoduleIdentityLeftLinear [LeftRigidCategory C]
    [RightRigidCategory D] : (𝟭 M).LeftLinear (C × Dᴹᵒᵖ) :=
  (Adjunction.id).leftAdjointBimoduleLinear (C := C) (D := D)

/-- The same identity adjunction also exercises the right-adjoint construction under the
opposite one-sided rigidity assumptions. -/
@[instance_reducible]
noncomputable def regularBimoduleIdentityRightLinear [RightRigidCategory C]
    [LeftRigidCategory D] : (𝟭 M).LeftLinear (C × Dᴹᵒᵖ) :=
  (Adjunction.id).rightAdjointBimoduleLinear (C := C) (D := D)

/-- The one-sided regular-module consumer: restrict the regular left action along the first
projection `C × Cᴹᵒᵖ ⥤ C`. For a central rigid object, the adjunction between tensoring on the
right by the object and by its right dual acquires the product-action left-linear structure. -/
@[instance_reducible]
noncomputable def centralTensorLeftAdjointBimoduleLinear [RigidCategory C]
    (Z : Center C) :
    letI := Functor.restrictMonoidalLeftAction (CategoryTheory.Prod.fst C Cᴹᵒᵖ) C
    (tensorRight (Z.1)).LeftLinear (C × Cᴹᵒᵖ) := by
  letI := Functor.restrictMonoidalLeftAction (CategoryTheory.Prod.fst C Cᴹᵒᵖ) C
  letI := Functor.restrictLaxLeftLinear (CategoryTheory.Prod.fst C Cᴹᵒᵖ)
    (tensorRight (Z.1)ᘁ)
  exact (tensorRightAdjunction (Z.1) (Z.1)ᘁ).leftAdjointBimoduleLinear
    (C := C) (D := C)

end TauCeti
