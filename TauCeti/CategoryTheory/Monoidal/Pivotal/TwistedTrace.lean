/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Torsor
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace

/-!
# Traces for a twisted pivotal structure

A monoidal automorphism `u` of the identity functor twists a pivotal structure `P` to `u • P`. The
right trace of `f` for `u • P` is the right trace of `u ≫ f` for `P`, and the left trace of `f` is
the left trace of `u⁻¹ ≫ f`. In particular the dimensions for `u • P` are the traces of `u` and of
`u⁻¹` for `P`.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti.PivotalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) (P : PivotalCategory C)

/-- The right trace of `f` for the twisted pivotal structure `u • P` is the right trace of `u_X ≫ f`
for `P`. -/
theorem rightTrace_smul {X : C} (f : X ⟶ X) :
    @rightTrace C _ _ _ (u • P) X f =
      rightTrace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app X ≫ f) := by
  rw [rightTrace_eq_rightTrace_comp (u • P) P f, smul_pivotalIsoApp, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.app_hom]
  exact congrArg rightTrace ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.naturality f)

/-- The left trace of `f` for the twisted pivotal structure `u • P` is the left trace of
`u_X⁻¹ ≫ f` for `P`. -/
theorem leftTrace_smul {X : C} (f : X ⟶ X) :
    @leftTrace C _ _ _ (u • P) X f =
      leftTrace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.inv.app X ≫ f) := by
  rw [leftTrace_eq_leftTrace_comp (u • P) P f, smul_pivotalIsoApp, Iso.trans_inv, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.app_inv]

/-- The right dimension for the twisted pivotal structure `u • P` is the right trace of `u` for
`P`. -/
theorem rightDim_smul (X : C) :
    @rightDim C _ _ _ (u • P) X =
      rightTrace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app X) := by
  rw [rightDim_eq_rightTrace (u • P) P X, smul_pivotalIsoApp, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.app_hom]

/-- The left dimension for the twisted pivotal structure `u • P` is the left trace of `u⁻¹` for
`P`. -/
theorem leftDim_smul (X : C) :
    @leftDim C _ _ _ (u • P) X =
      leftTrace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.inv.app X) := by
  rw [leftDim_eq_leftTrace (u • P) P X, smul_pivotalIsoApp, Iso.trans_inv, Iso.hom_inv_id_assoc,
    Iso.app_inv]

end TauCeti.PivotalCategory
