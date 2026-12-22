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

/-- The right trace for the twisted pivotal structure `u • P`. -/
theorem rightTrace_smul {X : C} (f : X ⟶ X) :
    @rightTrace C _ _ _ (u • P) X f =
      rightTrace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app X ≫ f) := by
  have hu : f ≫ (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app X =
      (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app X ≫ f :=
    (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.naturality f
  rw [@rightTrace_eq_pivotalIsoApp C _ _ _ (u • P), rightTrace_eq_pivotalIsoApp,
    smul_pivotalIsoApp, ← hu, Iso.trans_hom, Iso.app_hom]
  simp only [Functor.id_obj, comp_whiskerRight, Category.assoc]

/-- The left trace for the twisted pivotal structure `u • P`. -/
theorem leftTrace_smul {X : C} (f : X ⟶ X) :
    @leftTrace C _ _ _ (u • P) X f =
      leftTrace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.inv.app X ≫ f) := by
  rw [@leftTrace_eq_pivotalIsoApp C _ _ _ (u • P), leftTrace_eq_pivotalIsoApp,
    smul_pivotalIsoApp, Iso.trans_inv, Iso.app_inv]
  simp only [Functor.id_obj, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The right dimension for the twisted pivotal structure `u • P` is the right trace of `u`. -/
theorem rightDim_smul (X : C) :
    @rightDim C _ _ _ (u • P) X =
      rightTrace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app X) := by
  rw [← @rightTrace_id C _ _ _ (u • P), rightTrace_smul]
  exact congrArg _ (Category.comp_id _)

/-- The left dimension for the twisted pivotal structure `u • P` is the left trace of `u⁻¹`. -/
theorem leftDim_smul (X : C) :
    @leftDim C _ _ _ (u • P) X =
      leftTrace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.inv.app X) := by
  rw [← @leftTrace_id C _ _ _ (u • P), leftTrace_smul]
  exact congrArg _ (Category.comp_id _)

end TauCeti.PivotalCategory
