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

The two trace formulas are the comparisons `TauCeti.rightTrace_eq_rightTrace_comp` and
`TauCeti.leftTrace_eq_leftTrace_comp` of the traces for two pivotal structures, applied to `u • P`
and `P`. The pivotal isomorphisms of `u • P` are given by
`TauCeti.PivotalCategory.smul_pivotalIsoApp`. The dimension formulas follow by taking the trace of
the identity.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti.PivotalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (P : PivotalCategory C) (u : Aut (LaxMonoidalFunctor.of (𝟭 C)))

/-- The right trace of `f` for the twisted pivotal structure `u • P` is the right trace of `u_X ≫ f`
for `P`. -/
@[simp low]
theorem rightTrace_smul {X : C} (f : X ⟶ X) :
    @rightTrace C _ _ _ (u • P) X f =
      rightTrace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app X ≫ f) := by
  have h := (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.naturality f
  simp only [Functor.id_map] at h
  refine Eq.trans ?_ (congrArg rightTrace h)
  rw [rightTrace_eq_rightTrace_comp (u • P) P f]
  simp [smul_pivotalIsoApp]

/-- The left trace of `f` for the twisted pivotal structure `u • P` is the left trace of
`u_X⁻¹ ≫ f` for `P`. -/
@[simp low]
theorem leftTrace_smul {X : C} (f : X ⟶ X) :
    @leftTrace C _ _ _ (u • P) X f =
      leftTrace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.inv.app X ≫ f) := by
  rw [leftTrace_eq_leftTrace_comp (u • P) P f]
  simp [smul_pivotalIsoApp]

/-- The right dimension for the twisted pivotal structure `u • P` is the right trace of `u` for
`P`. -/
@[simp low]
theorem rightDim_smul (X : C) :
    @rightDim C _ _ _ (u • P) X =
      rightTrace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app X) :=
  (@rightTrace_id C _ _ _ (u • P) X).symm.trans <|
    (rightTrace_smul P u (𝟙 X)).trans (congrArg rightTrace (Category.comp_id _))

/-- The left dimension for the twisted pivotal structure `u • P` is the left trace of `u⁻¹` for
`P`. -/
@[simp low]
theorem leftDim_smul (X : C) :
    @leftDim C _ _ _ (u • P) X =
      leftTrace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.inv.app X) :=
  (@leftTrace_id C _ _ _ (u • P) X).symm.trans <|
    (leftTrace_smul P u (𝟙 X)).trans (congrArg leftTrace (Category.comp_id _))

end TauCeti.PivotalCategory
