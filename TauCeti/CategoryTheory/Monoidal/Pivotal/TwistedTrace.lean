/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Torsor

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

If `P` is spherical and `u` is an involution, then `u • P` is spherical
(`TauCeti.PivotalCategory.sphericalCategory_smul`). Whenever both are spherical, the trace of `f`
for `u • P` is the trace of `u ≫ f` for `P`, and the quantum dimension of `X` is the trace of `u_X`
(`TauCeti.PivotalCategory.trace_smul`, `TauCeti.PivotalCategory.quantumDim_smul`).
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

/-! ### Spherical structures -/

variable {u} in
/-- **The twist of a spherical pivotal structure by an involution is spherical.** -/
theorem sphericalCategory_smul [SphericalCategory C] (hu : u * u = 1) :
    @SphericalCategory C _ _ _ (u • P) :=
  @SphericalCategory.mk C _ _ _ (u • P) fun f => by
    have h : (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.inv =
        (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom := by
      rw [← Iso.symm_hom, ← Aut.inv_asIso, ← map_inv, inv_eq_of_mul_eq_one_left hu]
    rw [leftTrace_smul, rightTrace_smul, h, ← trace_eq_leftTrace, ← trace_eq_rightTrace]

variable [SphericalCategory C] [h : @SphericalCategory C _ _ _ (u • P)]

/-- If `P` and `u • P` are spherical, then the trace of `f` for `u • P` is the trace of `u_X ≫ f`
for `P`. -/
@[simp low]
theorem trace_smul {X : C} (f : X ⟶ X) :
    @trace C _ _ _ (u • P) h X f =
      trace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app X ≫ f) :=
  (@trace_eq_rightTrace C _ _ _ (u • P) h X f).trans <|
    (rightTrace_smul P u f).trans (trace_eq_rightTrace _).symm

/-- If `P` and `u • P` are spherical, then the quantum dimension of `X` for `u • P` is the trace of
`u_X` for `P`. -/
@[simp low]
theorem quantumDim_smul (X : C) :
    @quantumDim C _ _ _ (u • P) h X =
      trace (X := X) ((LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app X) :=
  (@quantumDim_eq_rightDim C _ _ _ (u • P) h X).trans <|
    (rightDim_smul P u X).trans (trace_eq_rightTrace _).symm

end TauCeti.PivotalCategory
