/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.DoubleOrthogonal

/-!
# Restricting ordered tensors of right duals to quadratic relations

For a relation bimodule `R`, the balanced square of the right dual acts on `rightRelations R`
by the reversed tensor pairing. Its kernel is the quadratic orthogonal. Over a right
self-injective base every relation functional extends to the ambient square, so finite
projectivity of the letters on the right makes this restriction surjective. In particular
this applies over a semisimple base.

This is the linear algebra behind the degree-two comparison with Yoneda products. It uses
`BimoduleRightDual.tensorMap` and the orthogonal of `RelativeQuadraticAlgebra.Dual.Basic`.
Adapted from an unpublished formalization by The Tau Ceti contributors, following
Beilinson, Ginzburg and Soergel, *Koszul duality patterns in representation theory*,
Definition 2.8.1, in the right-module convention.
-/

public noncomputable section

namespace TauCeti.RelativeQuadraticAlgebra

open scoped BimoduleRightDual

variable {k S V : Type*} [CommRing k] [Ring S] [Algebra k S]
    [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
    [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "D" => BimoduleRightDual S
local notation "U" => BalancedTensorProduct k S (D V) (D V)

variable (R : Relations k S V)

/-- Pair a reversed tensor of functionals with the relations, viewed as a right submodule. -/
def dualTensorRestriction : U →ₗ[k] D (rightRelations R) :=
  LinearMap.lcomp k S (rightRelations R).subtype ∘ₗ BimoduleRightDual.tensorMap k S V V

/-- A relation is evaluated on its underlying balanced tensor. -/
@[simp] theorem dualTensorRestriction_apply (z : U) (r : rightRelations R) :
    dualTensorRestriction R z r = BimoduleRightDual.tensorMap k S V V z r.val := by
  rw [dualTensorRestriction, LinearMap.comp_apply, LinearMap.lcomp_apply, Submodule.subtype_apply]

/-- The kernel is the actual orthogonal relation space with scalars restricted to the ground
ring. This description needs neither finite generation nor projectivity. -/
theorem ker_dualTensorRestriction :
    LinearMap.ker (dualTensorRestriction R) =
      (rightRelations (orthogonal R)).restrictScalars k := by
  ext z
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_rightRelations_iff,
    mem_orthogonal_iff, BimoduleRightDual.tensorBimoduleMap_apply]
  constructor
  · intro h r hr
    simpa only [dualTensorRestriction_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun h (⟨r, (mem_rightRelations_iff R r).2 hr⟩ : rightRelations R)
  · intro h
    exact LinearMap.ext fun r ↦ (dualTensorRestriction_apply R z r).trans
      (h r.val ((mem_rightRelations_iff R r.val).1 r.prop))

/-- For finite projective letters, a functional on the relations is represented by a dual
tensor precisely when it extends to the balanced square. -/
theorem mem_range_dualTensorRestriction_iff [Module.Finite Sᵐᵒᵖ V] [Module.Projective Sᵐᵒᵖ V]
    (f : D (rightRelations R)) :
    f ∈ LinearMap.range (dualTensorRestriction R) ↔
      ∃ g : D (BalancedTensorProduct k S V V), g.comp (rightRelations R).subtype = f := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨BimoduleRightDual.tensorMap k S V V z,
      LinearMap.ext fun r ↦ (dualTensorRestriction_apply R z r).symm⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨z, rfl⟩ := (BimoduleRightDual.tensorEquiv k S V V).surjective g
    refine ⟨z, LinearMap.ext fun r ↦ ?_⟩
    rw [dualTensorRestriction_apply, BimoduleRightDual.tensorEquiv_apply,
      LinearMap.comp_apply, Submodule.subtype_apply]

/-- Right self-injectivity suffices to represent every functional on the relations by an
ordered tensor of duals of finite projective letters. -/
theorem dualTensorRestriction_surjective [Module.Finite Sᵐᵒᵖ V] [Module.Projective Sᵐᵒᵖ V]
    [Module.Injective Sᵐᵒᵖ S] : Function.Surjective (dualTensorRestriction R) :=
  fun f ↦ (mem_range_dualTensorRestriction_iff R f).2
    (Module.Injective.extension_property _ _ _ _ _ (rightRelations R).subtype_injective f)

end TauCeti.RelativeQuadraticAlgebra
