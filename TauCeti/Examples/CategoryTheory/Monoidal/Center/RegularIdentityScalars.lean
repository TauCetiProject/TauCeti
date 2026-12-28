/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Regular.IdentityScalars

/-! # Scalar automorphisms of the regular identity: usage examples -/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe w v u

namespace TauCeti.Examples

variable (k : Type w) [Field k] [IsAlgClosed k]
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
  [Limits.HasKernels (Center C)]
  [(Center.forget C).PreservesMonomorphisms] [Simple (𝟙_ C)]
  [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

example (c : kˣ) (X : C) :
    ((regularIdentityAutMulEquivUnits k C).symm c).asIso.hom.hom.app X =
      (c : k) • 𝟙 (((RegularBimoduleFunctor.ofCenter C).obj
        (𝟙_ (Center C))).toFunctor.obj X) := by
  simp

example (c : kˣ) (X : C) :
    ((regularIdentityAutMulEquivUnits k C).symm c).asIso.inv.hom.app X =
      (↑(c⁻¹) : k) • 𝟙 (((RegularBimoduleFunctor.ofCenter C).obj
        (𝟙_ (Center C))).toFunctor.obj X) := by
  simp

example (c d : kˣ) :
    regularIdentityAutMulEquivUnits k C
        ((regularIdentityAutMulEquivUnits k C).symm c *
          (regularIdentityAutMulEquivUnits k C).symm d) = c * d := by
  simp

example (c : kˣ) (hc : c ≠ 1) :
    (regularIdentityAutMulEquivUnits k C).symm c ≠ 1 := by
  intro h
  apply hc
  simpa using congrArg (regularIdentityAutMulEquivUnits k C) h

end TauCeti.Examples
