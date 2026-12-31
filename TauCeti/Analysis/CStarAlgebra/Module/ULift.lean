/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Unitary

/-!
# Hilbert C⋆-modules in larger universes

The copy `ULift E` of a Hilbert C⋆-module `E` in a larger universe is a Hilbert C⋆-module over the
same coefficient algebra, unitarily equivalent to `E`.

## Main declarations

* `CStarModule.instULift`: the Hilbert C⋆-module structure on `ULift E`.
* `TauCeti.CStarModuleUnitary.ulift`: the unitary `ULift E ≅ E`.
-/

public section

universe w

/-- The lift of a Hilbert C⋆-module to another universe, with `⟪x, y⟫_A = ⟪x.down, y.down⟫_A`. -/
instance CStarModule.instULift {A E : Type*} [NonUnitalSemiring A] [StarRing A] [Module ℂ A]
    [AddCommGroup E] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    [CStarModule A E] : CStarModule A (ULift.{w} E) where
  inner x y := inner A x.down y.down
  inner_add_right := CStarModule.inner_add_right
  inner_self_nonneg := CStarModule.inner_self_nonneg
  inner_self := CStarModule.inner_self.trans ULift.down_inj
  inner_smul_right := CStarModule.inner_smul_right
  inner_smul_right_complex := CStarModule.inner_smul_right_complex
  star_inner x y := CStarModule.star_inner x.down y.down
  norm_eq_sqrt_norm_inner_self x := CStarModule.norm_eq_sqrt_norm_inner_self x.down

/-- The inner product of the lift is the inner product of the underlying vectors. -/
theorem ULift.inner_eq {A E : Type*} [NonUnitalSemiring A] [StarRing A] [Module ℂ A]
    [AddCommGroup E] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    [CStarModule A E] (x y : ULift.{w} E) : inner A x y = inner A x.down y.down :=
  (rfl)

@[simp]
theorem ULift.inner_up_up {A E : Type*} [NonUnitalSemiring A] [StarRing A] [Module ℂ A]
    [AddCommGroup E] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    [CStarModule A E] (x y : E) : inner A (ULift.up.{w} x) (ULift.up y) = inner A x y :=
  (rfl)

namespace TauCeti.CStarModuleUnitary

variable (A E : Type*) [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [Norm A] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- The unitary between the lift of a Hilbert C⋆-module to another universe and the module. -/
def ulift : CStarModuleUnitary A (ULift.{w} E) E where
  toLinearIsometryEquiv := .ulift ℂ E
  inner_map_map' x y := (ULift.inner_eq x y).symm

variable {A E}

@[simp]
theorem ulift_apply (x : ULift.{w} E) : ulift A E x = x.down := (rfl)

@[simp]
theorem ulift_symm_apply (x : E) : (ulift.{w} A E).symm x = .up x :=
  (symm_apply_eq _).2 (ulift_apply _).symm

end TauCeti.CStarModuleUnitary
