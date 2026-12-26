/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-! # Inner product space structure on `ULift`

Basic Mathlib typeclass wrapper transporting Inner and InnerProductSpace instances across Lean
ULift universe wrappers via projection.

## Implementation Notes

Informal mathematics treats the scalar field as living in every universe, whereas Lean requires
ULift instances.
-/

@[expose] public section

namespace PhysProof

variable {𝕜 : Type*} {E : Type*}

noncomputable instance ULift.instInner [Inner 𝕜 E] : Inner 𝕜 (ULift E) where
  inner x y := inner 𝕜 x.down y.down

/-- Establishes `ULift` (ULift) in Inner product space structure on `ULift`. -/
@[simp]
lemma ULift.inner_def [Inner 𝕜 E] (x y : ULift E) :
    inner 𝕜 x y = inner 𝕜 x.down y.down := rfl

/-- Establishes `ULift` (ULift) in Inner product space structure on `ULift`. -/
@[simp]
lemma ULift.inner_up [Inner 𝕜 E] (x y : E) :
    inner 𝕜 (ULift.up x) (ULift.up y) = inner 𝕜 x y := rfl

noncomputable instance ULift.instInnerProductSpace [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    InnerProductSpace 𝕜 (ULift E) where
  norm_sq_eq_re_inner x := by
    change ‖x.down‖ ^ 2 = RCLike.re (inner 𝕜 x.down x.down)
    exact InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y r := InnerProductSpace.smul_left x.down y.down r

section SanityCheck
universe u_E u_𝕜

noncomputable example (𝕜 : Type u_𝕜) [RCLike 𝕜] :
    InnerProductSpace 𝕜 (ULift.{u_E} 𝕜) := inferInstance

noncomputable example (𝕜 : Type u_𝕜) [RCLike 𝕜] (E : Type u_E)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    InnerProductSpace 𝕜 (ULift.{u_E} 𝕜) := inferInstance

end SanityCheck

end PhysProof

end
