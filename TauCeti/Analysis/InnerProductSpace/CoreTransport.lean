/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Transporting inner-product cores

A positive-definite Hermitian form over an `RCLike` field can be transported along an arbitrary
linear equivalence. The equivalence is not required to be unitary with respect to the source form.
-/

public section

namespace InnerProductSpace.Core

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

set_option warn.classDefReducibility false in
/-- Transport a positive-definite Hermitian form along a linear equivalence. -/
def transport (H : InnerProductSpace.Core 𝕜 V) (P : V ≃ₗ[𝕜] W) :
    InnerProductSpace.Core 𝕜 W where
  inner x y := H.inner (P.symm x) (P.symm y)
  conj_inner_symm x y := H.conj_inner_symm _ _
  re_inner_nonneg x := H.re_inner_nonneg _
  add_left x y z := by
    simpa only [map_add] using H.add_left (P.symm x) (P.symm y) (P.symm z)
  smul_left x y r := by
    simpa only [map_smul] using H.smul_left (P.symm x) (P.symm y) r
  definite x hx := by
    apply P.symm.injective
    simpa using H.definite (P.symm x) hx

@[simp]
theorem transport_inner (H : InnerProductSpace.Core 𝕜 V) (P : V ≃ₗ[𝕜] W) (x y : W) :
    (H.transport P).inner x y = H.inner (P.symm x) (P.symm y) :=
  (rfl)

end InnerProductSpace.Core
