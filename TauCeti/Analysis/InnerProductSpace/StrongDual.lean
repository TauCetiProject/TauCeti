/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The inner product on the dual of a Hilbert space

The operator norm on the dual `StrongDual 𝕜 E` of a Hilbert space `E` comes from the inner product

`⟪φ, ψ⟫ = ⟪ψ♯, φ♯⟫`,

where `φ♯ = (InnerProductSpace.toDual 𝕜 E).symm φ` is the vector representing `φ`
(`StrongDual.innerProductSpace`, `StrongDual.inner_eq`). The order of the two
arguments is exchanged because the Riesz isomorphism is conjugate linear. This is the metric on the
dual of a Hermitian vector space.

The structure extends the normed space structure of `StrongDual 𝕜 E` and is not a global instance.
Use `attribute [local instance] StrongDual.innerProductSpace`.
-/

public section

open scoped InnerProductSpace

namespace StrongDual

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

variable (𝕜 E) in
/-- The inner product `⟪φ, ψ⟫ = ⟪ψ♯, φ♯⟫` on the dual of a Hilbert space, whose norm is the
operator norm. -/
@[expose, implicit_reducible]
noncomputable def innerProductSpace : InnerProductSpace 𝕜 (StrongDual 𝕜 E) where
  __ : NormedSpace 𝕜 (StrongDual 𝕜 E) := inferInstance
  inner φ ψ := ⟪(InnerProductSpace.toDual 𝕜 E).symm ψ, (InnerProductSpace.toDual 𝕜 E).symm φ⟫_𝕜
  norm_sq_eq_re_inner φ := by
    rw [← norm_sq_eq_re_inner (𝕜 := 𝕜), LinearIsometryEquiv.norm_map]
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left _ _ _ := by rw [map_add, inner_add_right]
  smul_left _ _ _ := by rw [LinearIsometryEquiv.map_smulₛₗ, inner_smul_right]

attribute [local instance] innerProductSpace

/-- The inner product of two functionals is that of the vectors representing them, in the opposite
order. -/
theorem inner_eq (φ ψ : StrongDual 𝕜 E) : ⟪φ, ψ⟫_𝕜 =
    ⟪(InnerProductSpace.toDual 𝕜 E).symm ψ, (InnerProductSpace.toDual 𝕜 E).symm φ⟫_𝕜 :=
  (rfl)

/-- The inner product of two functionals is the value of the second at the vector representing the
first. -/
theorem inner_eq_apply (φ ψ : StrongDual 𝕜 E) :
    ⟪φ, ψ⟫_𝕜 = ψ ((InnerProductSpace.toDual 𝕜 E).symm φ) := by
  rw [inner_eq, InnerProductSpace.toDual_symm_apply]

/-- The inner product of the functionals represented by `v` and `w` is `⟪w, v⟫`. -/
@[simp]
theorem inner_toDual_toDual (v w : E) :
    ⟪InnerProductSpace.toDual 𝕜 E v, InnerProductSpace.toDual 𝕜 E w⟫_𝕜 = ⟪w, v⟫_𝕜 := by
  rw [inner_eq, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

end StrongDual
