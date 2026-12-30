/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Equivariant diffeomorphisms

A diffeomorphism `e : M ≃ N` between manifolds on which `Γ` acts is equivariant when
`e (g • x) = g • e x`. Its inverse is then equivariant too, so equivariant diffeomorphisms can be
inverted in constructions which are functorial for equivariant maps, and composites of equivariant
diffeomorphisms are equivariant.

## Main results

* `Diffeomorph.symm_apply_smul`: the inverse of an equivariant diffeomorphism is equivariant.
* `Diffeomorph.trans_apply_smul`: the composite of two equivariant diffeomorphisms is equivariant.
-/

public section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners 𝕜 F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] {n : ℕ∞ω}

/-- The inverse of an equivariant diffeomorphism is equivariant. -/
theorem symm_apply_smul {Γ : Type*} [SMul Γ M] [SMul Γ N] (e : M ≃ₘ^n⟮I, J⟯ N)
    (he : ∀ (g : Γ) x, e (g • x) = g • e x) (g : Γ) (y : N) : e.symm (g • y) = g • e.symm y :=
  Function.Semiconj.inverse_left (f := e) (ga := (g • ·)) (gb := (g • ·)) (he g)
    e.symm_apply_apply e.apply_symm_apply y

/-- The composite of two equivariant diffeomorphisms is equivariant. -/
theorem trans_apply_smul {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {K' : Type*} [TopologicalSpace K'] {J' : ModelWithCorners 𝕜 F' K'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace K' P]
    {Γ : Type*} [SMul Γ M] [SMul Γ N] [SMul Γ P] (e₁ : M ≃ₘ^n⟮I, J⟯ N) (e₂ : N ≃ₘ^n⟮J, J'⟯ P)
    (he₁ : ∀ (g : Γ) x, e₁ (g • x) = g • e₁ x) (he₂ : ∀ (g : Γ) y, e₂ (g • y) = g • e₂ y)
    (g : Γ) (x : M) : e₁.trans e₂ (g • x) = g • e₁.trans e₂ x := by
  rw [coe_trans, Function.comp_apply, Function.comp_apply, he₁, he₂]

end Diffeomorph
