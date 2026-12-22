/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Lowering the regularity of a diffeomorphism

A diffeomorphism can be viewed at a weaker differentiability order, with the same
forward and inverse maps.
-/

public section

open scoped ContDiff Manifold

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {m n : ℕ∞ω}

/-- A `C^n` diffeomorphism as a `C^m` diffeomorphism for `m ≤ n`. -/
def ofLE (e : M ≃ₘ^n⟮I, J⟯ N) (h : m ≤ n) : M ≃ₘ^m⟮I, J⟯ N where
  toEquiv := e.toEquiv
  contMDiff_toFun := e.contMDiff.of_le h
  contMDiff_invFun := e.symm.contMDiff.of_le h

/-- Lowering the regularity does not change the underlying function. -/
@[simp]
theorem coe_ofLE (e : M ≃ₘ^n⟮I, J⟯ N) (h : m ≤ n) : ⇑(e.ofLE h) = ⇑e := (rfl)

/-- Lowering the regularity commutes with taking the inverse diffeomorphism. -/
@[simp]
theorem ofLE_symm (e : M ≃ₘ^n⟮I, J⟯ N) (h : m ≤ n) : (e.ofLE h).symm = e.symm.ofLE h :=
  (rfl)

end Diffeomorph
