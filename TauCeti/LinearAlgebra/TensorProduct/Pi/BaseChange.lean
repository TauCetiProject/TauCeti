/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Scalar extension and reindexing of finite coordinate modules
-/

public section

open scoped TensorProduct

namespace TensorProduct

universe u v w

/-- Extend coefficients of a finite coordinate module and reindex along an equivalence. -/
noncomputable def piBaseChangeEquiv {R₀ : Type u} {R₁ : Type w}
    [CommSemiring R₀] [CommSemiring R₁] (ι κ : Type v) [Finite ι] (e : ι ≃ κ) (f : R₀ →+* R₁) :
    let := f.toAlgebra
    R₁ ⊗[R₀] (ι → R₀) ≃ₗ[R₁] (κ → R₁) := by
  classical
  let := f.toAlgebra
  let := Fintype.ofFinite ι
  exact (TensorProduct.piScalarRight R₀ R₁ R₁ ι).trans
    (LinearEquiv.piCongrLeft' R₁ (fun _ ↦ R₁) e)

@[simp]
theorem piBaseChangeEquiv_tmul_apply {R₀ : Type u} {R₁ : Type w}
    [CommSemiring R₀] [CommSemiring R₁] {ι κ : Type v} [Finite ι] (e : ι ≃ κ)
    (f : R₀ →+* R₁) (r : R₁) (v : ι → R₀) (k : κ) :
    let := f.toAlgebra
    piBaseChangeEquiv ι κ e f (r ⊗ₜ[R₀] v) k = r * f (v (e.symm k)) := by
  let := f.toAlgebra
  simp [piBaseChangeEquiv, LinearEquiv.piCongrLeft', Equiv.piCongrLeft',
    Algebra.smul_def, mul_comm, RingHom.algebraMap_toAlgebra]

end TensorProduct
