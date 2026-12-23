/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Operations

/-!
# Fixed families after scalar extension

For an arbitrary family over the new ring, the fixed-vector condition can be checked
on its coordinate matrix in a base-changed basis using the original system matrix.
-/

public section

open Module

universe u

namespace TauCeti.FrobeniusModuleCat

variable {A B : Type u} [CommRing A] [CommRing B] {σ : A →+* A} {τ : B →+* B}
  (M : FrobeniusModuleCat σ) {ι : Type*} (b : Basis ι A M.carrier)
  (f : A →+* B) (hf : f.comp σ = τ.comp f)

/-- A family is fixed after scalar extension exactly when its matrix of columns `X` in
the extended basis solves `f(A⁻¹) * τ(X) = X`, where `A` is the original system matrix. -/
theorem forall_extendScalars_frobenius_eq_self_iff [Fintype ι] [DecidableEq ι] {κ : Type*} :
    letI := f.toAlgebra
    ∀ v : κ → ((extendScalars f hf).obj M).carrier,
      (∀ i, ((extendScalars f hf).obj M).frobenius (v i) = v i) ↔
        f.mapMatrix ((M.systemMatrix b)⁻¹).val *
          ((b.baseChange B).toMatrix v).map τ = (b.baseChange B).toMatrix v := by
  let := f.toAlgebra
  intro v
  -- The carrier unfolds to B ⊗[A] M.carrier. Rewriting that dependent type would
  -- also transport the module structure, so supply the extended basis directly.
  have h := ((extendScalars f hf).obj M).forall_frobenius_eq_self_iff (b.baseChange B) v
  rw [M.systemMatrix_extendScalars b f hf, ← map_inv] at h
  simp only [Matrix.GeneralLinearGroup.map, Units.coe_map, RingHom.coe_toMonoidHom] at h
  exact h

end TauCeti.FrobeniusModuleCat
