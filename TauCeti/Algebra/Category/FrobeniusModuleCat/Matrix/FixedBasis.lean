/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Operations

/-!
# Fixed families after scalar extension

Fixed bases remain fixed under compatible base change. For an arbitrary family over the
new ring, the fixed-vector condition can be checked on its coordinate matrix in a
base-changed basis using the original system matrix.
-/

public section

open Module

universe u

namespace TauCeti.FrobeniusModuleCat

variable {A B : Type u} [CommRing A] [CommRing B] {σ : A →+* A} {τ : B →+* B}
  (M : FrobeniusModuleCat σ) {ι : Type*} (b : Basis ι A M.carrier)
  (f : A →+* B) (hf : f.comp σ = τ.comp f)

/-- Fixed bases remain fixed under compatible scalar extension, including reduction. -/
theorem frobenius_baseChange_eq_self (i : ι) (hb : M.frobenius (b i) = b i) :
    letI := f.toAlgebra
    ((extendScalars f hf).obj M).frobenius (b.baseChange B i) = b.baseChange B i := by
  let := f.toAlgebra
  rw [Basis.baseChange_apply]
  exact (extendScalars_frobenius_one_tmul f hf M (b i)).trans (by rw [hb])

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
  let N := (extendScalars f hf).obj M
  let c : Basis ι B N.carrier := b.baseChange B
  have he (i : κ) := N.repr_frobenius c (v i)
  dsimp only [N, c] at he
  rw [M.systemMatrix_extendScalars b f hf, ← map_inv] at he
  constructor
  · intro h
    exact Matrix.ext fun i j ↦ (congrFun (he j) i).symm.trans
      (congrArg (fun x ↦ c.repr x i) (h j))
  · intro h j
    apply c.repr.injective
    exact Finsupp.ext fun i ↦ (congrFun (he j) i).trans (Matrix.ext_iff.mpr h i j)

end TauCeti.FrobeniusModuleCat
