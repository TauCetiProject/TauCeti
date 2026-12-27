/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# Tensors in an extension of scalars and semilinear families of maps

Let `σ : A →+* B` be a ring homomorphism and `P` an `A`-module. A linear form `f` on `P` induces the
`B`-linear form `b ⊗ x ↦ b * σ (f x)` on `B ⊗_{A,σ} P`, depending `σ`-semilinearly on `f`. If `P`
is finite projective, contracting with these forms determines an element of `N ⊗ (B ⊗_{A,σ} P)` and
a `B`-linear map `M → N ⊗ (B ⊗_{A,σ} P)`, and every family of `B`-linear maps `M → N` that depends
`σ`-semilinearly on the linear form `f` arises from exactly one such map.

For the Frobenius endomorphism of a ring of characteristic `p`, this is the passage between maps
that are `p`-linear in a derivation and tensors with values in the Frobenius pullback of the
differentials.

## Main declarations

* `ModuleCat.ExtendScalars.extendForm`: the `σ`-semilinear map sending a linear form on `P` to the
  induced `B`-linear form on `B ⊗_{A,σ} P`.
* `ModuleCat.ExtendScalars.sum_extendForm_smul_oneTmul` and
  `ModuleCat.ExtendScalars.sum_tensorComponent_extendForm_tmul_oneTmul`: dual-family reconstruction
  in `B ⊗_{A,σ} P` and `N ⊗ (B ⊗_{A,σ} P)`.
* `ModuleCat.ExtendScalars.eq_of_tensorComponent_extendForm_eq`: elementwise extensionality for
  `N ⊗ (B ⊗_{A,σ} P)` when `P` is finite projective.
* `ModuleCat.ExtendScalars.tensorComponent_extendForm_sum_tmul_oneTmul`: the explicit transpose in
  any finite dual family of `P`.
* `ModuleCat.ExtendScalars.existsUnique_tensorComponent_extendForm_eq`: the transposition.
-/

public section

universe u v w

open CategoryTheory TensorProduct ChangeOfRings

namespace ModuleCat.ExtendScalars

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] (σ : A →+* B) {P : ModuleCat.{w} A}

-- With `σ.toAlgebra`, `(extendScalars σ).obj P` is by definition `B ⊗[A] P`.
private noncomputable def extendFormFun (f : P →ₗ[A] A) : (extendScalars σ).obj P →ₗ[B] B :=
  letI := σ.toAlgebra
  Module.Dual.baseChange B f

private theorem extendFormFun_tmul (f : P →ₗ[A] A) (b : B) (x : P) :
    extendFormFun σ f (b ⊗ₜ[A,σ] x) = b * σ (f x) := by
  let := σ.toAlgebra
  -- With `σ.toAlgebra`, `(extendScalars σ).obj P` is by definition `B ⊗[A] P` and `b ⊗ₜ[A,σ] x`
  -- is `b ⊗ₜ[A] x`.
  change Module.Dual.baseChange B f (b ⊗ₜ[A] x) = b * σ (f x)
  rw [Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_comm, RingHom.algebraMap_toAlgebra]

private theorem extendFormFun_oneTmul (f : P →ₗ[A] A) (x : P) :
    extendFormFun σ f (oneTmul σ P x) = σ (f x) := by
  rw [oneTmul_apply]
  exact (extendFormFun_tmul σ f 1 x).trans (one_mul _)

/-- The extension to `B ⊗_{A,σ} P` of a linear form `f` on `P`: the `B`-linear form
with `b ⊗ x ↦ b * σ (f x)`, bundled as a `σ`-semilinear map in `f`. -/
noncomputable def extendForm : (P →ₗ[A] A) →ₛₗ[σ] ((extendScalars σ).obj P →ₗ[B] B) where
  toFun := extendFormFun σ
  map_add' f g := linearMap_ext σ fun x ↦ by
    simp [extendFormFun_oneTmul]
  map_smul' a f := linearMap_ext σ fun x ↦ by
    simp [extendFormFun_oneTmul]

@[simp]
theorem extendForm_tmul (f : P →ₗ[A] A) (b : B) (x : P) :
    extendForm σ f (b ⊗ₜ[A,σ] x) = b * σ (f x) :=
  extendFormFun_tmul σ f b x

@[simp]
theorem extendForm_oneTmul (f : P →ₗ[A] A) (x : P) :
    extendForm σ f (oneTmul σ P x) = σ (f x) := by
  rw [oneTmul_apply]
  exact (extendForm_tmul σ f 1 x).trans (one_mul _)

/-- A finite dual family `(x, y)` of `P` extends to a dual family `(1 ⊗ x, extendForm σ y)` of
`B ⊗_{A,σ} P`. -/
theorem sum_extendForm_smul_oneTmul {ι : Type*} [Fintype ι]
    (x : ι → P) (y : ι → P →ₗ[A] A) (hx : ∀ z, ∑ i, y i z • x i = z)
    (w : (extendScalars σ).obj P) :
    ∑ i, extendForm σ (y i) w • oneTmul σ P (x i) = w := by
  have hP : ∑ i, (extendForm σ (y i)).smulRight (oneTmul σ P (x i)) = LinearMap.id := by
    refine linearMap_ext σ fun z ↦ ?_
    conv_rhs => rw [← hx z, map_sum]
    simp [LinearMap.sum_apply]
  simpa using LinearMap.congr_fun hP w

variable {M N : Type*} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

/-- A finite dual family `(x, y)` of `P` reconstructs any element of `N ⊗ (B ⊗_{A,σ} P)` from its
contractions with `extendForm σ (y i)`. -/
theorem sum_tensorComponent_extendForm_tmul_oneTmul {ι : Type*} [Fintype ι]
    (x : ι → P) (y : ι → P →ₗ[A] A) (hx : ∀ z, ∑ i, y i z • x i = z)
    (z : N ⊗[B] (extendScalars σ).obj P) :
    ∑ i, LinearMap.tensorComponent (extendForm σ (y i)) z ⊗ₜ[B] oneTmul σ P (x i) = z :=
  LinearMap.sum_tensorComponent_tmul (fun i ↦ oneTmul σ P (x i)) (fun i ↦ extendForm σ (y i))
    (sum_extendForm_smul_oneTmul σ x y hx) z

/-- For `P` finite projective, elements of `N ⊗ (B ⊗_{A,σ} P)` are determined by their contractions
with `extendForm σ f` for all linear forms `f` on `P`. -/
theorem eq_of_tensorComponent_extendForm_eq [Module.Finite A P] [Module.Projective A P]
    {z z' : N ⊗[B] (extendScalars σ).obj P}
    (h : ∀ f : P →ₗ[A] A,
      LinearMap.tensorComponent (extendForm σ f) z =
        LinearMap.tensorComponent (extendForm σ f) z') : z = z' := by
  obtain ⟨n, x, y, hx⟩ := TauCeti.exists_sum_dual_smul_eq (R := A) (M := P)
  rw [← sum_tensorComponent_extendForm_tmul_oneTmul σ x y hx z,
    ← sum_tensorComponent_extendForm_tmul_oneTmul σ x y hx z']
  simp [h]

/-- Contracting the transpose built from a finite dual family `(x, y)` of `P` with any linear form
`f` recovers `φ f`. -/
theorem tensorComponent_extendForm_sum_tmul_oneTmul {ι : Type*} [Fintype ι]
    (x : ι → P) (y : ι → P →ₗ[A] A) (hx : ∀ z, ∑ i, y i z • x i = z)
    (φ : (P →ₗ[A] A) →ₛₗ[σ] (M →ₗ[B] N)) (f : P →ₗ[A] A) (m : M) :
    LinearMap.tensorComponent (extendForm σ f)
      (∑ i, φ (y i) m ⊗ₜ[B] oneTmul σ P (x i)) = φ f m := by
  have hf : ∑ i, f (x i) • y i = f := LinearMap.ext fun z ↦ by
    conv_rhs => rw [← hx z, map_sum]
    simp [mul_comm]
  conv_rhs => rw [← hf]
  simp [LinearMap.sum_apply, map_sum, LinearMap.tensorComponent_tmul]

/-- **Transposition along extension of scalars.** Let `P` be a finite projective `A`-module. A
`σ`-semilinear map `φ` from the dual of `P` to `Hom_B(M, N)` is the same as a `B`-linear map
`M → N ⊗ (B ⊗_{A,σ} P)`: there is exactly one whose contraction with each linear form `f` on `P`
is `φ f`. -/
theorem existsUnique_tensorComponent_extendForm_eq [Module.Finite A P] [Module.Projective A P]
    (φ : (P →ₗ[A] A) →ₛₗ[σ] (M →ₗ[B] N)) :
    ∃! t : M →ₗ[B] N ⊗[B] (extendScalars σ).obj P,
      ∀ f m, LinearMap.tensorComponent (extendForm σ f) (t m) = φ f m := by
  obtain ⟨n, x, y, hx⟩ := TauCeti.exists_sum_dual_smul_eq (R := A) (M := P)
  refine ⟨∑ i, ((TensorProduct.mk B N _).flip (oneTmul σ P (x i))).comp (φ (y i)),
    fun f m ↦ ?_, fun t ht ↦ LinearMap.ext fun m ↦ ?_⟩
  · simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply] using
      tensorComponent_extendForm_sum_tmul_oneTmul σ x y hx φ f m
  · refine eq_of_tensorComponent_extendForm_eq σ fun f ↦ ?_
    rw [ht f m]
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply] using
      (tensorComponent_extendForm_sum_tmul_oneTmul σ x y hx φ f m).symm

end ModuleCat.ExtendScalars
