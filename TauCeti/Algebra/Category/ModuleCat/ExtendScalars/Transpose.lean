/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Functional
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Semilinear.Basic
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# Tensors in an extension of scalars and semilinear families of maps

Let `σ : A →+* B` be a ring homomorphism and `P` an `A`-module. A linear form `f` on `P` induces the
`B`-linear form `ModuleCat.extendScalarsFunctional σ f`, `b ⊗ x ↦ b * σ (f x)`, on `B ⊗_{A,σ} P`,
depending `σ`-semilinearly on `f`. If `P` is finite projective, contracting with these forms
determines an element of `N ⊗ (B ⊗_{A,σ} P)` and a `B`-linear map `M → N ⊗ (B ⊗_{A,σ} P)`, and every
family of `B`-linear maps `M → N` that depends `σ`-semilinearly on the linear form `f` arises from
exactly one such map.

For the Frobenius endomorphism of a ring of characteristic `p`, this is the passage between maps
that are `p`-linear in a derivation and tensors with values in the Frobenius pullback of the
differentials.

## Main declarations

* `ModuleCat.ExtendScalars.sum_tensorComponent_functional_tmul_oneTmul`: dual-family reconstruction
  in `N ⊗ (B ⊗_{A,σ} P)`.
* `ModuleCat.ExtendScalars.eq_of_tensorComponent_functional_eq`: elementwise extensionality for
  `N ⊗ (B ⊗_{A,σ} P)` when `P` is projective.
* `ModuleCat.ExtendScalars.tensorComponent_functional_sum_tmul_oneTmul`: the explicit transpose in
  any finite dual family of `P`.
* `ModuleCat.ExtendScalars.existsUnique_tensorComponent_functional_eq`: the transposition.
-/

public section

universe u v w

open CategoryTheory TensorProduct ChangeOfRings

namespace ModuleCat.ExtendScalars

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] (σ : A →+* B) {P : ModuleCat.{w} A}
  {M N : Type*} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

/-- A finite dual family `(x, y)` of `P` reconstructs any element of `N ⊗ (B ⊗_{A,σ} P)` from its
contractions with `extendScalarsFunctional σ (y i)`. -/
theorem sum_tensorComponent_functional_tmul_oneTmul {ι : Type*} [Fintype ι]
    (x : ι → P) (y : ι → P →ₗ[A] A) (hx : ∀ z, ∑ i, y i z • x i = z)
    (z : N ⊗[B] (extendScalars σ).obj P) :
    ∑ i, LinearMap.tensorComponent (extendScalarsFunctional σ (y i)) z ⊗ₜ[B] oneTmul σ P (x i) =
      z :=
  LinearMap.sum_tensorComponent_tmul (fun i ↦ oneTmul σ P (x i))
    (fun i ↦ extendScalarsFunctional σ (y i)) (sum_extendScalarsFunctional_smul σ hx) z

/-- For `P` projective, elements of `N ⊗ (B ⊗_{A,σ} P)` are determined by their contractions
with `extendScalarsFunctional σ f` for all linear forms `f` on `P`. -/
theorem eq_of_tensorComponent_functional_eq [Module.Projective A P]
    {z z' : N ⊗[B] (extendScalars σ).obj P}
    (h : ∀ f : P →ₗ[A] A,
      LinearMap.tensorComponent (extendScalarsFunctional σ f) z =
        LinearMap.tensorComponent (extendScalarsFunctional σ f) z') : z = z' := by
  -- For this algebra structure `algebraMap A B` is `σ` by definition, so `(extendScalars σ).obj P`
  -- is `B ⊗[A] P`, and `1 ⊗ₜ[A,σ] x` is `1 ⊗ₜ[A] x`.
  let := σ.toAlgebra
  apply (TensorProduct.comm B N (B ⊗[A] P)).injective
  apply TauCeti.Module.Dual.eq_of_rTensor_baseChange_eq
  intro f
  apply (TensorProduct.lid B N).injective
  have hf : extendScalarsFunctional σ f = Module.Dual.baseChange B f := by
    refine semilinearMap_ext (σ := RingHom.id B) fun x ↦ ?_
    rw [extendScalarsFunctional_oneTmul, oneTmul_apply]
    -- `rw` cannot see that the pure tensor of `extendScalars σ` is one of `B ⊗[A] P`.
    change σ (f x) = Module.Dual.baseChange B f ((1 : B) ⊗ₜ[A] x)
    rw [Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra]
  have key (w : N ⊗[B] (B ⊗[A] P)) :
      TensorProduct.lid B N ((Module.Dual.baseChange B f).rTensor N
        (TensorProduct.comm B N _ w)) =
        LinearMap.tensorComponent (extendScalarsFunctional σ f) w := by
    rw [LinearMap.rTensor_comm, TensorProduct.lid_comm, LinearMap.tensorComponent_def, hf]
    -- Both sides apply the same composite, the carriers being identified as above.
    rfl
  exact (key z).trans ((h f).trans (key z').symm)

/-- Contracting the transpose built from a finite dual family `(x, y)` of `P` with any linear form
`f` recovers `φ f`. -/
theorem tensorComponent_functional_sum_tmul_oneTmul {ι : Type*} [Fintype ι]
    (x : ι → P) (y : ι → P →ₗ[A] A) (hx : ∀ z, ∑ i, y i z • x i = z)
    (φ : (P →ₗ[A] A) →ₛₗ[σ] (M →ₗ[B] N)) (f : P →ₗ[A] A) (m : M) :
    LinearMap.tensorComponent (extendScalarsFunctional σ f)
      (∑ i, φ (y i) m ⊗ₜ[B] oneTmul σ P (x i)) = φ f m := by
  conv_rhs => rw [← TauCeti.sum_apply_smul_eq_of_sum_dual_smul_eq hx f]
  simp [LinearMap.sum_apply, map_sum, LinearMap.tensorComponent_tmul]

/-- **Transposition along extension of scalars.** Let `P` be a finite projective `A`-module. A
`σ`-semilinear map `φ` from the dual of `P` to `Hom_B(M, N)` is the same as a `B`-linear map
`M → N ⊗ (B ⊗_{A,σ} P)`: there is exactly one whose contraction with each linear form `f` on `P`
is `φ f`. -/
theorem existsUnique_tensorComponent_functional_eq [Module.Finite A P] [Module.Projective A P]
    (φ : (P →ₗ[A] A) →ₛₗ[σ] (M →ₗ[B] N)) :
    ∃! t : M →ₗ[B] N ⊗[B] (extendScalars σ).obj P,
      ∀ f m, LinearMap.tensorComponent (extendScalarsFunctional σ f) (t m) = φ f m := by
  obtain ⟨n, x, y, hx⟩ := TauCeti.exists_sum_dual_smul_eq (R := A) (M := P)
  refine ⟨∑ i, ((TensorProduct.mk B N _).flip (oneTmul σ P (x i))).comp (φ (y i)),
    fun f m ↦ ?_, fun t ht ↦ LinearMap.ext fun m ↦ ?_⟩
  · simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply] using
      tensorComponent_functional_sum_tmul_oneTmul σ x y hx φ f m
  · refine eq_of_tensorComponent_functional_eq σ fun f ↦ ?_
    rw [ht f m]
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply] using
      (tensorComponent_functional_sum_tmul_oneTmul σ x y hx φ f m).symm

end ModuleCat.ExtendScalars
