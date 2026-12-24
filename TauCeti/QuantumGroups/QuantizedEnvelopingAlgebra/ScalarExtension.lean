/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.FieldExtension

import TauCeti.QuantumGroups.HalfAlgebra.BaseChange

/-!
# Scalar extension of the quantized enveloping algebra

Let `L` be a field extension of `K` taking `q` to `q'`. The homomorphism
`TauCeti.QuantizedEnvelopingAlgebra.mapAlg` from the quantized enveloping algebra over `K` at `q` to
the one over `L` at `q'` extends to an isomorphism of `L`-algebras `L ⊗[K] U_K ≃ U_L`. There is no
hypothesis on `q`. The relations hold in `L ⊗[K] U_K` because the radical of Lusztig's form commutes
with the extension of scalars (`TauCeti.halfBaseChangeEquiv`).

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.scalarExtensionEquiv`: the isomorphism `L ⊗[K] U_K ≃ U_L`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.mapRingHom_injective`: the map `U_K → U_L` attached to a
  homomorphism of fields is injective.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K L : Type*} [Field K] [Field L]

section Algebra

variable [Algebra K L] {q : K} {q' : L}

/-- If `g` satisfies the relations in the radical over `K`, then `1 ⊗ g` satisfies those in the
radical over `L`. -/
private theorem lift_one_tmul_eq_zero {A : Type*} [Ring A] [Algebra K A]
    (hq : algebraMap K L q = q') {g : ι → A}
    (hg : ∀ x ∈ halfRadical (cartanBraiding D q), FreeAlgebra.lift K g x = 0)
    {x : FreeAlgebra L ι} (hx : x ∈ halfRadical (cartanBraiding D q')) :
    FreeAlgebra.lift L (fun i ↦ (1 : L) ⊗ₜ[K] g i) x = 0 := by
  have hχ : (fun i j => algebraMap K L (cartanBraiding D q i j)) = cartanBraiding D q' := by
    ext i j
    simp [← hq]
  exact lift_one_tmul_eq_zero_of_mem_halfRadical L _ (cartanBraiding_symm D q) hg (hχ ▸ hx)

/-- The generators of `U_L` in `L ⊗[K] U_K`. -/
private def scalarExtensionTuple (hq : algebraMap K L q = q') :
    GeneratorTuple D q' (L ⊗[K] QuantizedEnvelopingAlgebra D q) where
  e i := 1 ⊗ₜ e D q i
  f i := 1 ⊗ₜ f D q i
  k y := 1 ⊗ₜ k D q y
  k_zero := by rw [k_zero, Algebra.TensorProduct.one_def]
  k_mul_k y z := by simp
  conjugate_e y i := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, k_mul_e_mul_k_neg,
      TensorProduct.tmul_smul, ← hq, ← map_zpow₀, algebraMap_smul]
  conjugate_f y i := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, k_mul_f_mul_k_neg,
      TensorProduct.tmul_smul, ← hq, ← map_zpow₀, algebraMap_smul]
  commutator_self i := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_sub,
      e_mul_f_sub_f_mul_e_self, simpleK_def, simpleKInv_def, TensorProduct.tmul_smul, ← hq,
      ← map_pow, ← map_inv₀, ← map_sub, algebraMap_smul]
  commutator_ne hij := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_sub,
      e_mul_f_sub_f_mul_e_of_ne D q hij, TensorProduct.tmul_zero]
  radical_e _ := lift_one_tmul_eq_zero hq fun _ ↦ freeAlgebraLift_e_eq_zero_of_mem_halfRadical
  radical_f _ := lift_one_tmul_eq_zero hq fun _ ↦ freeAlgebraLift_f_eq_zero_of_mem_halfRadical

/-- The algebra map `L ⊗[K] U_K → U_L`, `c ⊗ x ↦ c x`. -/
private def scalarExtensionMap (hq : algebraMap K L q = q') :
    L ⊗[K] QuantizedEnvelopingAlgebra D q →ₐ[L] QuantizedEnvelopingAlgebra D q' :=
  Algebra.TensorProduct.lift (Algebra.ofId L _) (mapAlg hq) fun c _ ↦ Algebra.commutes c _

private theorem scalarExtensionMap_tmul (hq : algebraMap K L q = q') (c : L)
    (x : QuantizedEnvelopingAlgebra D q) :
    scalarExtensionMap hq (c ⊗ₜ x) = c • mapRingHom (algebraMap K L) hq x := by
  rw [Algebra.smul_def, ← mapAlg_apply]
  exact Algebra.TensorProduct.lift_tmul _ _ _ c x

/-- **Scalar extension of the quantized enveloping algebra**: `L ⊗[K] U_K ≃ U_L`, `c ⊗ x ↦ c x`, for
a field extension `L` of `K` taking `q` to `q'`. -/
def scalarExtensionEquiv (hq : algebraMap K L q = q') :
    L ⊗[K] QuantizedEnvelopingAlgebra D q ≃ₐ[L] QuantizedEnvelopingAlgebra D q' :=
  AlgEquiv.ofAlgHom (scalarExtensionMap hq) (lift (scalarExtensionTuple hq))
    (hom_ext (fun i ↦ by simp [scalarExtensionTuple, scalarExtensionMap_tmul])
      (fun i ↦ by simp [scalarExtensionTuple, scalarExtensionMap_tmul])
      (fun y ↦ by simp [scalarExtensionTuple, scalarExtensionMap_tmul]))
    (Algebra.TensorProduct.ext (by ext)
      (hom_ext (fun i ↦ by simp [scalarExtensionTuple, scalarExtensionMap_tmul])
        (fun i ↦ by simp [scalarExtensionTuple, scalarExtensionMap_tmul])
        (fun y ↦ by simp [scalarExtensionTuple, scalarExtensionMap_tmul])))

@[simp]
theorem scalarExtensionEquiv_tmul (hq : algebraMap K L q = q') (c : L)
    (x : QuantizedEnvelopingAlgebra D q) :
    scalarExtensionEquiv hq (c ⊗ₜ x) = c • mapRingHom (algebraMap K L) hq x :=
  scalarExtensionMap_tmul hq c x

@[simp]
theorem scalarExtensionEquiv_symm_mapRingHom (hq : algebraMap K L q = q')
    (x : QuantizedEnvelopingAlgebra D q) :
    (scalarExtensionEquiv hq).symm (mapRingHom (algebraMap K L) hq x) = 1 ⊗ₜ x := by
  rw [AlgEquiv.symm_apply_eq, scalarExtensionEquiv_tmul, one_smul]

@[simp]
theorem scalarExtensionEquiv_symm_e (hq : algebraMap K L q = q') (i : ι) :
    (scalarExtensionEquiv hq).symm (e D q' i) = 1 ⊗ₜ e D q i := by
  rw [← mapRingHom_e (algebraMap K L) hq, scalarExtensionEquiv_symm_mapRingHom]

@[simp]
theorem scalarExtensionEquiv_symm_f (hq : algebraMap K L q = q') (i : ι) :
    (scalarExtensionEquiv hq).symm (f D q' i) = 1 ⊗ₜ f D q i := by
  rw [← mapRingHom_f (algebraMap K L) hq, scalarExtensionEquiv_symm_mapRingHom]

@[simp]
theorem scalarExtensionEquiv_symm_k (hq : algebraMap K L q = q') (y : Y) :
    (scalarExtensionEquiv hq).symm (k D q' y) = 1 ⊗ₜ k D q y := by
  rw [← mapRingHom_k (algebraMap K L) hq, scalarExtensionEquiv_symm_mapRingHom]

end Algebra

/-- The map `U_K → U_L` attached to a homomorphism of fields is injective. -/
theorem mapRingHom_injective (σ : K →+* L) {q : K} {q' : L} (hq : σ q = q') :
    Function.Injective (mapRingHom (D := D) σ hq) := by
  let := σ.toAlgebra
  intro x y h
  apply Algebra.TensorProduct.includeRight_injective (R := K) (A := L)
    (B := QuantizedEnvelopingAlgebra D q) (algebraMap K L).injective
  have hx := scalarExtensionEquiv_symm_mapRingHom (D := D) (K := K) (L := L) hq
  exact (hx x).symm.trans
    ((congrArg (scalarExtensionEquiv (K := K) (L := L) hq).symm h).trans (hx y))

end TauCeti.QuantizedEnvelopingAlgebra
