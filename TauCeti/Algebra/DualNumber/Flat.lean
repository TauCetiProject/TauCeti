/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.DualNumber.Basic
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Flatness of the dual-number augmentation

Tensoring the augmentation kernel inclusion with the augmentation module gives zero by
`DualNumber.rTensor_kerIdeal_subtype_eq_zero`, but the source contains the nonzero tensor
`ε ⊗ₜ 1` by `DualNumber.eps_tmul_one_ne_zero`. Thus
`DualNumber.not_flat_augmentation` follows from
`Module.Flat.rTensor_preserves_injective_linearMap`. See the Stacks Project, Tag `00H9`.
-/

public section

open TrivSqZeroExt
open scoped DualNumber TensorProduct

namespace DualNumber

attribute [local instance] TrivSqZeroExt.algebraBase

/-- Tensoring the augmentation kernel inclusion on the right with the augmentation module gives
the zero map over any commutative semiring. -/
@[simp]
theorem rTensor_kerIdeal_subtype_eq_zero (R : Type*) [CommSemiring R] :
    (kerIdeal R R).subtype.rTensor R = 0 := by
  apply TensorProduct.ext'
  intro x r
  have hx : algebraMap R[ε] R (x : R[ε]) = 0 := x.property
  calc
    _ = (x : R[ε]) ⊗ₜ[R[ε]] r := LinearMap.rTensor_tmul ..
    _ = ((x : R[ε]) • (1 : R[ε])) ⊗ₜ[R[ε]] r := by rw [smul_eq_mul, mul_one]
    _ = (x : R[ε]) • ((1 : R[ε]) ⊗ₜ[R[ε]] r) :=
      ((TensorProduct.mk R[ε] R[ε] R).flip r).map_smul (x : R[ε]) 1
    _ = (1 : R[ε]) ⊗ₜ[R[ε]] ((x : R[ε]) • r) :=
      (((TensorProduct.mk R[ε] R[ε] R) 1).map_smul (x : R[ε]) r).symm
    _ = _ := by rw [Algebra.smul_def, hx, zero_mul, TensorProduct.tmul_zero, LinearMap.zero_apply]

/-- The tensor `ε ⊗ₜ 1` in the augmentation kernel tensored with the augmentation module
is nonzero over a nonzero commutative semiring: the pairing `(x, r) ↦ x.snd * r` sends it
to `1`. -/
theorem eps_tmul_one_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] :
    (⟨ε, by rw [kerIdeal_eq_span_eps]; exact Ideal.subset_span (Set.mem_singleton ε)⟩ :
      kerIdeal R R) ⊗ₜ[R[ε]] (1 : R) ≠ 0 := by
  let sndLinear : (kerIdeal R R) →ₗ[R[ε]] R :=
    { toFun := fun x ↦ (x : R[ε]).snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a x ↦ by
        have hx : (x : R[ε]).fst = 0 := x.property
        simp only [RingHom.id_apply, Submodule.coe_smul, smul_eq_mul, snd_mul, hx,
          mul_zero, add_zero]
        rfl }
  let pairing := (LinearMap.mul' R[ε] R).comp (sndLinear.rTensor R)
  intro h
  have hpair := congrArg pairing h
  rw [map_zero, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_one]
    at hpair
  exact one_ne_zero hpair

/-- Over a nonzero commutative semiring, the base is not flat as a module over the dual numbers
via the augmentation. -/
theorem not_flat_augmentation (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ Module.Flat R[ε] R := fun hflat ↦ by
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := R)
    (kerIdeal R R).subtype Subtype.val_injective
  rw [rTensor_kerIdeal_subtype_eq_zero R] at hinj
  exact eps_tmul_one_ne_zero R (hinj (by rw [LinearMap.zero_apply, LinearMap.zero_apply]))

end DualNumber
