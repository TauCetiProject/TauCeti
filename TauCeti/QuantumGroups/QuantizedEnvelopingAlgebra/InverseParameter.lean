/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Basic
import TauCeti.QuantumGroups.HalfAlgebra.InverseBraiding

/-!
# Inverting the parameter of a quantized enveloping algebra

Inverting a nonzero parameter and inverting the torus gives an isomorphism which fixes the
positive and negative root generators. The two halves are governed by the same radical because
their braidings are pointwise inverses. This isomorphism supplies the torus part of Lusztig's bar
involution. Its characterization is the counterpart for a full Cartan datum of
`TauCeti.UqSl2.inverseParameterEquiv`.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K}

private noncomputable def inverseParameterHom {p : K} (hq : q ≠ 0) (hp : p = q⁻¹) :
    QuantizedEnvelopingAlgebra D p →ₐ[K] QuantizedEnvelopingAlgebra D q := by
  subst p
  have hrad := halfRadical_eq_of_mul_eq_one (cartanBraiding_symm D q)
    (cartanBraiding_inv_mul_cancel D hq)
  exact lift
    { e := e D q
      f := f D q
      k := fun y => k D q (-y)
      k_zero := by simp
      k_mul_k := fun y z => by rw [k_mul_k, ← neg_add]
      conjugate_e := fun y i => by
        simpa only [map_neg, neg_neg, inv_zpow'] using k_mul_e_mul_k_neg D q (-y) i
      conjugate_f := fun y i => by
        simpa only [map_neg, neg_neg, inv_zpow'] using k_mul_f_mul_k_neg D q (-y) i
      commutator_self := fun i => by
        simp only [e_mul_f_sub_f_mul_e_self, simpleK_def, simpleKInv_def, inv_pow, inv_inv, neg_neg]
        rw [← neg_sub (q ^ D.symmetrizer i), ← neg_sub (k D q (D.simpleTorus i)),
          inv_neg, neg_smul_neg]
      commutator_ne := fun hij => e_mul_f_sub_f_mul_e_of_ne D q hij
      radical_e := fun x hx => freeAlgebraLift_e_eq_zero_of_mem_halfRadical (hrad ▸ hx)
      radical_f := fun x hx => freeAlgebraLift_f_eq_zero_of_mem_halfRadical (hrad ▸ hx) }

@[simp] private theorem inverseParameterHom_e {p : K} (hq : q ≠ 0)
    (hp : p = q⁻¹) (i : ι) : inverseParameterHom D hq hp (e D p i) = e D q i := by
  subst p
  exact lift_e _ i

@[simp] private theorem inverseParameterHom_f {p : K} (hq : q ≠ 0)
    (hp : p = q⁻¹) (i : ι) : inverseParameterHom D hq hp (f D p i) = f D q i := by
  subst p
  exact lift_f _ i

@[simp] private theorem inverseParameterHom_k {p : K} (hq : q ≠ 0)
    (hp : p = q⁻¹) (y : Y) : inverseParameterHom D hq hp (k D p y) = k D q (-y) := by
  subst p
  exact lift_k _ y

/-- The inverse-parameter isomorphism fixes the root generators and inverts the torus. -/
noncomputable def inverseParameterEquiv (hq : q ≠ 0) :
    QuantizedEnvelopingAlgebra D q⁻¹ ≃ₐ[K] QuantizedEnvelopingAlgebra D q :=
  AlgEquiv.ofAlgHom (inverseParameterHom D hq rfl)
    (inverseParameterHom D (inv_ne_zero hq) (inv_inv q).symm)
    (by apply hom_ext <;> simp) (by apply hom_ext <;> simp)

@[simp] theorem inverseParameterEquiv_e (hq : q ≠ 0) (i : ι) :
    inverseParameterEquiv D hq (e D q⁻¹ i) = e D q i := inverseParameterHom_e D hq rfl i

@[simp] theorem inverseParameterEquiv_f (hq : q ≠ 0) (i : ι) :
    inverseParameterEquiv D hq (f D q⁻¹ i) = f D q i := inverseParameterHom_f D hq rfl i

@[simp] theorem inverseParameterEquiv_k (hq : q ≠ 0) (y : Y) :
    inverseParameterEquiv D hq (k D q⁻¹ y) = k D q (-y) := inverseParameterHom_k D hq rfl y

@[simp] theorem inverseParameterEquiv_symm_e (hq : q ≠ 0) (i : ι) :
    (inverseParameterEquiv D hq).symm (e D q i) = e D q⁻¹ i :=
  (AlgEquiv.symm_apply_eq _).mpr (inverseParameterEquiv_e D hq i).symm

@[simp] theorem inverseParameterEquiv_symm_f (hq : q ≠ 0) (i : ι) :
    (inverseParameterEquiv D hq).symm (f D q i) = f D q⁻¹ i :=
  (AlgEquiv.symm_apply_eq _).mpr (inverseParameterEquiv_f D hq i).symm

@[simp] theorem inverseParameterEquiv_symm_k (hq : q ≠ 0) (y : Y) :
    (inverseParameterEquiv D hq).symm (k D q y) = k D q⁻¹ (-y) :=
  (AlgEquiv.symm_apply_eq _).mpr (by simp)

@[simp] theorem inverseParameterEquiv_simpleK (hq : q ≠ 0) (i : ι) :
    inverseParameterEquiv D hq (simpleK D q⁻¹ i) = simpleKInv D q i := by
  simp [simpleK_def, simpleKInv_def]

@[simp] theorem inverseParameterEquiv_simpleKInv (hq : q ≠ 0) (i : ι) :
    inverseParameterEquiv D hq (simpleKInv D q⁻¹ i) = simpleK D q i := by
  simp [simpleK_def, simpleKInv_def]

@[simp] theorem inverseParameterEquiv_symm_simpleK (hq : q ≠ 0) (i : ι) :
    (inverseParameterEquiv D hq).symm (simpleK D q i) = simpleKInv D q⁻¹ i := by
  simp [simpleK_def, simpleKInv_def]

@[simp] theorem inverseParameterEquiv_symm_simpleKInv (hq : q ≠ 0) (i : ι) :
    (inverseParameterEquiv D hq).symm (simpleKInv D q i) = simpleK D q⁻¹ i := by
  simp [simpleK_def, simpleKInv_def]

end TauCeti.QuantizedEnvelopingAlgebra
