/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.InverseBraiding
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator

/-!
# Inverting the parameter of a quantized enveloping algebra

For `q ≠ 0`, the assignment `Eᵢ ↦ Fᵢ`, `Fᵢ ↦ Eᵢ`, `K_y ↦ K_y` is an isomorphism of `K`-algebras
`U_q ≃ U_(q⁻¹)`. When every `qᵢ` is generic, it carries Lusztig's braid operator `Tᵢ` of `U_q` to
the inverse `Tᵢ⁻¹` of the braid operator of `U_(q⁻¹)`.

This gives, over any field, a substitute for the bar involution, which needs an automorphism of the
field that inverts `q`. On the halves the isomorphism is the identification `halfEquivInv` of the
half algebras for a bicharacter and its inverse. So statements on the products of the `Tᵢ` applied
to the `Fⱼ` follow from statements on the products of the `Tᵢ⁻¹` applied to the `Eⱼ`, with Lusztig's
form for `q` replaced by the form for `q⁻¹`, which is Kashiwara's up to normalization.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.invParameterEquiv`: the isomorphism `U_q ≃ U_(q⁻¹)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.invParameterEquiv_negativeHalf`,
  `TauCeti.QuantizedEnvelopingAlgebra.invParameterEquiv_positiveHalf`: the restrictions to the two
  halves.
* `TauCeti.QuantizedEnvelopingAlgebra.invParameterEquiv_braidOperator`: it carries `Tᵢ` to `Tᵢ⁻¹`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 3 and 37.
-/

public section

open Finset MulOpposite

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K}

/-- `(q - q⁻¹)⁻¹ x = (q⁻¹ - q)⁻¹ (-x)`, at `qᵢ`. -/
private theorem inv_sub_smul (i : ι) (x : QuantizedEnvelopingAlgebra D q⁻¹) :
    (q⁻¹ ^ D.symmetrizer i - (q⁻¹ ^ D.symmetrizer i)⁻¹)⁻¹ • x =
      -((q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ • x) := by
  rw [inv_pow, inv_inv, ← neg_sub, inv_neg, neg_smul]

/-- The images of the generators of `U_q` in `U_(q⁻¹)`. -/
private noncomputable def invParameterTuple (hq : q ≠ 0) :
    GeneratorTuple D q (QuantizedEnvelopingAlgebra D q⁻¹) where
  e := f D q⁻¹
  f := e D q⁻¹
  k := k D q⁻¹
  k_zero := k_zero D q⁻¹
  k_mul_k := k_mul_k D q⁻¹
  conjugate_e y i := by rw [k_mul_f_mul_k_neg, inv_zpow', neg_neg]
  conjugate_f y i := by rw [k_mul_e_mul_k_neg, inv_zpow']
  commutator_self i := by
    rw [← neg_sub, e_mul_f_sub_f_mul_e_self, inv_sub_smul, neg_neg, simpleK_def, simpleKInv_def]
  commutator_ne hij := by rw [← neg_sub, e_mul_f_sub_f_mul_e_of_ne D q⁻¹ hij.symm, neg_zero]
  radical_e x hx := freeAlgebraLift_f_eq_zero_of_mem_halfRadical <| by
    rwa [halfRadical_eq_of_mul_eq_one (cartanBraiding_symm D q)
      (cartanBraiding_inv_mul_cancel D hq)]
  radical_f x hx := freeAlgebraLift_e_eq_zero_of_mem_halfRadical <| by
    rwa [halfRadical_eq_of_mul_eq_one (cartanBraiding_symm D q)
      (cartanBraiding_inv_mul_cancel D hq)]

/-- The images of the generators of `U_(q⁻¹)` in `U_q`. -/
private noncomputable def invParameterTupleSymm (hq : q ≠ 0) :
    GeneratorTuple D q⁻¹ (QuantizedEnvelopingAlgebra D q) where
  e := f D q
  f := e D q
  k := k D q
  k_zero := k_zero D q
  k_mul_k := k_mul_k D q
  conjugate_e y i := by rw [k_mul_f_mul_k_neg, inv_zpow']
  conjugate_f y i := by rw [k_mul_e_mul_k_neg, inv_zpow', neg_neg]
  commutator_self i := by
    rw [← neg_sub, e_mul_f_sub_f_mul_e_self, inv_pow, inv_inv, ← neg_sub (q ^ _), inv_neg,
      neg_smul, simpleK_def, simpleKInv_def]
  commutator_ne hij := by rw [← neg_sub, e_mul_f_sub_f_mul_e_of_ne D q hij.symm, neg_zero]
  radical_e x hx := freeAlgebraLift_f_eq_zero_of_mem_halfRadical <| by
    rwa [halfRadical_eq_of_mul_eq_one (cartanBraiding_symm D q)
      (cartanBraiding_inv_mul_cancel D hq)] at hx
  radical_f x hx := freeAlgebraLift_e_eq_zero_of_mem_halfRadical <| by
    rwa [halfRadical_eq_of_mul_eq_one (cartanBraiding_symm D q)
      (cartanBraiding_inv_mul_cancel D hq)] at hx

/-- **Inverting the parameter.** For `q ≠ 0`, the isomorphism of `K`-algebras from the quantized
enveloping algebra at `q` to the one at `q⁻¹`, with `Eᵢ ↦ Fᵢ`, `Fᵢ ↦ Eᵢ` and `K_y ↦ K_y`. -/
noncomputable def invParameterEquiv (hq : q ≠ 0) :
    QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q⁻¹ :=
  AlgEquiv.ofAlgHom (lift (invParameterTuple D hq)) (lift (invParameterTupleSymm D hq))
    (by ext <;> simp [invParameterTuple, invParameterTupleSymm])
    (by ext <;> simp [invParameterTuple, invParameterTupleSymm])

variable (hq : q ≠ 0)

@[simp] theorem invParameterEquiv_e (i : ι) :
    invParameterEquiv D hq (e D q i) = f D q⁻¹ i := lift_e (invParameterTuple D hq) i

@[simp] theorem invParameterEquiv_f (i : ι) :
    invParameterEquiv D hq (f D q i) = e D q⁻¹ i := lift_f (invParameterTuple D hq) i

@[simp] theorem invParameterEquiv_k (y : Y) :
    invParameterEquiv D hq (k D q y) = k D q⁻¹ y := lift_k (invParameterTuple D hq) y

@[simp] theorem invParameterEquiv_simpleK (i : ι) :
    invParameterEquiv D hq (simpleK D q i) = simpleK D q⁻¹ i := by simp [simpleK_def]

@[simp] theorem invParameterEquiv_simpleKInv (i : ι) :
    invParameterEquiv D hq (simpleKInv D q i) = simpleKInv D q⁻¹ i := by simp [simpleKInv_def]

@[simp] theorem invParameterEquiv_symm_e (i : ι) :
    (invParameterEquiv D hq).symm (e D q⁻¹ i) = f D q i := by
  rw [AlgEquiv.symm_apply_eq, invParameterEquiv_f]

@[simp] theorem invParameterEquiv_symm_f (i : ι) :
    (invParameterEquiv D hq).symm (f D q⁻¹ i) = e D q i := by
  rw [AlgEquiv.symm_apply_eq, invParameterEquiv_e]

@[simp] theorem invParameterEquiv_symm_k (y : Y) :
    (invParameterEquiv D hq).symm (k D q⁻¹ y) = k D q y := by
  rw [AlgEquiv.symm_apply_eq, invParameterEquiv_k]

/-! ### The halves -/

/-- On the negative half, inverting the parameter is the identification of the half algebras for a
bicharacter and its inverse, with values in the positive half. -/
theorem invParameterEquiv_negativeHalf
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    invParameterEquiv D hq (negativeHalf D q x) = positiveHalf D q⁻¹
      (halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
        (cartanBraiding_inv_mul_cancel D hq) x) := by
  have h : (invParameterEquiv D hq : _ →ₐ[K] _).comp (negativeHalf D q) =
      (positiveHalf D q⁻¹).comp (halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
        (cartanBraiding_inv_mul_cancel D hq) : _ →ₐ[K] _) :=
    half_algHom_ext_generators (cartanBraiding D q) (cartanBraiding_symm D q) fun i => by simp
  exact DFunLike.congr_fun h x

/-- On the positive half, inverting the parameter is the identification of the half algebras for a
bicharacter and its inverse, with values in the negative half. -/
theorem invParameterEquiv_positiveHalf
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    invParameterEquiv D hq (positiveHalf D q x) = negativeHalf D q⁻¹
      (halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
        (cartanBraiding_inv_mul_cancel D hq) x) := by
  have h : (invParameterEquiv D hq : _ →ₐ[K] _).comp (positiveHalf D q) =
      (negativeHalf D q⁻¹).comp (halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
        (cartanBraiding_inv_mul_cancel D hq) : _ →ₐ[K] _) :=
    half_algHom_ext_generators (cartanBraiding D q) (cartanBraiding_symm D q) fun i => by simp
  exact DFunLike.congr_fun h x

/-! ### The braid operators -/

variable {D} (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
  (hgen' : ∀ i, IsGenericQuantumParameter (q⁻¹ ^ D.symmetrizer i))

/-- **Inverting the parameter inverts the braid operators**: the isomorphism `U_q ≃ U_(q⁻¹)` that
exchanges the `Eᵢ` and the `Fᵢ` carries `Tᵢ` to `Tᵢ⁻¹`. -/
theorem invParameterEquiv_braidOperator (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    invParameterEquiv D hq (braidOperator hgen i x) =
      (braidOperator hgen' i).symm (invParameterEquiv D hq x) := by
  have h : (invParameterEquiv D hq).toAlgHom.comp (braidOperator hgen i).toAlgHom =
      (braidOperator hgen' i).symm.toAlgHom.comp (invParameterEquiv D hq).toAlgHom := by
    ext j
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [braidOperator_e_of_ne hgen hij, braidOperator_symm_f_of_ne hgen' hij, adStringE_def,
          qCommString_def, D.natCast_toNat_neg_cartan hij]
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · have hf : braidOperator hgen i (f D q j) =
            reverse D q ((braidOperator hgen i).symm (f D q j)) := by
          rw [braidOperator_symm_apply, reverse_reverse, reverse_f]
        simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, invParameterEquiv_f, hf,
          braidOperator_symm_f_of_ne hgen hij, braidOperator_symm_e_of_ne hgen' hij,
          reverse_apply, quantumDividedPower_def, map_sum, map_smul, map_mul, map_pow,
          reverseOpEquiv_f, unop_mul, unop_pow, unop_op, mul_smul_comm,
          smul_mul_assoc, mul_assoc]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [smul_comm (quantumFactorial _ r)⁻¹]
        simp [inv_pow]
    · simp
  exact DFunLike.congr_fun h x

/-- The isomorphism `U_q ≃ U_(q⁻¹)` carries `Tᵢ⁻¹` to `Tᵢ`. -/
theorem invParameterEquiv_braidOperator_symm (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    invParameterEquiv D hq ((braidOperator hgen i).symm x) =
      braidOperator hgen' i (invParameterEquiv D hq x) := by
  rw [← AlgEquiv.symm_apply_eq, ← invParameterEquiv_braidOperator hq hgen hgen',
    AlgEquiv.apply_symm_apply]

end TauCeti.QuantizedEnvelopingAlgebra
