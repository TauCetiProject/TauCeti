/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.InverseBraiding
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Basic

/-!
# Inverting the parameter of a quantized enveloping algebra

The assignment `Eᵢ ↦ Fᵢ`, `Fᵢ ↦ Eᵢ`, `K_y ↦ K_y` is an isomorphism of `K`-algebras
`U_q ≃ U_(q⁻¹)`, for every Cartan datum and every `q` in the field `K`. For `q ≠ 0` its restriction
to each of the two halves is the identification `halfEquivInv` of the half algebras for a
bicharacter and its inverse. At `q = 0`, where `q⁻¹ = 0`, it is an automorphism.

Unlike the bar involution, the isomorphism is linear over `K`, and it needs no automorphism of `K`
that inverts `q`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.invParameterEquiv`: the isomorphism `U_q ≃ U_(q⁻¹)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.invParameterEquiv_negativeHalf`,
  `TauCeti.QuantizedEnvelopingAlgebra.invParameterEquiv_positiveHalf`: the restrictions to the two
  halves.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 3.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

/-- If every `qᵢ` is generic, then so is every `qᵢ⁻¹`. -/
theorem isGenericQuantumParameter_inv_pow_symmetrizer {ι X Y G₀ : Type*} [AddCommGroup X]
    [AddCommGroup Y] [GroupWithZero G₀] {D : CartanDatum ι X Y} {q : G₀}
    (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) (i : ι) :
    IsGenericQuantumParameter (q⁻¹ ^ D.symmetrizer i) := by
  rw [inv_pow]
  exact (hgen i).inv

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y)

/-- The radical of Lusztig's form is the same for the parameters `q⁻¹` and `q`. -/
private theorem halfRadical_cartanBraiding_inv (q : K) :
    halfRadical (cartanBraiding D q⁻¹) = halfRadical (cartanBraiding D q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [inv_zero]
  · exact halfRadical_eq_of_mul_eq_one (cartanBraiding_symm D q)
      (cartanBraiding_inv_mul_cancel D hq)

/-- The images of the generators of `U_p` in `U_q`, for `p = q⁻¹`. -/
private noncomputable def invParameterTuple (p q : K) (h : p = q⁻¹) :
    GeneratorTuple D p (QuantizedEnvelopingAlgebra D q) where
  e := f D q
  f := e D q
  k := k D q
  k_zero := k_zero D q
  k_mul_k := k_mul_k D q
  conjugate_e y i := by rw [k_mul_f_mul_k_neg, h, inv_zpow']
  conjugate_f y i := by rw [k_mul_e_mul_k_neg, h, inv_zpow', neg_neg]
  commutator_self i := by
    rw [← neg_sub, e_mul_f_sub_f_mul_e_self, h, inv_pow, inv_inv, ← neg_sub (q ^ _), inv_neg,
      neg_smul, simpleK_def, simpleKInv_def]
  commutator_ne hij := by rw [← neg_sub, e_mul_f_sub_f_mul_e_of_ne D q hij.symm, neg_zero]
  radical_e _ hx := freeAlgebraLift_f_eq_zero_of_mem_halfRadical <| by
    rwa [h, halfRadical_cartanBraiding_inv] at hx
  radical_f _ hx := freeAlgebraLift_e_eq_zero_of_mem_halfRadical <| by
    rwa [h, halfRadical_cartanBraiding_inv] at hx

variable (q : K)

/-- **Inverting the parameter**: the isomorphism of `K`-algebras from the quantized enveloping
algebra at `q` to the one at `q⁻¹`, with `Eᵢ ↦ Fᵢ`, `Fᵢ ↦ Eᵢ` and `K_y ↦ K_y`. -/
noncomputable def invParameterEquiv :
    QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q⁻¹ :=
  AlgEquiv.ofAlgHom (lift (invParameterTuple D q q⁻¹ (inv_inv q).symm))
    (lift (invParameterTuple D q⁻¹ q rfl))
    (by ext <;> simp [invParameterTuple]) (by ext <;> simp [invParameterTuple])

@[simp] theorem invParameterEquiv_e (i : ι) :
    invParameterEquiv D q (e D q i) = f D q⁻¹ i :=
  lift_e (invParameterTuple D q q⁻¹ (inv_inv q).symm) i

@[simp] theorem invParameterEquiv_f (i : ι) :
    invParameterEquiv D q (f D q i) = e D q⁻¹ i :=
  lift_f (invParameterTuple D q q⁻¹ (inv_inv q).symm) i

@[simp] theorem invParameterEquiv_k (y : Y) :
    invParameterEquiv D q (k D q y) = k D q⁻¹ y :=
  lift_k (invParameterTuple D q q⁻¹ (inv_inv q).symm) y

@[simp] theorem invParameterEquiv_simpleK (i : ι) :
    invParameterEquiv D q (simpleK D q i) = simpleK D q⁻¹ i := by simp [simpleK_def]

@[simp] theorem invParameterEquiv_simpleKInv (i : ι) :
    invParameterEquiv D q (simpleKInv D q i) = simpleKInv D q⁻¹ i := by simp [simpleKInv_def]

@[simp] theorem invParameterEquiv_symm_e (i : ι) :
    (invParameterEquiv D q).symm (e D q⁻¹ i) = f D q i := by
  rw [AlgEquiv.symm_apply_eq, invParameterEquiv_f]

@[simp] theorem invParameterEquiv_symm_f (i : ι) :
    (invParameterEquiv D q).symm (f D q⁻¹ i) = e D q i := by
  rw [AlgEquiv.symm_apply_eq, invParameterEquiv_e]

@[simp] theorem invParameterEquiv_symm_k (y : Y) :
    (invParameterEquiv D q).symm (k D q⁻¹ y) = k D q y := by
  rw [AlgEquiv.symm_apply_eq, invParameterEquiv_k]

@[simp] theorem invParameterEquiv_symm_simpleK (i : ι) :
    (invParameterEquiv D q).symm (simpleK D q⁻¹ i) = simpleK D q i := by
  rw [AlgEquiv.symm_apply_eq, invParameterEquiv_simpleK]

@[simp] theorem invParameterEquiv_symm_simpleKInv (i : ι) :
    (invParameterEquiv D q).symm (simpleKInv D q⁻¹ i) = simpleKInv D q i := by
  rw [AlgEquiv.symm_apply_eq, invParameterEquiv_simpleKInv]

/-! ### The halves -/

variable {q}

/-- On the negative half, inverting the parameter is the identification of the half algebras for a
bicharacter and its inverse, with values in the positive half. -/
@[simp] theorem invParameterEquiv_negativeHalf (hq : q ≠ 0)
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    invParameterEquiv D q (negativeHalf D q x) = positiveHalf D q⁻¹
      (halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
        (cartanBraiding_inv_mul_cancel D hq) x) := by
  have h : (invParameterEquiv D q : _ →ₐ[K] _).comp (negativeHalf D q) =
      (positiveHalf D q⁻¹).comp (halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
        (cartanBraiding_inv_mul_cancel D hq) : _ →ₐ[K] _) :=
    half_algHom_ext_generators (cartanBraiding D q) (cartanBraiding_symm D q) fun i => by simp
  exact DFunLike.congr_fun h x

/-- On the positive half, inverting the parameter is the identification of the half algebras for a
bicharacter and its inverse, with values in the negative half. -/
@[simp] theorem invParameterEquiv_positiveHalf (hq : q ≠ 0)
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    invParameterEquiv D q (positiveHalf D q x) = negativeHalf D q⁻¹
      (halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
        (cartanBraiding_inv_mul_cancel D hq) x) := by
  have h : (invParameterEquiv D q : _ →ₐ[K] _).comp (positiveHalf D q) =
      (negativeHalf D q⁻¹).comp (halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
        (cartanBraiding_inv_mul_cancel D hq) : _ →ₐ[K] _) :=
    half_algHom_ext_generators (cartanBraiding D q) (cartanBraiding_symm D q) fun i => by simp
  exact DFunLike.congr_fun h x

end TauCeti.QuantizedEnvelopingAlgebra
