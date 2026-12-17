/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Braiding
public import TauCeti.QuantumGroups.HalfAlgebra.Hopf.NilpotentPairing

/-!
# The pairing of the halves of a quantized enveloping algebra

For a Cartan datum and `q ≠ 0`, the positive half `U⁺` is Lusztig's half for the braiding
`χ(αᵢ, αⱼ) = q^(dᵢaᵢⱼ)` and the negative half `U⁻` is the half for the braiding at `q⁻¹`, its
pointwise inverse. Lusztig's pairing `p` of `U⁺` with `U⁻` is the form of the half at `q⁻¹` with
norms `cᵢ = (qᵢ − qᵢ⁻¹)⁻¹`, so that `p(Eᵢ, Fⱼ) = δᵢⱼ cᵢ` and `p(Eᵢ², Fᵢ²) = (1 + qᵢ⁻²) cᵢ²`.
Its Hopf-pairing identities for the two braided coproducts are
`TauCeti.halfNilpotentPairing_mul_left` and `TauCeti.halfNilpotentPairing_mul_right`, with the
Cartan bicharacters at `q` and `q⁻¹`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
* K. McGerty, *Hall algebras and quantum Frobenius*, Duke Math. J. 154 (2010), §2.
-/

public section

noncomputable section

namespace TauCeti

namespace CartanDatum

variable {K I X Y : Type*} [Field K] [DecidableEq I] [AddCommGroup X] [AddCommGroup Y]
  (D : CartanDatum I X Y) {q : K}

omit [DecidableEq I] in
/-- The braiding at `q⁻¹` is the pointwise inverse of the braiding at `q`. -/
theorem cartanBraiding_inv_mul (hq : q ≠ 0) (i j : I) :
    cartanBraiding D q⁻¹ i j * cartanBraiding D q i j = 1 := by
  rw [cartanBraiding_apply, cartanBraiding_apply, inv_pow, inv_zpow]
  exact inv_mul_cancel₀ (zpow_ne_zero _ (pow_ne_zero _ hq))

/-- **Lusztig's pairing of the positive and negative halves.** The pairing of the half at `q`
with the half at `q⁻¹` given by the form of the latter with norms `cᵢ = (qᵢ − qᵢ⁻¹)⁻¹`. -/
def nilpotentPairing (hq : q ≠ 0) :
    Half (cartanBraiding D q) (cartanBraiding_symm D q) →ₗ[K]
      Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹) →ₗ[K] K :=
  halfNilpotentPairing (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
    (D.cartanBraiding_inv_mul hq) fun i => (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹

/-- The pairing is the nilpotent pairing of the halves with norms `(qᵢ − qᵢ⁻¹)⁻¹`. -/
theorem nilpotentPairing_def (hq : q ≠ 0) : D.nilpotentPairing hq =
    halfNilpotentPairing (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
      (D.cartanBraiding_inv_mul hq) fun i => (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ :=
  (rfl)

/-- `p(Eᵢ, Fⱼ) = δᵢⱼ (qᵢ − qᵢ⁻¹)⁻¹`. -/
@[simp]
theorem nilpotentPairing_generator_generator (hq : q ≠ 0) (i j : I) :
    D.nilpotentPairing hq (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i)
      (halfGenerator (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹) j) =
      if i = j then (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ else 0 := by
  rw [nilpotentPairing_def, halfNilpotentPairing_generator_generator]

/-- `p(Eᵢ², Fᵢ²) = (1 + qᵢ⁻²) cᵢ²`: the negative half is braided by the inverse braiding. -/
theorem nilpotentPairing_generator_sq (hq : q ≠ 0) (i : I) :
    D.nilpotentPairing hq (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i ^ 2)
      (halfGenerator (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹) i ^ 2) =
      (1 + ((q ^ D.symmetrizer i) ^ 2)⁻¹) *
        ((q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹) ^ 2 := by
  rw [nilpotentPairing_def, halfNilpotentPairing_apply,
    map_pow (halfEquivInv _ _ _), halfEquivInv_generator, sq (halfGenerator _ _ i),
    halfPairingWithNorms_mul_generator_left, halfRemoveRight_mul,
    halfRemoveRight_generator]
  simp only [halfScale_generator, cartanBraiding_apply, D.cartan_apply_self, ite_true, mul_one,
    one_mul, map_add, map_smul, halfPairingWithNorms_generator_generator, smul_eq_mul, zpow_ofNat]
  generalize (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ = c
  rw [inv_pow]
  ring

/-- The pairing is nondegenerate when no `qᵢ²` is one. -/
theorem nilpotentPairing_nondegenerate (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1) :
    (D.nilpotentPairing hq).Nondegenerate := by
  refine halfNilpotentPairing_nondegenerate _ _ _ _ fun i => (inv_ne_zero ?_).isUnit
  have hqi : q ^ D.symmetrizer i ≠ 0 := pow_ne_zero _ hq
  rw [sub_ne_zero]
  intro h
  apply hq2 i
  rw [sq]
  nth_rw 2 [h]
  exact mul_inv_cancel₀ hqi

end CartanDatum

end TauCeti
