/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.InverseParameter

/-!
# Braid operators and the inverse parameter

When every `qᵢ` is generic, the isomorphism `U_q ≃ U_(q⁻¹)` with `Eᵢ ↦ Fᵢ`, `Fᵢ ↦ Eᵢ` and
`K_y ↦ K_y` carries Lusztig's braid operator `Tᵢ` of `U_q` to the inverse `Tᵢ⁻¹` of the braid
operator of `U_(q⁻¹)`. So it carries a product of operators `Tᵢ` of `U_q` applied to `Fⱼ` to the
product of the operators `Tᵢ⁻¹` of `U_(q⁻¹)`, in the same order, applied to `Eⱼ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.invParameterEquiv_braidOperator`: the isomorphism carries `Tᵢ`
  to `Tᵢ⁻¹`.
* `TauCeti.QuantizedEnvelopingAlgebra.invParameterEquiv_braidOperator_symm`: it carries `Tᵢ⁻¹` to
  `Tᵢ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 37.
-/

public section

open Finset MulOpposite

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

omit [DecidableEq ι] in
include hgen in
/-- If every `qᵢ` is generic, then so is every `qᵢ⁻¹`. -/
theorem isGenericQuantumParameter_inv_pow_symmetrizer (i : ι) :
    IsGenericQuantumParameter (q⁻¹ ^ D.symmetrizer i) := by
  rw [inv_pow]
  exact (hgen i).inv

/-- **Inverting the parameter inverts the braid operators**: the isomorphism `U_q ≃ U_(q⁻¹)` that
exchanges the `Eᵢ` and the `Fᵢ` carries `Tᵢ` to `Tᵢ⁻¹`. -/
theorem invParameterEquiv_braidOperator (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    invParameterEquiv D q (braidOperator hgen i x) =
      (braidOperator (isGenericQuantumParameter_inv_pow_symmetrizer hgen) i).symm
        (invParameterEquiv D q x) := by
  have hgen' := isGenericQuantumParameter_inv_pow_symmetrizer hgen
  have h : (invParameterEquiv D q).toAlgHom.comp (braidOperator hgen i).toAlgHom =
      (braidOperator hgen' i).symm.toAlgHom.comp (invParameterEquiv D q).toAlgHom := by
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
    invParameterEquiv D q ((braidOperator hgen i).symm x) =
      braidOperator (isGenericQuantumParameter_inv_pow_symmetrizer hgen) i
        (invParameterEquiv D q x) := by
  rw [← AlgEquiv.symm_apply_eq, ← invParameterEquiv_braidOperator hgen,
    AlgEquiv.apply_symm_apply]

end TauCeti.QuantizedEnvelopingAlgebra
