/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import TauCeti.NumberTheory.HeckeRing.Algebra

import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv

/-!
# Inversion reverses the Hecke product

Let `Δ` be a submonoid of a group `G` and `(H₁, Δ, H₂)` a Hecke triple. Inversion `g ↦ g⁻¹` is an
anti-automorphism of `G`: it carries the double coset `H₁ g H₂` to `H₂ g⁻¹ H₁`, and `Δ` to the
pointwise inverse submonoid `Δ⁻¹`, so `(H₂, Δ⁻¹, H₁)` is again a Hecke triple
(`IsHeckeTriple.inv`). The induced bijection of double cosets `H₁\Δ/H₂ ≃ H₂\Δ⁻¹/H₁`
(`HeckeCoset.invEquiv`) extends linearly to `HeckeCosetModule Δ H₁ H₂ R ≃ₗ[R]
HeckeCosetModule Δ⁻¹ H₂ H₁ R` (`HeckeCosetModule.invLinearEquiv`); these need no convolution
theory and live in `TauCeti.NumberTheory.HeckeRing.Basic`. This file proves that the linear
extension reverses the convolution product at mixed levels: `ι(f * g) = ι(g) * ι(f)`
(`HeckeCosetModule.invLinearEquiv_mul`). On the diagonal it is an anti-isomorphism of algebras
`𝕋 Δ H R ≃ₐ[R] (𝕋 Δ⁻¹ H R)ᵐᵒᵖ` (`HeckeCosetModule.invAlgEquiv`).

The combinatorial input is the transport of Shimura's multiplicity under inversion,
`m_{H₁H₂H₃}(g, h; d) = m_{H₃H₂H₁}(h⁻¹, g⁻¹; d⁻¹)` (`DoubleCoset.multiplicity_inv`, in
`TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv`), which needs no finiteness.

Unlike `HeckeAntiInvolution`, which is data on a single submonoid `Δ` mapped to itself, inversion
changes the ambient submonoid; the inverse submonoid is what makes it available for every Hecke
triple, for instance for `Δ` the integral matrices of nonzero determinant in `GL₂(ℚ)`, which is
not closed under inversion. Through it a left action of `𝕋 Δ⁻¹ H R` is a right action of
`𝕋 Δ H R`, which is how the Hecke operators defined by right-coset sums are organized.

## Main definitions

* `HeckeCosetModule.invAlgEquiv`: the anti-isomorphism of Hecke algebras
  `𝕋 Δ H R ≃ₐ[R] (𝕋 Δ⁻¹ H R)ᵐᵒᵖ`.

## Main results

* `HeckeCosetModule.invLinearEquiv_structureConstants`: inversion carries the structure
  constants of `(D₁, D₂)` to those of `(D₂⁻¹, D₁⁻¹)`.
* `HeckeCosetModule.invLinearEquiv_mul`: inversion reverses the convolution product.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1 and §3.4.
-/

public section

open DoubleCoset Subgroup
open scoped Pointwise HeckeCosetModule

variable {G : Type*} [Group G]

namespace HeckeCosetModule

open HeckeCoset

variable {Δ : Submonoid G} {H₁ H₂ H₃ : Subgroup G} (R : Type*)

section Semiring

variable [Semiring R]

/-- **Inversion of the structure constants**: inversion carries the structure constants of
`(D₁, D₂)` to those of `(D₂⁻¹, D₁⁻¹)`, read at the chosen representatives. -/
theorem invLinearEquiv_structureConstants [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (D₁ : HeckeCoset Δ H₁ H₂) (D₂ : HeckeCoset Δ H₂ H₃) :
    invLinearEquiv R (structureConstants R H₁ H₂ H₃ D₁.rep D₂.rep) =
      structureConstants R H₃ H₂ H₁ (invEquiv D₂).rep (invEquiv D₁).rep := by
  ext E
  have hE := rep_invEquiv_mem_doubleCoset (invEquiv.symm E)
  rw [Equiv.apply_symm_apply] at hE
  rw [invLinearEquiv_apply, structureConstants_apply, structureConstants_apply,
    multiplicity_doubleCoset_congr_first H₃ H₂ H₁ _ _ (rep_invEquiv_mem_doubleCoset D₂),
    multiplicity_doubleCoset_congr_second H₃ H₂ H₁ _ _ (rep_invEquiv_mem_doubleCoset D₁),
    multiplicity_doubleCoset_congr _ _ hE, multiplicity_inv]

/-- Inversion fixes the identity of the Hecke ring. -/
@[simp]
theorem invLinearEquiv_one {H : Subgroup G} : invLinearEquiv R (1 : 𝕋 Δ H R) = 1 := by
  rw [one_def, one_def, invLinearEquiv_single, invEquiv_one]

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- **Inversion reverses the convolution product** of Hecke coset modules:
`ι(f * g) = ι(g) * ι(f)`, at mixed levels and over any commutative semiring of coefficients. -/
theorem invLinearEquiv_mul [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (f : HeckeCosetModule Δ H₁ H₂ R) (g : HeckeCosetModule Δ H₂ H₃ R) :
    invLinearEquiv R (mul R f g) = mul R (invLinearEquiv R g) (invLinearEquiv R f) := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp only [zero_mul, map_zero, mul_zero]
  | hadd f₁ f₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, mul_add]
  | hsingle D₁ a =>
    induction g using HeckeCosetModule.induction_linear with
    | h0 => simp only [mul_zero, map_zero, zero_mul]
    | hadd g₁ g₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, add_mul]
    | hsingle D₂ b =>
      rw [mul_single_single, invLinearEquiv_single, invLinearEquiv_single, mul_single_single,
        map_smul, map_smul, invLinearEquiv_structureConstants, smul_comm]

/-- **Inversion is an anti-isomorphism of Hecke algebras**: `[H g H] ↦ [H g⁻¹ H]` is an
`R`-algebra isomorphism from `𝕋 Δ H R` to the opposite of `𝕋 Δ⁻¹ H R`. -/
noncomputable def invAlgEquiv {H : Subgroup G} [IsHeckeTriple Δ H H] :
    𝕋 Δ H R ≃ₐ[R] (𝕋 Δ⁻¹ H R)ᵐᵒᵖ where
  toFun f := MulOpposite.op (invLinearEquiv R f)
  invFun f := (invLinearEquiv R).symm f.unop
  left_inv f := by simp
  right_inv f := by simp
  map_mul' f g := by rw [mul_def, invLinearEquiv_mul, ← mul_def, MulOpposite.op_mul]
  map_add' f g := by simp
  map_smul' a f := by simp

/-- `invAlgEquiv` is `invLinearEquiv` followed by `MulOpposite.op`. -/
@[simp]
theorem invAlgEquiv_apply {H : Subgroup G} [IsHeckeTriple Δ H H] (f : 𝕋 Δ H R) :
    invAlgEquiv R f = MulOpposite.op (invLinearEquiv R f) :=
  (rfl)

/-- The inverse of `invAlgEquiv` is `MulOpposite.unop` followed by the inverse of
`invLinearEquiv`. -/
@[simp]
theorem invAlgEquiv_symm_apply {H : Subgroup G} [IsHeckeTriple Δ H H] (f : (𝕋 Δ⁻¹ H R)ᵐᵒᵖ) :
    (invAlgEquiv R).symm f = (invLinearEquiv R).symm f.unop :=
  (rfl)

end CommSemiring

end HeckeCosetModule
