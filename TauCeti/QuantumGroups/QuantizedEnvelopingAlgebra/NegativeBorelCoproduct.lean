/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.InverseBraiding
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BorelCoproduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator

import TauCeti.Algebra.Group.AddChar.Nat

/-!
# The negative Borel coproduct from the braided coproduct of `f`

The coproduct of the quantized enveloping algebra restricted to the negative half is recovered
from the braided coproduct `r₋` of Lusztig's half at `q⁻¹`, for `q ≠ 0`:
`Δ(F(y)) = Σ F(y₁) ⊗ K_(-κ(|y₁|)) F(y₂)` where `r₋(y) = Σ y₁ ⊗ y₂` and `κ(αᵢ) = dᵢhᵢ`, so that
`Δ(Fᵢ) = Fᵢ ⊗ Kᵢ⁻¹ + 1 ⊗ Fᵢ`. Here `F` is the negative half `f → U`, `θᵢ ↦ Fᵢ`, read on the
half `f'` for the braiding at `q⁻¹` through the canonical isomorphism `f ≃ f'` of
`TauCeti.halfEquivInv`: the two halves have the same radical.

The right-hand side is the algebra map `negativeBorelComul` out of the braided tensor square of
`f'`, given by `a ⊗ b ↦ (F(a) ⊗ K_(-κ(|a|)))(1 ⊗ F(b))`. Its left factor `negativeTwist` is
the positive twist `θᵢ ↦ Kᵢ ⊗ Eᵢ` followed by the swap and the Chevalley involution. The factors
commute up to the braiding at `q⁻¹` because conjugation by `K_(-κ(μ))` scales an element of `U⁻`
of degree `-ν` by `q^(-⟨ν, κ(μ)⟩)`, the inverse of the value of the Cartan bicharacter at
`(μ, ν)`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §3.1.
* K. McGerty, *Hall algebras and quantum Frobenius*, Duke Math. J. 154 (2010), §2.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

open BraidedTensorProduct

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "ℋ" => halfGradedPiece χ hχ
local notation "U" => QuantizedEnvelopingAlgebra D q

/-- The algebra map `f → U ⊗ U`, `θᵢ ↦ Fᵢ ⊗ Kᵢ⁻¹`: the twist `θᵢ ↦ Kᵢ ⊗ Eᵢ` of the positive
half followed by the swap of the factors and the Chevalley involution in each. On degree `ν` it is
`a ↦ F(a) ⊗ K_(-κ(ν))`. -/
def negativeTwist : Half χ hχ →ₐ[K] U ⊗[K] U :=
  ((Algebra.TensorProduct.map (chevalleyInvolution D q).toAlgHom
    (chevalleyInvolution D q).toAlgHom).comp (Algebra.TensorProduct.comm K U U).toAlgHom).comp
    (positiveTwist D q)

/-- The twist sends `θᵢ` to `Fᵢ ⊗ Kᵢ⁻¹`. -/
@[simp]
theorem negativeTwist_generator (i : ι) :
    negativeTwist D q (halfGenerator χ hχ i) = f D q i ⊗ₜ[K] simpleKInv D q i := by
  simp [negativeTwist, simpleK_def, simpleKInv_def]

/-- On the piece of degree `ν`, the twist is `a ↦ F(a) ⊗ K_(-κ(ν))`. -/
theorem negativeTwist_apply_of_mem {ν : ι →₀ ℕ} {a : Half χ hχ} (ha : a ∈ ℋ ν) :
    negativeTwist D q a = negativeHalf D q a ⊗ₜ[K] k D q (-D.degreeTorus ν) := by
  simp [negativeTwist, positiveTwist_apply_of_mem D q ha]

variable {q} (hq : q ≠ 0)

local notation "χ'" => cartanBraiding D q⁻¹
local notation "hχ'" => cartanBraiding_symm D q⁻¹
local notation "ℋ'" => halfGradedPiece χ' hχ'
local notation "ε" => halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
  (cartanBraiding_inv_mul_cancel D hq)

variable (ψ' : AddChar (ι →₀ ℕ) (AddChar (ι →₀ ℕ) K))
variable (hψ' : ∀ i j, ψ' (Finsupp.single i 1) (Finsupp.single j 1) = cartanBraiding D q⁻¹ i j)

include hψ' in
private theorem negativeTwist_commute ⦃μ ν : ι →₀ ℕ⦄ {a : Half χ' hχ'} (ha : a ∈ ℋ' μ)
    {b : Half χ' hχ'} (hb : b ∈ ℋ' ν) :
    ((1 : U) ⊗ₜ[K] negativeHalf D q ((ε).symm b)) * negativeTwist D q ((ε).symm a) =
      ψ' ν μ •
        (negativeTwist D q ((ε).symm a) * ((1 : U) ⊗ₜ[K] negativeHalf D q ((ε).symm b))) := by
  let ψ := AddChar.finsuppBichar (cartanBraiding D q)
  have hψ := AddChar.finsuppBichar_single_single (cartanBraiding D q)
  have hs : ψ' ν μ = (ψ μ ν)⁻¹ := eq_inv_of_mul_eq_one_right <|
    AddChar.apply_swap_mul_apply_eq_one_of_mul_eq_one (cartanBraiding_symm D q)
      (cartanBraiding_inv_mul_cancel D hq) hψ hψ' ν μ
  rw [negativeTwist_apply_of_mem D q (halfEquivInv_symm_mem_halfGradedPiece _ _ _ ha),
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    mul_k_of_mem_gradedPiece _
      (negativeHalf_mem_gradedPiece (halfEquivInv_symm_mem_halfGradedPiece _ _ _ hb)), hs,
    bicharacter_eq_zpow_pairing D q hq ψ hψ, ← zpow_neg]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  exact (TensorProduct.tmul_smul _ _ _)

include hψ' in
/-- **The negative Borel coproduct on the braided tensor square of the half at `q⁻¹`.** The
algebra map `a ⊗ b ↦ (F(a) ⊗ K_(-κ(|a|)))(1 ⊗ F(b))`. -/
def negativeBorelComul : BraidedTensorProduct K ℋ' ℋ' ψ' →ₐ[K] U ⊗[K] U :=
  BraidedTensorProduct.lift ℋ' ℋ' ψ' ((negativeTwist D q).comp (ε).symm.toAlgHom)
    (Algebra.TensorProduct.includeRight.comp ((negativeHalf D q).comp (ε).symm.toAlgHom))
    fun _ _ _ ha _ hb => by simpa using negativeTwist_commute D hq ψ' hψ' ha hb

/-- On a pure tensor with homogeneous left factor, the Borel coproduct is
`a ⊗ b ↦ F(a) ⊗ K_(-κ(|a|)) F(b)`. -/
theorem negativeBorelComul_tmul_of_mem {μ : ι →₀ ℕ} {a : Half χ' hχ'} (ha : a ∈ ℋ' μ)
    (b : Half χ' hχ') :
    negativeBorelComul D hq ψ' hψ' (tmul ℋ' ℋ' ψ' a b) =
      negativeHalf D q ((ε).symm a) ⊗ₜ[K]
        (k D q (-D.degreeTorus μ) * negativeHalf D q ((ε).symm b)) := by
  rw [negativeBorelComul, lift_tmul, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
    negativeTwist_apply_of_mem D q (halfEquivInv_symm_mem_halfGradedPiece _ _ _ ha),
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- **The coproduct on `U⁻` is reconstructed from the braided coproduct of the half at `q⁻¹`.**
`Δ(F(y)) = Σ F(y₁) ⊗ K_(-κ(|y₁|)) F(y₂)` where `r₋(y) = Σ y₁ ⊗ y₂`. -/
theorem comulAlgHom_negativeHalf (y : Half χ hχ) :
    comulAlgHom D q (negativeHalf D q y) =
      negativeBorelComul D hq ψ' hψ' (halfComul χ' hχ' ψ' hψ' (ε y)) := by
  have h : (comulAlgHom D q).comp (negativeHalf D q) =
      ((negativeBorelComul D hq ψ' hψ').comp
        (GradedAlgHom.toAlgHom (halfComul χ' hχ' ψ' hψ'))).comp (ε).toAlgHom := by
    ext i
    simp [negativeBorelComul_tmul_of_mem D hq ψ' hψ'
      (halfGenerator_mem_halfGradedPiece _ _ i), negativeBorelComul_tmul_of_mem D hq ψ' hψ'
      (SetLike.one_mem_graded ℋ'), simpleKInv_def]
  exact DFunLike.congr_fun h y

end QuantizedEnvelopingAlgebra

end TauCeti
