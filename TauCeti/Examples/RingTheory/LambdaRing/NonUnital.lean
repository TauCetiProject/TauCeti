/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.NonUnital.Gamma
public import TauCeti.RingTheory.LambdaRing.NonUnital.SquareZero

/-!
# Examples of nonunital λ-algebras

Let `I` be a commutative ring without unit in which every product is zero.

* In the weight-one structure `λⁿ x = (-1)ⁿ⁺¹ x`, for the augmentation `ℤ ⊕ I → ℤ` that vanishes on
  `I`, the γ-filtration has `F¹ I = I` and `F² I = 0`.
* The operations `λⁿ x = x` for `n ≥ 1` also form a nonunital pre-λ structure on `I`, but it is not
  special unless `8 I = 0`: it has `ψ² (ψ² x) = 4 x` and `ψ⁴ x = -4 x`. The sign in the weight-one
  structure is necessary.

## References

* C. Soulé, *Opérations en K-théorie algébrique*, Canad. J. Math. 37 (1985), §§1.4–1.5.
-/

public noncomputable section

open Finset Unitization

namespace TauCeti.NonUnitalPreLambdaStructure.Examples

variable {I : Type*} [NonUnitalCommRing I] (h : ∀ x y : I, x * y = 0)

/-- In the weight-one structure, `γⁿ x = 0` for `n ≥ 2`. -/
theorem weightOne_gamma_lambda_add_two (n : ℕ) (x : I) :
    (weightOne h).gamma.lambda (n + 2) x = 0 := by
  have hsum := Int.alternating_sum_range_choose_of_ne (n := n + 1) (by omega)
  rw [gamma_lambda_succ, ← zero_smul ℤ x, ← hsum, sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [weightOne_lambda h j.succ_ne_zero, ← natCast_zsmul, smul_smul]
  congr 1
  rw [Nat.succ_eq_add_one, pow_add]
  ring

/-- `F¹ I = I` in the weight-one structure. -/
example : (PreLambdaStructure.binomial ℤ).nonUnitalGammaFiltration (weightOne h)
    ((⊥ : Ideal ℤ).comap (fstHom ℤ I)) 1 = ⊤ :=
  eq_top_iff.2 fun x _ => by
    simpa using PreLambdaStructure.gamma_lambda_mem_nonUnitalGammaFiltration
      (Λ := PreLambdaStructure.binomial ℤ) (N := weightOne h) (n := 1)
      (K := (⊥ : Ideal ℤ).comap (fstHom ℤ I)) (x := x) (by simp)

/-- `F² I = 0` in the weight-one structure. -/
example : (PreLambdaStructure.binomial ℤ).nonUnitalGammaFiltration (weightOne h)
    ((⊥ : Ideal ℤ).comap (fstHom ℤ I)) 2 = ⊥ := by
  rw [PreLambdaStructure.nonUnitalGammaFiltration_comap_fst_eq_span h, Submodule.span_eq_bot]
  rintro _ ⟨i, j, hij, a, ha, x, rfl⟩
  rcases eq_or_ne i 0 with rfl | hi
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
    rw [weightOne_gamma_lambda_add_two, smul_zero]
  · have ha₀ :=
      PreLambdaStructure.gammaFiltration_le_self (PreLambdaStructure.isLambdaIdeal_bot _) hi ha
    rw [Ideal.mem_bot.1 ha₀, zero_smul]

/-- The structure `λⁿ x = x`, for `n ≥ 1`, on a ring with zero multiplication. -/
def constant : NonUnitalPreLambdaStructure I where
  lambda n x := if n = 0 then 0 else x
  lambda_zero x := by simp
  lambda_one x := by simp
  lambda_add n x y := by split_ifs <;> simp [h]

/-- The structure `λⁿ x = x` is not special as soon as `8 x ≠ 0` for some `x`. -/
example (x : I) (hx : 8 • x ≠ 0) :
    ¬ (constant h).IsSpecialOver (PreLambdaStructure.binomial ℤ) := fun hs => hx <| by
  have hadams := (isSpecialOver_iff_unitization.1 hs).adams_adams 2 2 (x : Unitization ℤ I)
  simp only [PreLambdaStructure.unitization_adams_inr, adams_of_mul_eq_zero _ h, constant] at hadams
  have := inr_injective hadams
  norm_num [smul_smul] at this
  rw [← natCast_zsmul, show ((8 : ℕ) : ℤ) = 4 - (-4) by norm_num, sub_smul, this]
  simp

end TauCeti.NonUnitalPreLambdaStructure.Examples
