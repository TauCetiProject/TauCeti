/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform

/-!
# Checks for the normalization of the Hecke eigenvalues of `Δ`

The first coefficients of `Δ` are `(τ(1), τ(2), τ(3), τ(4), τ(6)) = (1, -24, 252, -1472, -6048)`.
They fix the arithmetic normalization of the Hecke eigenvalues: the prime-power recurrence, with
the power `p ^ (k - 1)` of weight `12`, gives `τ(4) = τ(2)² - 2¹¹ = 576 - 2048`, and coprime
multiplicativity gives `τ(6) = τ(2) τ(3) = -24 · 252`.
-/

public section

open UpperHalfPlane ModularForm TauCeti.ModularForm

namespace TauCeti.Examples.DiscriminantEigenform

/-- `τ(4) = τ(2)² - 2¹¹ τ(1) = 576 - 2048 = -1472`, by the prime-power recurrence at `2`. -/
theorem discriminant_qExpansion_coeff_four : (qExpansion 1 discriminant).coeff 4 = -1472 := by
  have h := discriminant_qExpansion_coeff_prime_pow_add_two Nat.prime_two 0
  norm_num [discriminant_qExpansion_coeff_one, discriminant_qExpansion_coeff_two] at h
  exact h

/-- `τ(6) = τ(2) τ(3) = -24 · 252 = -6048`, by multiplicativity at the coprime `2` and `3`. -/
theorem discriminant_qExpansion_coeff_six : (qExpansion 1 discriminant).coeff 6 = -6048 := by
  have h := discriminant_qExpansion_coeff_mul (m := 2) (n := 3) (by norm_num)
  norm_num [discriminant_qExpansion_coeff_two, discriminant_qExpansion_coeff_three] at h
  exact h

/-- `(τ(1), τ(2), τ(3), τ(4), τ(6)) = (1, -24, 252, -1472, -6048)`. -/
example : (qExpansion 1 discriminant).coeff 1 = 1 ∧ (qExpansion 1 discriminant).coeff 2 = -24 ∧
    (qExpansion 1 discriminant).coeff 3 = 252 ∧ (qExpansion 1 discriminant).coeff 4 = -1472 ∧
    (qExpansion 1 discriminant).coeff 6 = -6048 :=
  ⟨discriminant_qExpansion_coeff_one, discriminant_qExpansion_coeff_two,
    discriminant_qExpansion_coeff_three, discriminant_qExpansion_coeff_four,
    discriminant_qExpansion_coeff_six⟩

end TauCeti.Examples.DiscriminantEigenform
