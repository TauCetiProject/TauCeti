/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Real coordinates of complex vectors: dimensions

The real coordinate space `ι ⊕ ι → ℝ` of the real and imaginary parts of complex vectors
`ι → ℂ` (the target of `TauCeti.complexToRealPi`) has real dimension twice the complex dimension of
`ι → ℂ`. The `Fact` instances record this in the forms required by dimension conditions on a real
manifold modelled on `ι ⊕ ι → ℝ` carrying a complex structure with model fibre `ι → ℂ`. The real
dimension of `ℂⁿ⁺¹ = Fin (n + 1) → ℂ` itself is `2n + 2` (`TauCeti.finrank_real_fin_succ_complex`),
and that of `ℂ × ℂ` is `4` (`TauCeti.finrank_real_complex_prod`).
-/

public section

open Module

namespace TauCeti

variable {ι : Type*} [Finite ι]

/-- The real dimension of `ι ⊕ ι → ℝ` is twice the complex dimension of `ι → ℂ`. -/
theorem finrank_sum_eq_two_mul_finrank_complex :
    finrank ℝ (ι ⊕ ι → ℝ) = 2 * finrank ℂ (ι → ℂ) := by
  cases nonempty_fintype ι
  simp only [finrank_fintype_fun_eq_card, Fintype.card_sum]
  ring

/-- The real dimension of `ι ⊕ ι → ℝ` is twice the complex dimension of `ι → ℂ`, as a `Fact`. -/
instance fact_finrank_sum_eq_two_mul_finrank_complex :
    Fact (finrank ℝ (ι ⊕ ι → ℝ) = 2 * finrank ℂ (ι → ℂ)) :=
  ⟨finrank_sum_eq_two_mul_finrank_complex⟩

/-- The real dimension of the standard coordinate space `Fin (finrank ℝ (ι ⊕ ι → ℝ)) → ℝ` is twice
the complex dimension of `ι → ℂ`, as a `Fact`. -/
instance fact_finrank_fin_finrank_sum_eq_two_mul_finrank_complex :
    Fact (finrank ℝ (Fin (finrank ℝ (ι ⊕ ι → ℝ)) → ℝ) = 2 * finrank ℂ (ι → ℂ)) :=
  ⟨by rw [finrank_fin_fun]; exact finrank_sum_eq_two_mul_finrank_complex⟩

/-- `ℂⁿ⁺¹` has real dimension `2n + 2`. -/
theorem finrank_real_fin_succ_complex (n : ℕ) : finrank ℝ (Fin (n + 1) → ℂ) = 2 * n + 1 + 1 := by
  rw [Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- `ℂ × ℂ` has real dimension `4`. -/
theorem finrank_real_complex_prod : finrank ℝ (ℂ × ℂ) = 4 := by
  rw [finrank_prod, Complex.finrank_real_complex]

end TauCeti
