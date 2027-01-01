/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Gamma1Dimension
public import TauCeti.NumberTheory.ModularForms.Newforms.Dimension

/-!
# Arithmetic dimension of the full newspace on Γ₁(N)

The old/new decomposition (Diamond and Shurman, *A First Course in Modular Forms*,
Theorem 5.8.3) gives a divisor sum with coefficients from the convolution square of
the Möbius function. Substituting `CongruenceSubgroup.gamma1CuspDim` removes all
lower-level vector spaces from that sum, including at the small divisors of N.
This follows the trivial-character calculation in
`TauCeti.NumberTheory.ModularForms.Newforms.Gamma0Dimension`.
-/

public section

namespace TauCeti

open CongruenceSubgroup
open scoped ArithmeticFunction.Moebius

/-- The dimension of the newspace across all nebentypes at level N and weight at least two,
as a divisor sum of arithmetic functions of the weight and level. -/
theorem natCast_finrank_cuspFormsNew_eq_sum_gamma1CuspDim {N : ℕ} [NeZero N] {k : ℤ}
    (hk : 2 ≤ k) :
    (Module.finrank ℂ (cuspFormsNew N k) : ℚ) =
      ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * gamma1CuspDim k M := by
  have h := congrArg (Int.cast : ℤ → ℚ)
    (natCast_finrank_cuspFormsNew_eq_sum_divisors (N := N) k)
  push_cast at h
  rw [h]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have : NeZero M := ⟨(Nat.pos_of_mem_divisors hM).ne'⟩
  rw [finrank_cuspForm_eq_gamma1CuspDim M hk]

end TauCeti
