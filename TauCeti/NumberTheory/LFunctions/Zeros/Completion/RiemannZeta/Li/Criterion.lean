/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.GramMatrix
import TauCeti.NumberTheory.LFunctions.Zeros.BombieriLagarias.Criterion

/-!
# Li's criterion for the Riemann hypothesis

The Riemann hypothesis is equivalent to nonnegativity of all Li coefficients of positive
index, and also to positive semidefiniteness of all finite Li Gram matrices.

By `liCoeff_eq_tsum`, the Li coefficients are the power sums in `TauCeti.bombieriLagarias`
for the nontrivial zeros of the Riemann zeta function, counted with multiplicity. Their
nonnegativity puts every zero in the half-plane `Re ρ ≤ 1/2`. The same bound at `1 - ρ`
then puts every zero on the critical line. For the matrix criterion, the last diagonal
entry of the matrix of size `n ≥ 1` is twice the coefficient of index `n`.

## References

* X.-J. Li, *The positivity of a sequence of numbers and the Riemann hypothesis*,
  J. Number Theory 65 (1997), 325–333.
* E. Bombieri and J. C. Lagarias, *Complements to Li's criterion for the Riemann hypothesis*,
  J. Number Theory 77 (1999), 274–287.
* J. C. Lagarias, *Li coefficients for automorphic L-functions*, arXiv:math/0404394v4,
  §3, pp. 13–14, for the pairing of Li's test functions.
-/

public section

namespace TauCeti.LFunctions

/-- **Li's criterion.** The Riemann hypothesis holds if and only if every Li coefficient
of positive index is nonnegative. -/
theorem riemannHypothesis_iff_liCoeff_nonneg :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeff n := by
  refine ⟨fun h n _ ↦ liCoeff_nonneg_of_riemannHypothesis h n, fun h ↦ ?_⟩
  have hle : ∀ ρ, zetaZeroMult ρ ≠ 0 → ρ.re ≤ 1 / 2 := by
    apply (bombieriLagarias zetaZeroMult zetaZeroMult_one
      summable_zetaZeroMult_mul_one_add_abs_re_div_one_add_norm_sq).2.mpr
    intro n
    rw [← liCoeff_eq_tsum]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [liCoeff_zero]
    · exact h n hn
  refine riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero.mpr fun ρ hρ ↦ ?_
  have hreflect := hle (1 - ρ) (by rwa [zetaZeroMult_one_sub])
  rw [Complex.sub_re, Complex.one_re] at hreflect
  exact le_antisymm (hle ρ hρ) (by linarith only [hreflect])

/-- **Gram-matrix criterion.** The Riemann hypothesis holds if and only if the Gram matrices
of Li's test functions `G₁, …, G_N` are positive semidefinite for every size `N`. -/
theorem riemannHypothesis_iff_liGramMatrix_posSemidef :
    RiemannHypothesis ↔ ∀ N : ℕ, (liGramMatrix N).PosSemidef := by
  refine ⟨fun h N ↦ (liGramMatrix_posDef_of_riemannHypothesis h N).posSemidef, fun h ↦ ?_⟩
  exact riemannHypothesis_iff_liCoeff_nonneg.mpr fun n _ ↦
    liCoeff_nonneg_of_posSemidef_liGramMatrix (h n)

end TauCeti.LFunctions
