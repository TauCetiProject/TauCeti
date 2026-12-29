/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Recurrences for definite sums from telescoping relations

In the method of creative telescoping, a recurrence for the definite sum `f(m) = ∑ₖ F(m, k)` over
`k ∈ ℤ` comes from a relation `∑_{j ≤ J} aⱼ(n) F(n + j, k) = G(n, k + 1) - G(n, k)`. If
`F(n + j, ·)`, for `j ≤ J`, and `G(n, ·)` have finite support, summation over `k` gives
`∑_{j ≤ J} aⱼ(n) f(n + j) = 0`. The relation is needed at the given `n` only, but there at every
`k ∈ ℤ`.

## Main results

* `TauCeti.sum_smul_finsum_eq_zero_of_telescoping`: the summation step, for a finite family of
  functions `ℤ → M` with values in an additive commutative group and arbitrary coefficients.
* `TauCeti.sum_mul_finsum_eq_zero_of_telescoping`: the recurrence for the definite sum, with
  polynomial coefficients `aⱼ`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, (6.1.3)–(6.1.4),
  pp. 104–105.

The proof is adapted from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), file
`COMB/Hypergeometric/Zeilberger.lean`, `COMB.sum_mul_finsum_eq_zero_of_telescoping`, where the
relation is assumed for every `n`.

A prior form with values in a module is in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMFMathlib/Algebra/BigOperators/CreativeTelescoping.lean`,
`Finset.sum_finsum_eq_zero_of_telescoping_certificate`, by the same argument.
-/

public section

open Function

namespace TauCeti

/-- If finitely many finitely supported functions `f j : ℤ → M` satisfy
`∑ⱼ cⱼ • f j k = g (k + 1) - g k` for every `k ∈ ℤ`, with `g` of finite support, then their sums
over `ℤ` satisfy `∑ⱼ cⱼ • ∑ₖ f j k = 0`. -/
theorem sum_smul_finsum_eq_zero_of_telescoping {ι R M : Type*} [AddCommGroup M] [DistribSMul R M]
    {s : Finset ι} {c : ι → R} {f : ι → ℤ → M} {g : ℤ → M}
    (h : ∀ k, ∑ j ∈ s, c j • f j k = g (k + 1) - g k)
    (hf : ∀ j ∈ s, (f j).HasFiniteSupport) (hg : g.HasFiniteSupport) :
    ∑ j ∈ s, c j • ∑ᶠ k, f j k = 0 := by
  calc ∑ j ∈ s, c j • ∑ᶠ k, f j k
      = ∑ᶠ k, ∑ j ∈ s, c j • f j k := by
        rw [finsum_sum_comm s _ fun j hj ↦ (hf j hj).fun_comp (smul_zero (c j))]
        exact Finset.sum_congr rfl fun j hj ↦ smul_finsum' (c j) (hf j hj)
    _ = ∑ᶠ k, (g (k + 1) - g k) := finsum_congr h
    _ = 0 := by
        rw [finsum_sub_distrib (hg.fun_comp_of_injective (add_left_injective 1)) hg, sub_eq_zero]
        exact finsum_comp_equiv (Equiv.addRight 1)

/-- **The recurrence for a definite sum** (Petkovšek–Wilf–Zeilberger, (6.1.3)–(6.1.4),
pp. 104–105). Let `a₀, …, a_J` be polynomials and let `n ∈ ℕ` be such that
`∑_{j ≤ J} aⱼ(n) F(n + j, k) = G(n, k + 1) - G(n, k)` for every `k ∈ ℤ`. If `F(n + j, ·)`, for
`j ≤ J`, and `G(n, ·)` have finite support, then the sums `f(m) = ∑ₖ F(m, k)` satisfy
`∑_{j ≤ J} aⱼ(n) f(n + j) = 0`. -/
theorem sum_mul_finsum_eq_zero_of_telescoping {R : Type*} [Ring R] {J : ℕ}
    (a : Fin (J + 1) → Polynomial R) {F G : ℕ → ℤ → R} {n : ℕ}
    (h : ∀ k : ℤ, ∑ j : Fin (J + 1), (a j).eval (n : R) * F (n + j) k = G n (k + 1) - G n k)
    (hF : ∀ j ≤ J, (F (n + j)).HasFiniteSupport) (hG : (G n).HasFiniteSupport) :
    ∑ j : Fin (J + 1), (a j).eval (n : R) * ∑ᶠ k, F (n + j) k = 0 := by
  simp only [← smul_eq_mul] at h ⊢
  exact sum_smul_finsum_eq_zero_of_telescoping h (fun j _ ↦ hF j j.is_le) hG

end TauCeti
