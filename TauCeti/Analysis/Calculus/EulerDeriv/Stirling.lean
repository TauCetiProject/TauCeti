/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.EulerDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
public import Mathlib.Combinatorics.Enumerative.Stirling
import TauCeti.Combinatorics.Enumerative.Stirling.Sum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Finite-order Stirling expansion of Euler differentiation

The j-th Euler iterate is the sum of ordinary derivatives of orders l ≤ j,
weighted by the second-kind Stirling number S(j,l) and the scalar power q^l.
Only j continuous derivatives at the evaluation point are required. The formula
holds for functions into any normed vector space over a nontrivially normed field.
It converts Euler operators in differential equations and q-series into ordinary derivatives.

## Provenance

This construction generalizes the original formalization in
[PR #58967](https://github.com/TauCetiProject/TauCeti/pull/58967), specifically its
`TauCeti/Analysis/ODE/Complex/EulerOperator.lean` and
`TauCeti/Combinatorics/Enumerative/Stirling.lean` modules. The Euler operator and Stirling expansion
are extracted here into reusable calculus and combinatorics APIs.

-/

public noncomputable section
open scoped BigOperators

namespace TauCeti
variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma hasDerivAt_stirling_term {f : 𝕜 → F} {q : 𝕜} {j l : ℕ}
    (hf : ContDiffAt 𝕜 (j + 1 : ℕ) f q) (hl : l ≤ j) :
    HasDerivAt (fun z ↦ Nat.stirlingSecond j l • (z ^ l • iteratedDeriv l f z))
      (Nat.stirlingSecond j l • (q ^ l • iteratedDeriv (l + 1) f q +
        ((l : 𝕜) * q ^ (l - 1)) • iteratedDeriv l f q)) q := by
  have hd : HasDerivAt (iteratedDeriv l f) (iteratedDeriv (l + 1) f q) q := by
    simpa only [iteratedDerivWithin_univ] using
      (contDiffWithinAt_univ.mpr hf).hasDerivAt_iteratedDerivWithin
        (by exact_mod_cast Nat.lt_succ_of_le hl) Filter.univ_mem
  simpa only [Nat.cast_smul_eq_nsmul] using
    ((hasDerivAt_pow l q).fun_smul hd).fun_const_smul (Nat.stirlingSecond j l : 𝕜)

/-- If `ContDiffAt 𝕜 j f q`, the j-th Euler iterate equals
`∑ l ∈ Finset.range (j + 1), Nat.stirlingSecond j l • (q ^ l • iteratedDeriv l f q)`.
The coefficients are Stirling numbers of the second kind. -/
theorem eulerDeriv_iterate_eq_sum_stirlingSecond_smul_pow_smul_iteratedDeriv
    {f : 𝕜 → F} {q : 𝕜} (j : ℕ) (hf : ContDiffAt 𝕜 j f q) :
    (eulerDeriv^[j]) f q = ∑ l ∈ Finset.range (j + 1),
      Nat.stirlingSecond j l • (q ^ l • iteratedDeriv l f q) := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      rw [eulerDeriv_apply]
      have hf' : ContDiffAt 𝕜 (j : ℕ) f q := hf.of_le (by exact_mod_cast Nat.le_succ j)
      have hev : (eulerDeriv^[j]) f =ᶠ[nhds q] fun z ↦
          ∑ l ∈ Finset.range (j + 1), Nat.stirlingSecond j l • (z ^ l • iteratedDeriv l f z) := by
        filter_upwards [hf'.eventually (by simp)] with z hz
        exact ih hz
      have hsum := HasDerivAt.fun_sum (u := Finset.range (j + 1))
        (fun l hl ↦ hasDerivAt_stirling_term hf (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))
      rw [hev.deriv_eq, hsum.deriv, Finset.smul_sum]
      have hmul (l : ℕ) : q • (Nat.stirlingSecond j l •
          (q ^ l • iteratedDeriv (l + 1) f q + ((l : 𝕜) * q ^ (l - 1)) • iteratedDeriv l f q)) =
          Nat.stirlingSecond j l • (l • (q ^ l • iteratedDeriv l f q) +
            q ^ (l + 1) • iteratedDeriv (l + 1) f q) := by
        rw [smul_comm q (Nat.stirlingSecond j l), smul_add]
        congr 1
        rw [add_comm]
        congr 1
        · rw [smul_smul, ← Nat.cast_smul_eq_nsmul 𝕜 l, smul_smul]
          congr 1
          cases l <;> simp [pow_succ]
          ring
        · rw [smul_smul, pow_succ']
      simp_rw [hmul]
      exact Nat.sum_stirlingSecond_nsmul_add_shift (fun l ↦ q ^ l • iteratedDeriv l f q) j

end TauCeti
