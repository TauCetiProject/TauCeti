/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Eigenvalues of operators near a nilpotent operator

If `N ^ n = 0`, the eigenvalues of an operator `X` near `N` are at most a constant times
`‖X - N‖ ^ (1 / n)`. The exponent cannot be improved: changing the zero corner entry of a nilpotent
Jordan block of size `n` to `ε` gives the eigenvalues `z` with `z ^ n = ε`. This is the source of
the fractional exponents in the perturbation theory of eigenvalues that are not semisimple.

## Main results

* `ContinuousLinearMap.exists_eventually_norm_le_rpow_inv_of_pow_eq_zero`: the bound on the
  eigenvalues of `X`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer, Chapter II, §1.2.
-/

public section

open Filter Module Topology

/-- **Eigenvalues near a nilpotent operator.** If `N ^ n = 0`, then every eigenvalue `z` of an
operator `X` near `N` satisfies `‖z‖ ≤ c ‖X - N‖ ^ (1 / n)`, with a constant `c` independent of `X`
and `z`. -/
theorem ContinuousLinearMap.exists_eventually_norm_le_rpow_inv_of_pow_eq_zero {𝕜 G : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {N : G →L[𝕜] G} {n : ℕ}
    (hN : N ^ n = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ X : G →L[𝕜] G in 𝓝 N, ∀ (z : 𝕜) (y : G), y ≠ 0 → X y = z • y →
      ‖z‖ ≤ c * ‖X - N‖ ^ (n : ℝ)⁻¹ := by
  -- Taking powers is Lipschitz near `N`.
  obtain ⟨K, t, ht, hK⟩ := (hasStrictFDerivAt_pow' (𝕜 := 𝕜) n (x := N)).exists_lipschitzOnWith
  refine ⟨(K : ℝ) ^ (n : ℝ)⁻¹, by positivity, mem_of_superset ht fun X hX z y hy hz ↦ ?_⟩
  have hn : n ≠ 0 := by
    rintro rfl
    exact hy (by simpa using congr($hN y))
  have hXn : ‖X ^ n‖ ≤ K * ‖X - N‖ := by
    simpa [hN] using hK.norm_sub_le hX (mem_of_mem_nhds ht)
  have hpow : (X ^ n) y = z ^ n • y := by
    simpa [← toLinearMap_pow] using
      End.HasEigenvector.pow_apply (f := (X : End 𝕜 G)) ⟨End.mem_eigenspace_iff.2 hz, hy⟩ n
  have hle : ‖z‖ ^ n ≤ K * ‖X - N‖ := by
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hy)
    rw [← norm_pow, ← norm_smul, ← hpow]
    exact (X ^ n).le_of_opNorm_le hXn y
  rw [← Real.mul_rpow K.coe_nonneg (norm_nonneg _), ← Real.pow_rpow_inv_natCast (norm_nonneg z) hn]
  gcongr
