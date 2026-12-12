/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor
import TauCeti.Analysis.Matrix.WeightCommutatorSum

/-!
# Gaussian decay of principal-minor products on the unitary group

For a unitary matrix `k ∈ Matrix.unitaryGroup n 𝕜` over an `RCLike` field `𝕜` and an integer weight
`w : n → ℤ`, multiplying the one-minor Gaussian bound
`Matrix.norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two_of_mem_unitaryGroup` over
all thresholds `t` in the range of `w` and evaluating the sum of squared commutator norms via
`Matrix.sum_Ioc_frobenius_norm_lie_diagonal_ite_sq_eq_sum_abs_sub_mul` gives the Gaussian decay
estimate `‖k.principalMinorProd w‖ ^ 2 ≤ exp (-(∑ i, ∑ j, |w i - w j| * ‖k i j‖ ^ 2) / 2)`.

## Main results

* `TauCeti.norm_principalMinorProd_sq_le_exp_of_mem_unitaryGroup`: Gaussian decay of
  `‖k.principalMinorProd w‖ ^ 2` for `k ∈ Matrix.unitaryGroup n 𝕜`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `New.DiscreteSeries.norm_weightMinors_sq_le_exp` in
  `src/New/Appendix/DiscreteSeries/GaussianShape.lean`, generalized from `maxCompactU ε` / `ℂ`
  to `Matrix.unitaryGroup n 𝕜` over any `[RCLike 𝕜]`.
-/

public section

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

/-- On the unitary group `Matrix.unitaryGroup n 𝕜`, the product of principal minors
`k.principalMinorProd w` satisfies the Gaussian decay bound
`‖k.principalMinorProd w‖ ^ 2 ≤ exp (-(∑ i, ∑ j, |w i - w j| * ‖k i j‖ ^ 2) / 2)`. -/
theorem norm_principalMinorProd_sq_le_exp_of_mem_unitaryGroup {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {k : Matrix n n 𝕜} (hk : k ∈ Matrix.unitaryGroup n 𝕜)
    (w : n → ℤ) :
    ‖k.principalMinorProd w‖ ^ 2 ≤
      Real.exp (-(∑ i : n, ∑ j : n, (|w i - w j| : ℝ) * ‖k i j‖ ^ 2) / 2) := by
  let M : ℕ := Finset.univ.sup fun a ↦ (w a).natAbs
  have hw : ∀ i : n, -(M : ℤ) ≤ w i ∧ w i ≤ (M : ℤ) := fun i ↦ by
    have hle : ((w i).natAbs : ℤ) ≤ (M : ℤ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := fun a ↦ (w a).natAbs) (Finset.mem_univ i))
    have habs : |w i| ≤ (M : ℤ) := by rwa [← Int.natCast_natAbs]
    exact abs_le.mp habs
  have hdet : ‖k.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hk)
  calc ‖k.principalMinorProd w‖ ^ 2
      = ∏ t ∈ Finset.Ioc (-(M : ℤ)) M,
          ‖k.principalMinor (Finset.univ.filter fun a ↦ t ≤ w a)‖ ^ 2 := by
        rw [Matrix.principalMinorProd_def, norm_prod, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [norm_div]
        have hden : ‖if t ≤ 0 then k.det else 1‖ = 1 := by split_ifs <;> simp [hdet]
        rw [hden, div_one]
    _ ≤ ∏ t ∈ Finset.Ioc (-(M : ℤ)) M,
          Real.exp (-‖⁅Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : 𝕜) else 0), k⁆‖ ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun t _ ↦ by
          simpa [Finset.mem_filter, Finset.mem_univ] using
            norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two_of_mem_unitaryGroup
              hk (Finset.univ.filter fun a ↦ t ≤ w a)
    _ = Real.exp (-(∑ i : n, ∑ j : n, (|w i - w j| : ℝ) * ‖k i j‖ ^ 2) / 2) := by
        rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
          Matrix.sum_Ioc_frobenius_norm_lie_diagonal_ite_sq_eq_sum_abs_sub_mul hw k]

end TauCeti
