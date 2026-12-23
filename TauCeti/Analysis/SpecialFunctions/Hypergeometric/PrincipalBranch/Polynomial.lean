/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Terminating Gauss polynomials and their parameter limits

At `a = -m`, the principal branch is a binomial sum on the cut plane (DLMF 15.2.4).
Taking `a → -m` first and then `c → -m - ℓ` gives the terminating series even at a
pole of Gamma (DLMF 15.2.5).

## References

* N. M. Temme, *Special Functions*, §5.1, pp. 108–109.
* NIST Digital Library of Mathematical Functions, §15.2, equations 15.2.4 and 15.2.5.
* B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), treats the binomial sum in
  `DLMF/Hypergeometric/Basic/GaussSeries.lean` (`ordinaryHypergeometric_eq_sum_neg_nat`),
  analyticity in `c` in `DLMF/Hypergeometric/Continuation.lean`
  (`analyticOnNhd_gauss_neg_nat_param`),
  and the iterated limit in `DLMF/Hypergeometric/AnalyticProperties.lean`
  (`terminating_iterated_parameter_limit`).
-/

public section

open Filter Finset Topology

namespace Complex

variable (b : ℂ) {c z : ℂ}

/-- **DLMF 15.2.4** on the cut plane:
`F(-m, b; c; z) = ∑_{k ≤ m} (-1)ᵏ C(m, k) (b)ₖ / (c)ₖ zᵏ`, for `c` not a nonpositive integer. -/
theorem gaussHypergeometric_neg_natCast_eq_sum_choose (hc : ∀ k : ℕ, c ≠ -k) (m : ℕ)
    (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric (-m) b c z = ∑ k ∈ range (m + 1),
      (-1) ^ k * m.choose k * (ascPochhammer ℂ k).eval b / (ascPochhammer ℂ k).eval c * z ^ k := by
  simp only [gaussHypergeometric_neg_natCast_eq_ordinaryHypergeometric b m hc hz,
    TauCeti.ordinaryHypergeometric_neg_natCast_eq_sum_choose, smul_eq_mul]

/-- **The inner limit of DLMF 15.2.5**: `F(a, b; c; z) → ₂F₁(-m, b; c; z)` as `a → -m`, for `c` not
a nonpositive integer and `z` in the cut plane. -/
theorem tendsto_gaussHypergeometric_neg_natCast_left (hc : ∀ k : ℕ, c ≠ -k) (m : ℕ)
    (hz : 1 - z ∈ slitPlane) :
    Tendsto (fun a => gaussHypergeometric a b c z) (𝓝 (-m)) (𝓝 (₂F₁ (-m : ℂ) b c z)) := by
  rw [← gaussHypergeometric_neg_natCast_eq_ordinaryHypergeometric b m hc hz]
  simp only [gaussHypergeometric_def]
  exact ((differentiable_regularizedGaussHypergeometric z differentiable_fun_id
    (differentiable_const b)
    (differentiable_const c)).continuous.const_mul _).tendsto _

/-- **The outer limit of DLMF 15.2.5**: `F(-m, b; c; z) → ₂F₁(-m, b; -m - ℓ; z)` as `c → -m - ℓ`,
for `z` in the cut plane. -/
theorem tendsto_gaussHypergeometric_neg_natCast_neg_natCast (m l : ℕ)
    (hz : 1 - z ∈ slitPlane) :
    Tendsto (fun c => gaussHypergeometric (-m) b c z) (𝓝[≠] (-m - l))
      (𝓝 (₂F₁ (-m : ℂ) b (-m - l) z)) := by
  have hl : -(m : ℂ) - l = -((m + l : ℕ) : ℂ) := by push_cast; ring
  rw [hl]
  refine ((TauCeti.continuousAt_ordinaryHypergeometric_neg_natCast b m (fun k hk h => ?_) z).tendsto
    |>.mono_left nhdsWithin_le_nhds).congr' ?_
  · rw [neg_inj, Nat.cast_inj] at h
    omega
  · filter_upwards [eventually_Gamma_ne_zero_nhdsNE (-↑(m + l))] with c hc
    exact (gaussHypergeometric_neg_natCast_eq_ordinaryHypergeometric b m
      (fun k hk => hc (by rw [hk, Gamma_neg_nat_eq_zero])) hz).symm

end Complex
