/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Two limiting conventions for terminating Gauss functions

At `a = -m` and `c = -m - ℓ` the factor `Γ(c)` in the ordinary principal branch has a pole.
There are two natural ways to assign a value there.

* Taking `a → -m` first leaves a polynomial of degree at most `m`. None of the denominators
  in this polynomial vanishes at `c = -m - ℓ`. Thus the iterated limit is Mathlib's terminating
  series (`Complex.tendsto_limUnder_gaussHypergeometric_neg_natCast`).
* Keeping `c = a - ℓ` instead, Euler's transformation gives a power of `1 - z` times a
  polynomial of degree at most `ℓ`
  (`Complex.tendsto_gaussHypergeometric_sub_natCast_lower_cpow_mul`).

For `ℓ = 0` the second convention gives the full binomial function, while the first gives
its Taylor polynomial. This distinction matters when cancelling equal parameters in a
hypergeometric identity.

## References

* NIST Digital Library of Mathematical Functions, 15.2.5, 15.2.6, 15.4.6 and 15.8.1.
* N. M. Temme, *Special Functions*, Remark 5.1, p. 109.
-/

public section

open Filter Topology

namespace Complex

/-- The inner limit in DLMF 15.2.5. Away from the lower parameter poles, taking the first
upper parameter to `-m` gives the terminating series on the entire cut plane. -/
theorem tendsto_gaussHypergeometric_neg_natCast (m : ℕ) (b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) (hz : 1 - z ∈ slitPlane) :
    Tendsto (fun a => gaussHypergeometric a b c z) (𝓝 (-(m : ℂ)))
      (𝓝 (₂F₁ (-(m : ℂ)) b c z)) := by
  rw [← gaussHypergeometric_neg_natCast_eq_ordinaryHypergeometric b m hc hz]
  simp only [gaussHypergeometric_def]
  refine Tendsto.const_mul _ ?_
  exact (analyticAt_regularizedGaussHypergeometric (x := (-(m : ℂ), b, c, z)) hz).continuousAt.comp
    (f := fun w : ℂ => (w, b, c, z)) (by fun_prop)

/-- The lower parameter limit of a terminating Gauss function. The other upper parameter
may vary with `c`, and `c₀` may be a pole of Gamma as long as `(c₀)ₘ ≠ 0`. -/
theorem tendsto_gaussHypergeometric_neg_natCast_lower {m : ℕ} {b : ℂ → ℂ} {b₀ c₀ z : ℂ}
    (hb : Tendsto b (𝓝[≠] c₀) (𝓝 b₀)) (hc : (ascPochhammer ℂ m).eval c₀ ≠ 0)
    (hz : 1 - z ∈ slitPlane) :
    Tendsto (fun c => gaussHypergeometric (-m) (b c) c z) (𝓝[≠] c₀)
      (𝓝 (₂F₁ (-(m : ℂ)) b₀ c₀ z)) := by
  refine Tendsto.congr' (f₁ := fun c => ₂F₁ (-(m : ℂ)) (b c) c z) ?_ ?_
  · filter_upwards [(Meromorphic.Gamma c₀).eventually_analyticAt] with c h
    exact (gaussHypergeometric_neg_natCast_eq_ordinaryHypergeometric _ m
      (fun k hk => not_differentiableAt_Gamma_neg_nat k (hk ▸ h.differentiableAt)) hz).symm
  simp only [TauCeti.ordinaryHypergeometric_neg_nat_eq_sum, smul_eq_mul]
  refine tendsto_finsetSum _ fun k hk => ?_
  have hk' := TauCeti.ascPochhammer_eval_ne_zero_of_le
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hc
  have hp := (ascPochhammer ℂ k).continuous
  have hnum := (hp.tendsto b₀).comp hb
  have hden := (hp.tendsto c₀).inv₀ hk'
  exact ((hnum.const_mul _).mul (hden.mono_left nhdsWithin_le_nhds)).mul_const _

/-- **DLMF 15.2.5**. Taking `a → -m` before `c → -m - ℓ` recovers the value of Mathlib's
terminating series, including when `ℓ = 0`. -/
theorem tendsto_limUnder_gaussHypergeometric_neg_natCast (m ℓ : ℕ) (b : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    Tendsto (fun c => limUnder (𝓝[≠] (-(m : ℂ))) fun a => gaussHypergeometric a b c z)
      (𝓝[≠] (-(m : ℂ) - ℓ)) (𝓝 (₂F₁ (-(m : ℂ)) b (-m - ℓ) z)) := by
  have hc : (ascPochhammer ℂ m).eval (-(m : ℂ) - ℓ) ≠ 0 := by
    rw [← neg_add', ← Nat.cast_add]
    exact TauCeti.ascPochhammer_eval_neg_natCast_ne_zero (Nat.le_add_right _ _)
  refine (tendsto_gaussHypergeometric_neg_natCast_lower
    (tendsto_const_nhds (x := b)) hc hz).congr fun c => ?_
  by_cases h : ∀ k : ℕ, c ≠ -k
  · rw [gaussHypergeometric_neg_natCast_eq_ordinaryHypergeometric b m h hz]
    exact ((tendsto_gaussHypergeometric_neg_natCast m b h hz).mono_left
      nhdsWithin_le_nhds).limUnder_eq.symm
  · push Not at h
    obtain ⟨k, rfl⟩ := h
    simp [tendsto_const_nhds.limUnder_eq]

/-- **DLMF 15.2.6** in closed form. Along `c = a - ℓ` the limiting polynomial after Euler's
transformation has degree at most `ℓ`, and the power of `1 - z` is independent of `a`. -/
theorem tendsto_gaussHypergeometric_sub_natCast_lower_cpow_mul (m ℓ : ℕ) (b : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    Tendsto (fun a : ℂ => gaussHypergeometric a b (a - ℓ) z) (𝓝[≠] (-(m : ℂ)))
      (𝓝 ((1 - z) ^ (-(ℓ : ℂ) - b) * ₂F₁ (-(ℓ : ℂ)) (-m - ℓ - b) (-m - ℓ) z)) := by
  have hc : (ascPochhammer ℂ ℓ).eval (-(m : ℂ) - ℓ) ≠ 0 := by
    rw [← neg_add', ← Nat.cast_add]
    exact TauCeti.ascPochhammer_eval_neg_natCast_ne_zero (Nat.le_add_left _ _)
  have ht : Tendsto (fun a : ℂ => a - ℓ) (𝓝[≠] (-(m : ℂ))) (𝓝[≠] (-m - ℓ)) :=
    Filter.map_subRight_nhdsNE.le
  have hb : Tendsto (fun c : ℂ => c - b) (𝓝[≠] (-m - ℓ)) (𝓝 (-m - ℓ - b)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const b)
  refine ((tendsto_gaussHypergeometric_neg_natCast_lower hb hc hz).comp ht
    |>.const_mul _).congr fun a => ?_
  simp only [Function.comp_apply, gaussHypergeometric_def]
  rw [regularizedGaussHypergeometric_euler a b, sub_sub_cancel_left]
  exact mul_left_comm _ _ _

/-! ### Equal upper and lower parameters -/

/-- The regularized binomial identity (DLMF 15.4.6) on the cut plane, including at
nonpositive integer values of the common parameter. -/
theorem regularizedGaussHypergeometric_eq_one_sub_cpow_neg_div_Gamma (a b : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b a z = (1 - z) ^ (-b) / Gamma a := by
  have h := regularizedGaussHypergeometric_neg_natCast_eq_regularizedGaussHGFun (a - b) a 0 hz
  simp only [Nat.cast_zero, neg_zero, regularizedGaussHGFun_zero_left] at h
  rw [regularizedGaussHypergeometric_euler, sub_self, zero_sub, h, div_eq_mul_inv]

/-- **DLMF 15.4.6**. Cancelling equal parameters gives the binomial function when
the common parameter is outside the poles of Gamma. -/
theorem gaussHypergeometric_eq_one_sub_cpow_neg {a : ℂ} (b : ℂ) {z : ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric a b a z = (1 - z) ^ (-b) := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_eq_one_sub_cpow_neg_div_Gamma a b hz,
    mul_div_cancel₀ _ (Gamma_ne_zero ha)]

/-- **DLMF 15.4.6 at a pole**, with the convention of 15.2.6. Varying the equal
parameters together retains the full binomial function. -/
theorem tendsto_gaussHypergeometric_self_left (m : ℕ) (b : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    Tendsto (fun a => gaussHypergeometric a b a z) (𝓝[≠] (-(m : ℂ))) (𝓝 ((1 - z) ^ (-b))) := by
  have h := tendsto_gaussHypergeometric_sub_natCast_lower_cpow_mul m 0 b hz
  rw [TauCeti.ordinaryHypergeometric_neg_nat_eq_sum] at h
  simpa using h

-- For m = 1, b = 2 and z = 1/2 the two conventions give 2 and 4 respectively.
example :
    Tendsto (fun c => limUnder (𝓝[≠] (-1 : ℂ)) fun a => gaussHypergeometric a 2 c (1 / 2))
      (𝓝[≠] (-1 : ℂ)) (𝓝 2) ∧
    Tendsto (fun a => gaussHypergeometric a 2 a (1 / 2)) (𝓝[≠] (-1 : ℂ)) (𝓝 4) := by
  have hz : (1 : ℂ) - 1 / 2 ∈ slitPlane := by
    left
    norm_num
  constructor
  · have h := tendsto_limUnder_gaussHypergeometric_neg_natCast 1 0 2 hz
    rw [Nat.cast_zero, sub_zero, TauCeti.ordinaryHypergeometric_neg_natCast_neg_natCast] at h
    norm_num [Finset.sum_range_succ, ascPochhammer_one] at h
    exact h
  · have h := tendsto_gaussHypergeometric_self_left 1 2 hz
    rw [cpow_neg, cpow_two] at h
    norm_num at h
    exact h

end Complex
