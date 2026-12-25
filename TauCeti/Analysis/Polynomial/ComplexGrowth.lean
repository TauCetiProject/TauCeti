/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, OpenAI Codex
-/
module

public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Polynomial.Basic

/-!
# Real-part growth of a complex polynomial on large circles

A nonconstant complex polynomial attains a real part at least half the modulus of its leading
monomial on every sufficiently large circle. The radius is prescribed. This quantitative
obstruction is used in finite-order Hadamard factorization.

A complex polynomial `P` whose real part satisfies the ridge inequality `Re P(z) ≤ Re P(Re z)`
for all large `z` has degree at most two. For moment-generating functions of the form `exp ∘ P`
this is the obstruction behind Marcinkiewicz's theorem.

## Main results

* `Complex.exists_norm_eq_one_mul_pow_eq_norm`: every `c` has a unit `w` with `c wⁿ = ‖c‖`.
* `Polynomial.exists_norm_eq_re_eval_ge`: the lower bound for the real part on large circles.
* `Polynomial.natDegree_le_two_of_eventually_re_eval_le`: the ridge inequality bounds the degree.

## References

The proof of `Polynomial.exists_norm_eq_re_eval_ge` is adapted from Matteo Cipollina's
`ExpPoly/Growth.lean` in
[PrimeNumberTheoremAnd](https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/e1ed50ef52b80922d0cf26293cdc74b84039b5d6/PrimeNumberTheoremAnd/Mathlib/Analysis/Complex/ExpPoly/Growth.lean).

The proof of `Polynomial.natDegree_le_two_of_eventually_re_eval_le` follows step 2 of the proof of
Theorem 2.5.3 in W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture
Notes in Statistics 100, Springer, 1995 (revised 2008).
-/

public section

open Filter
open scoped Topology

/-- Every complex number `c` is rotated onto the nonnegative real axis by the `n`-th power of a
unit, for `n ≠ 0`: `c wⁿ = ‖c‖`. -/
theorem Complex.exists_norm_eq_one_mul_pow_eq_norm (c : ℂ) {n : ℕ} (hn : n ≠ 0) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ c * w ^ n = ‖c‖ := by
  obtain ⟨u, hu, huc⟩ := Complex.exists_norm_eq_mul_self c
  have hw : (u ^ (n⁻¹ : ℂ)) ^ n = u := Complex.cpow_nat_inv_pow u hn
  refine ⟨u ^ (n⁻¹ : ℂ), ?_, by rw [hw, huc, mul_comm]⟩
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) hn, ← norm_pow, hw, hu]

namespace Polynomial

/-- On every sufficiently large circle, the real part of a nonconstant complex polynomial
is at least half the modulus of its leading monomial at some point of that circle. -/
theorem exists_norm_eq_re_eval_ge (P : Polynomial ℂ) (hn : 0 < P.natDegree) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ R : ℝ, R0 ≤ R → ∃ z : ℂ, ‖z‖ = R ∧
      (‖P.leadingCoeff‖ / 2) * R ^ P.natDegree ≤ (P.eval z).re := by
  obtain ⟨w, hw_norm, hleadw⟩ :=
    Complex.exists_norm_eq_one_mul_pow_eq_norm P.leadingCoeff hn.ne'
  obtain ⟨B, _, hB⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp
    ((isEquivalent_cobounded_leading_monomial (P := P)).isLittleO.bound
      (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), fun R hR ↦ ?_⟩
  have hR0 : 0 ≤ R := zero_le_one.trans ((le_max_right _ _).trans hR)
  let z : ℂ := (R : ℂ) * w
  have hz : ‖z‖ = R := by simp [z, hw_norm, abs_of_nonneg hR0]
  have hlead : P.leadingCoeff * z ^ P.natDegree =
      ((‖P.leadingCoeff‖ * R ^ P.natDegree : ℝ) : ℂ) := by
    calc
      _ = (R : ℂ) ^ P.natDegree * (P.leadingCoeff * w ^ P.natDegree) := by
        simp only [z, mul_pow]; ring
      _ = _ := by rw [hleadw]; push_cast; ring
  have hzB : B ≤ ‖z‖ := by rw [hz]; exact (le_max_left _ _).trans hR
  have herror : ‖P.eval z - P.leadingCoeff * z ^ P.natDegree‖ ≤
      (1 / 2 : ℝ) * ‖P.leadingCoeff * z ^ P.natDegree‖ := by
    simpa only [Set.mem_ofPred_eq, Pi.sub_apply] using hB hzB
  have hreal := neg_le_of_abs_le (Complex.abs_re_le_norm
    (P.eval z - P.leadingCoeff * z ^ P.natDegree))
  rw [hlead] at herror hreal
  simp only [Complex.sub_re, Complex.ofReal_re] at hreal
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _))] at herror
  exact ⟨z, hz, by nlinarith⟩

/-- **The ridge inequality bounds the degree.** If the real part of a complex polynomial `P`
satisfies `Re P(z) ≤ Re P(Re z)` for all `z` of large modulus, then `P` has degree at most two.
The bound is attained by `X ^ 2`. -/
theorem natDegree_le_two_of_eventually_re_eval_le {P : Polynomial ℂ}
    (h : ∀ᶠ z in Bornology.cobounded ℂ, (P.eval z).re ≤ (P.eval (z.re : ℂ)).re) :
    P.natDegree ≤ 2 := by
  by_contra! hm
  have hm0 : P.natDegree ≠ 0 := by omega
  have hc : 0 < ‖P.leadingCoeff‖ :=
    norm_pos_iff.2 (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hm))
  -- `t⁻ᵐ Re P(t w)` tends to `Re (c wᵐ)`, where `c Xᵐ` is the leading monomial of `P`.
  have hlim (w : ℂ) : Tendsto (fun t : ℝ ↦ (P.eval (t * w)).re / t ^ P.natDegree)
      atTop (𝓝 (P.leadingCoeff * w ^ P.natDegree).re) := by
    rcases eq_or_ne w 0 with rfl | hw
    · simpa [hm0] using tendsto_const_nhds.div_atTop (tendsto_pow_atTop (α := ℝ) hm0)
    refine ((Complex.continuous_re.tendsto _).comp
      ((P.tendsto_eval_div_pow_natDegree_cobounded.comp ((tendsto_mul_right_cobounded hw).comp
        (RCLike.tendsto_ofReal_atTop_cobounded ℂ))).mul_const (w ^ P.natDegree))).congr fun t ↦ ?_
    simp only [Function.comp_apply, mul_pow]
    rw [← div_div, div_mul_cancel₀ _ (pow_ne_zero _ hw), RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.div_ofReal_re]
  -- A unit `w` with `c wᵐ = ‖c‖` satisfies `‖c‖ ≤ Re (c (Re w)ᵐ) ≤ ‖c‖ |Re w|ᵐ`, so `w = ± 1`.
  have hsq (w : ℂ) (hw : ‖w‖ = 1) (hcw : P.leadingCoeff * w ^ P.natDegree = ‖P.leadingCoeff‖) :
      w ^ 2 = 1 := by
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by simp [hw])
    have hle : ‖P.leadingCoeff‖ ≤ ‖P.leadingCoeff‖ * |w.re| ^ P.natDegree := by
      have hlim_le := le_of_tendsto_of_tendsto (hlim w) (hlim w.re) (by
        filter_upwards [((tendsto_mul_right_cobounded hw0).comp
          (RCLike.tendsto_ofReal_atTop_cobounded ℂ)).eventually h, eventually_ge_atTop 0]
          with t ht ht0
        have : (P.eval ((t : ℂ) * w)).re ≤ (P.eval ((t : ℂ) * w.re)).re := by simpa using ht
        gcongr)
      rw [hcw, Complex.ofReal_re] at hlim_le
      simpa using hlim_le.trans (Complex.re_le_norm _)
    have hre : 1 ≤ |w.re| := by
      rw [← one_le_pow_iff_of_nonneg (abs_nonneg _) hm0]
      exact le_of_mul_le_mul_left (by simpa using hle) hc
    have habs : |w.re| = ‖w‖ := (Complex.abs_re_le_norm w).antisymm (hw ▸ hre)
    rw [← Complex.re_add_im w, Complex.abs_re_eq_norm.1 habs, Complex.ofReal_zero, zero_mul,
      add_zero, ← Complex.ofReal_pow, ← sq_abs, habs, hw, one_pow, Complex.ofReal_one]
  -- Multiplying such a `w` by a primitive `m`-th root of unity gives another one, so `m ∣ 2`.
  obtain ⟨w, hw, hcw⟩ := Complex.exists_norm_eq_one_mul_pow_eq_norm P.leadingCoeff hm0
  have hζ := Complex.isPrimitiveRoot_exp P.natDegree hm0
  have hζw := hsq (Complex.exp (2 * Real.pi * Complex.I / P.natDegree) * w)
    (by rw [norm_mul, hζ.norm'_eq_one hm0, hw, one_mul])
    (by rw [mul_pow, hζ.pow_eq_one, one_mul, hcw])
  rw [mul_pow, hsq w hw hcw, mul_one] at hζw
  exact hm.not_ge (Nat.le_of_dvd two_pos (hζ.dvd_of_pow_eq_one 2 hζw))

end Polynomial
