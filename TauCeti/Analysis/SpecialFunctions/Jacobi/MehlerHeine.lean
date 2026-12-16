/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic
import TauCeti.Analysis.SpecialFunctions.MehlerHeineCoeff
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Limits

/-!
# The Mehler–Heine limit of the Jacobi polynomials

For real `α` and `β`, the Jacobi polynomials `Pₙ^{(α,β)}` near the endpoint `1` satisfy

`n^{-α} Pₙ^{(α,β)}(cos (z / n)) → ₀𝐅₁(; α + 1; -z² / 4)`

locally uniformly on `ℂ`, where `₀𝐅₁` is Mathlib's regularized hypergeometric function
`Complex.regularizedHGFun 0 {α + 1}`. Where `J_α` is defined, this limit is the classical
`(z / 2)^{-α} J_α(z)`; that identification is not part of this file. The regularized function
needs no case split at the negative integers `α`, where `1 / Γ(α + k + 1)` vanishes for
`k < -α`.

The proof follows Andrews–Askey–Roy and Ismail. With `s = sin (z / 2n)`, the expansion of
`Pₙ^{(α,β)}` about `1` (`Polynomial.eval_one_add_two_mul_jacobi`) writes
`n^{-α} Pₙ^{(α,β)}(cos (z / n))` as a finite sum over `i ≤ n` of

`((β + n - i + 1)ᵢ / nⁱ) · (n^{-α} (α + i + 1)_{n-i} / ((n - i)! nⁱ)) · (-(n s)²)ⁱ / i! ·
  (1 - s²)^{n-i}`.

As `n → ∞` and `z → z₀`, the four factors tend to `1`, `1 / Γ(α + i + 1)` (Euler's limit
formula), `(-(z₀ / 2)²)ⁱ / i!` and `1`. The second factor is bounded uniformly in `i ≤ n`, since
it decreases in `i` once `α + i + 1 ≥ 1`, so all terms are dominated by `C Dⁱ / i!`, and Tannery's
theorem gives the limit jointly in `n` and `z`, which is locally uniform convergence.

## Main results

* `TauCeti.tendstoLocallyUniformly_jacobi_mehlerHeine`: the Mehler–Heine limit for real `α, β`.

## References

* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 4.11.6, p. 220.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 4.8.3, (4.8.7), pp. 116–117.
* DLMF, *NIST Digital Library of Mathematical Functions*, 18.11.5.
* B. Braams, [lean-DLMF](https://github.com/bjbraams/lean-DLMF),
  `DLMF/OrthogonalPolynomials/PolynomialContinuation.lean`, declaration
  `jacobiExtended_mehler_heine_uniform_cos`, proves the statement for lean-DLMF's Jacobi
  polynomial through its Gauss series; the proof here uses the expansion of
  `Polynomial.jacobi` about `1` instead.
-/

public section

open Filter Finset Polynomial Topology
open scoped Nat

namespace TauCeti

/-- The `i`th term of the Mehler–Heine sum for `n^{-α} Pₙ^{(α,β)}(cos (z / n))`, zero for
`i > n`. -/
private noncomputable def mhTerm (α β : ℝ) (n : ℕ) (z : ℂ) (i : ℕ) : ℂ :=
  if i ≤ n then
    (ascPochhammer ℂ i).eval ((β : ℂ) + (n - i : ℕ) + 1) / (n : ℂ) ^ i * mehlerHeineCoeff α n i *
      ((-((n : ℂ) * Complex.sin (z / 2 / n)) ^ 2) ^ i / i !) *
      (1 - Complex.sin (z / 2 / n) ^ 2) ^ (n - i)
  else 0

/-- The expansion of `n^{-α} Pₙ^{(α,β)}(cos (z / n))` as the finite Mehler–Heine sum. -/
private theorem natCast_cpow_mul_eval_jacobi_cos_eq_sum (α β : ℝ) (n : ℕ) (z : ℂ) :
    (n : ℂ) ^ (-(α : ℂ)) * (jacobi (α : ℂ) (β : ℂ) n).eval (Complex.cos (z / n)) =
      ∑ i ∈ range (n + 1), mhTerm α β n z i := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mhTerm, mehlerHeineCoeff_def]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hc : Complex.cos (z / n) = 1 + 2 * -Complex.sin (z / 2 / n) ^ 2 := by
    have h2 : z / n = 2 * (z / 2 / n) := by field_simp
    rw [h2, Complex.cos_two_mul, Complex.cos_sq']
    ring
  rw [hc, eval_one_add_two_mul_jacobi, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  simp only [mhTerm, hi', ↓reduceIte]
  rw [jacobiCoeff_def, mehlerHeineCoeff_def, ← eval_eq_smeval, ← eval_eq_smeval, Rat.smul_def]
  push_cast
  field_simp
  ring

/-- Each Mehler–Heine term tends to the corresponding term of `₀𝐅₁(; α + 1; -z₀² / 4)` as
`n → ∞` and `z → z₀`. -/
private theorem tendsto_mhTerm (α β : ℝ) (z₀ : ℂ) (i : ℕ) :
    Tendsto (fun p : ℕ × ℂ => mhTerm α β p.1 p.2 i) (atTop ×ˢ 𝓝 z₀)
      (𝓝 (Complex.regularizedHGFunCoeff 0 {(α : ℂ) + 1} i * (-(z₀ / 2) ^ 2) ^ i)) := by
  have hv := (Complex.tendsto_natCast_mul_sin_div_natCast (z₀ / 2)).comp
    (tendsto_fst.prodMk (tendsto_snd.div_const 2))
  set S := ‖z₀‖ / 2 + 1
  have hvS := Complex.eventually_norm_natCast_mul_sin_le z₀
  have hfst : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z₀, i + 1 ≤ p.1 :=
    tendsto_fst.eventually (eventually_ge_atTop (i + 1))
  have hA := (tendsto_ascPochhammer_eval_natCast_sub_div_pow (β : ℂ) i).comp
    (tendsto_fst (f := atTop (α := ℕ)) (g := 𝓝 z₀))
  have hW : Tendsto (fun p : ℕ × ℂ => (1 - Complex.sin (p.2 / 2 / p.1) ^ 2) ^ (p.1 - i))
      (atTop ×ˢ 𝓝 z₀) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := ((tendsto_const_div_atTop_nhds_zero_nat (S ^ 2)).comp
      (tendsto_fst (f := atTop (α := ℕ)) (g := 𝓝 z₀))).mul_const
      (Real.exp (S ^ 2))
    rw [zero_mul] at h0
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [hvS] with p hp
    exact norm_one_sub_sq_pow_sub_one_le (Nat.sub_le _ _) hp
  have h := ((hA.mul ((tendsto_mehlerHeineCoeff α i).comp tendsto_fst)).mul
    (((hv.pow 2).neg.pow i).div_const (i ! : ℂ))).mul hW
  rw [Complex.regularizedHGFunCoeff_zero_singleton]
  convert h.congr' ?_ using 2
  · rw [one_mul, mul_one]
    ring_nf
  · filter_upwards [hfst] with p hp
    simp only [mhTerm, (by omega : i ≤ p.1), ↓reduceIte, Function.comp_apply]

/-- The Mehler–Heine terms are dominated by `K Dⁱ / i!` for large `n` and `z` near `z₀`. -/
private theorem exists_eventually_norm_mhTerm_le (α β : ℝ) (z₀ : ℂ) :
    ∃ K D : ℝ, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z₀, ∀ i,
      ‖mhTerm α β p.1 p.2 i‖ ≤ K * (D ^ i / i !) := by
  obtain ⟨B, hB⟩ := exists_eventually_norm_mehlerHeineCoeff_le α
  set S := ‖z₀‖ / 2 + 1
  set E := 1 + S ^ 2 * Real.exp (S ^ 2)
  refine ⟨max B 0 * E, (‖β‖ + 1) * S ^ 2, ?_⟩
  have hvS := Complex.eventually_norm_natCast_mul_sin_le z₀
  filter_upwards [hvS, tendsto_fst.eventually hB, tendsto_fst.eventually (eventually_ne_atTop 0)]
    with p hp hBp hn i
  by_cases hi : i ≤ p.1
  · simp only [mhTerm, hi, ↓reduceIte]
    rw [norm_mul, norm_mul, norm_mul]
    have hW : ‖(1 - Complex.sin (p.2 / 2 / p.1) ^ 2) ^ (p.1 - i)‖ ≤ E := by
      have h := norm_one_sub_sq_pow_sub_one_le (Nat.sub_le p.1 i) hp
      have hSn : S ^ 2 / p.1 ≤ S ^ 2 :=
        div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
      have := norm_le_norm_sub_add ((1 - Complex.sin (p.2 / 2 / p.1) ^ 2) ^ (p.1 - i)) 1
      rw [norm_one] at this
      simp only [E]
      nlinarith [Real.exp_pos (S ^ 2)]
    have hV : ‖(-((p.1 : ℂ) * Complex.sin (p.2 / 2 / p.1)) ^ 2) ^ i / (i ! : ℂ)‖ ≤
        (S ^ 2) ^ i / i ! := by
      rw [norm_div, norm_pow, norm_neg, norm_pow, Complex.norm_natCast]
      gcongr
    calc _ ≤ (‖β‖ + 1) ^ i * max B 0 * ((S ^ 2) ^ i / i !) * E := by
          gcongr
          · simpa only [Complex.norm_real] using norm_ascPochhammer_eval_div_pow_le (β : ℂ) hi
          · exact (hBp i hi).trans (le_max_left _ _)
      _ = max B 0 * E * (((‖β‖ + 1) * S ^ 2) ^ i / i !) := by rw [mul_pow]; ring
  · simp only [mhTerm, hi, ↓reduceIte, norm_zero]
    positivity

/-- The Mehler–Heine limit jointly in the degree and the argument. -/
private theorem tendsto_natCast_cpow_mul_eval_jacobi_cos (α β : ℝ) (z₀ : ℂ) :
    Tendsto (fun p : ℕ × ℂ => (p.1 : ℂ) ^ (-(α : ℂ)) *
        (jacobi (α : ℂ) (β : ℂ) p.1).eval (Complex.cos (p.2 / p.1))) (atTop ×ˢ 𝓝 z₀)
      (𝓝 (Complex.regularizedHGFun 0 {(α : ℂ) + 1} (-(z₀ / 2) ^ 2))) := by
  obtain ⟨K, D, hb⟩ := exists_eventually_norm_mhTerm_le α β z₀
  have h := tendsto_tsum_of_dominated_convergence
    ((Real.summable_pow_div_factorial D).mul_left K) (tendsto_mhTerm α β z₀) hb
  rw [← Complex.regularizedHGFun_eq_tsum] at h
  refine h.congr fun p => ?_
  rw [natCast_cpow_mul_eval_jacobi_cos_eq_sum α β p.1]
  exact tsum_eq_sum fun i hi => by
    simp only [mhTerm, (by simpa [Nat.lt_succ_iff] using hi : ¬i ≤ p.1), ↓reduceIte]

/-- **The Mehler–Heine limit for Jacobi polynomials.** For real `α` and `β`,
`n^{-α} Pₙ^{(α,β)}(cos (z / n)) → ₀𝐅₁(; α + 1; -z² / 4)` locally uniformly on `ℂ`, with the
regularized hypergeometric function `Complex.regularizedHGFun 0 {α + 1}`. -/
theorem tendstoLocallyUniformly_jacobi_mehlerHeine (α β : ℝ) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) =>
        (n : ℂ) ^ (-(α : ℂ)) * (jacobi (α : ℂ) (β : ℂ) n).eval (Complex.cos (z / n)))
      (fun z => Complex.regularizedHGFun 0 {(α : ℂ) + 1} (-(z / 2) ^ 2)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z₀
  have hf : Continuous fun z : ℂ => Complex.regularizedHGFun 0 {(α : ℂ) + 1} (-(z / 2) ^ 2) :=
    Complex.analyticOnNhd_regularizedHGFun_zero.continuousOn.comp_continuous (by fun_prop)
      fun _ => trivial
  exact ((hf.tendsto z₀).comp tendsto_snd |>.prodMk_nhds
    (tendsto_natCast_cpow_mul_eval_jacobi_cos α β z₀)).mono_right (nhds_le_uniformity _)

end TauCeti
