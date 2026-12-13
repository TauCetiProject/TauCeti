/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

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
* `TauCeti.norm_ascPochhammer_eval_le_pow`: `‖(x)ₖ‖ ≤ Mᵏ` when `‖x + j‖ ≤ M` for `j < k`.
* `Complex.tendsto_natCast_mul_sin_div_natCast`: `n sin (z / n) → z₀` as `n → ∞`, `z → z₀`.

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

/-- A rising factorial is bounded by the `k`th power of a bound for its factors: if
`‖x + j‖ ≤ M` for all `j < k`, then `‖(x)ₖ‖ ≤ Mᵏ`. -/
theorem norm_ascPochhammer_eval_le_pow {R : Type*} [SeminormedRing R] [NormOneClass R]
    {x : R} {M : ℝ} {k : ℕ} (h : ∀ j < k, ‖x + j‖ ≤ M) :
    ‖(ascPochhammer R k).eval x‖ ≤ M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := h k k.lt_succ_self
    rw [ascPochhammer_succ_eval, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (ih fun j hj => h j (hj.trans k.lt_succ_self)) hk
      (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hk) _))

/-- The middle factor `n^{-α} (α + i + 1)_{n-i} / ((n - i)! nⁱ)` of the terms of the
Mehler–Heine sum. -/
private noncomputable def mhCoeff (α : ℝ) (n i : ℕ) : ℂ :=
  (n : ℂ) ^ (-(α : ℂ)) * (ascPochhammer ℂ (n - i)).eval ((α : ℂ) + i + 1) /
    ((n - i)! * (n : ℂ) ^ i)

/-- `((n - i) / n)^{α + i} → 1`, in the complex form used for `mhCoeff`. -/
private theorem tendsto_natCast_sub_cpow_mul_cpow (α : ℝ) (i : ℕ) :
    Tendsto (fun n : ℕ => ((n - i : ℕ) : ℂ) ^ ((α : ℂ) + i) * (n : ℂ) ^ (-(α : ℂ)) /
      (n : ℂ) ^ i) atTop (𝓝 1) := by
  have hq : Tendsto (fun n : ℕ => ((n - i : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)).const_sub (1 : ℝ)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop i, eventually_ne_atTop 0] with n hi hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [Nat.cast_sub hi]
    field_simp
  have hr := (hq.rpow_const (p := α + i) (Or.inl one_ne_zero)).ofReal
  rw [Real.one_rpow, Complex.ofReal_one] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hi
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have hm : (0 : ℝ) ≤ ((n - i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hα : ((α + i : ℝ) : ℂ) = (α : ℂ) + i := by push_cast; ring
  -- `((n - i) / n)^{α + i} = (n - i)^{α + i} / (n^α nⁱ)`
  have e₁ : ((((n - i : ℕ) : ℝ) / n) ^ (α + i) : ℝ) =
      ((n - i : ℕ) : ℂ) ^ ((α : ℂ) + i) / (n : ℂ) ^ ((α : ℂ) + i) := by
    rw [Real.div_rpow hm hn.le, Complex.ofReal_div, Complex.ofReal_cpow hm,
      Complex.ofReal_cpow hn.le, hα]
    norm_cast
  have e₂ : (n : ℂ) ^ ((α : ℂ) + i) = (n : ℂ) ^ (α : ℂ) * (n : ℂ) ^ i := by
    rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (by omega)), Complex.cpow_natCast]
  rw [e₁, e₂, Complex.cpow_neg]
  field_simp

/-- For each `i`, the middle factor tends to `1 / Γ(α + i + 1)`, by Euler's limit formula. -/
private theorem tendsto_mhCoeff (α : ℝ) (i : ℕ) :
    Tendsto (fun n => mhCoeff α n i) atTop (𝓝 (Complex.Gamma ((α : ℂ) + i + 1))⁻¹) := by
  have h := ((Complex.tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial
    ((α : ℂ) + i + 1)).comp (tendsto_sub_atTop_nat i)).mul
    (tendsto_natCast_sub_cpow_mul_cpow α i)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hi
  have hm : ((n - i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hc : ((n - i : ℕ) : ℂ) ^ ((α : ℂ) + i) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hm)
  simp only [Function.comp_apply, mhCoeff, add_sub_cancel_right]
  field_simp

/-- The middle factor decreases in `i` by the ratio `(n - i) / (n (α + i + 1))`. -/
private theorem add_mul_mhCoeff_succ (α : ℝ) {n i : ℕ} (hi : i < n) :
    ((α : ℂ) + i + 1) * mhCoeff α n (i + 1) = ((n - i : ℕ) / n : ℂ) * mhCoeff α n i := by
  obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
  have hk' : n - (i + 1) = k := by omega
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [mhCoeff, hk, hk', ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add,
    eval_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  rw [show (α : ℂ) + ((i : ℂ) + 1) + 1 = (α : ℂ) + i + 1 + 1 by ring]

/-- The middle factor is bounded uniformly in `i ≤ n`, for all large `n`. -/
private theorem exists_eventually_norm_mhCoeff_le (α : ℝ) :
    ∃ B, ∀ᶠ n in atTop, ∀ i ≤ n, ‖mhCoeff α n i‖ ≤ B := by
  set i₀ := ⌈|α|⌉₊
  let b : ℕ → ℝ := fun i => ‖(Complex.Gamma ((α : ℂ) + i + 1))⁻¹‖ + 1
  have hb : ∀ᶠ n in atTop, ∀ i ∈ range (i₀ + 1), ‖mhCoeff α n i‖ ≤ b i :=
    (range (i₀ + 1)).eventually_all.2 fun i _ =>
      (tendsto_mhCoeff α i).norm.eventually (eventually_le_nhds (lt_add_one _))
  refine ⟨∑ i ∈ range (i₀ + 1), b i, ?_⟩
  filter_upwards [hb] with n hn
  have hle : ∀ i ∈ range (i₀ + 1), ‖mhCoeff α n i‖ ≤ ∑ i ∈ range (i₀ + 1), b i := fun i hi =>
    (hn i hi).trans (single_le_sum (fun j _ => by positivity) hi)
  -- above `i₀` the factor `α + i + 1` is at least `1`, so the bound propagates upwards
  have hstep : ∀ k, i₀ + k ≤ n → ‖mhCoeff α n (i₀ + k)‖ ≤ ‖mhCoeff α n i₀‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hrec := congrArg norm (add_mul_mhCoeff_succ α (n := n) (i := i₀ + k) (by omega))
      have hα : (1 : ℝ) ≤ ‖(α : ℂ) + ((i₀ + k : ℕ) : ℂ) + 1‖ := by
        have : (α : ℂ) + ((i₀ + k : ℕ) : ℂ) + 1 = ((α + (i₀ + k : ℕ) + 1 : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |α| ≤ i₀ := Nat.le_ceil _
        have h2 : (i₀ : ℝ) ≤ (i₀ + k : ℕ) := by exact_mod_cast Nat.le_add_right i₀ k
        rw [abs_of_nonneg (by linarith [neg_abs_le α])]
        linarith [neg_abs_le α]
      have hq : ‖((n - (i₀ + k) : ℕ) / n : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
        exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg _)
      rw [norm_mul, norm_mul] at hrec
      calc ‖mhCoeff α n (i₀ + (k + 1))‖
          ≤ ‖(α : ℂ) + ((i₀ + k : ℕ) : ℂ) + 1‖ * ‖mhCoeff α n (i₀ + k + 1)‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hα
        _ ≤ ‖mhCoeff α n (i₀ + k)‖ := by
            rw [hrec]; exact mul_le_of_le_one_left (norm_nonneg _) hq
        _ ≤ ‖mhCoeff α n i₀‖ := ih (by omega)
  intro i hi
  by_cases hi₀ : i ≤ i₀
  · exact hle i (mem_range.2 (by omega))
  · obtain ⟨k, rfl⟩ : ∃ k, i = i₀ + k := ⟨i - i₀, by omega⟩
    exact (hstep k hi).trans (hle i₀ (mem_range.2 (by omega)))

end TauCeti

namespace Complex

/-- `n sin (z / n) → z₀` as `n → ∞` and `z → z₀`, jointly. -/
theorem tendsto_natCast_mul_sin_div_natCast (z₀ : ℂ) :
    Tendsto (fun p : ℕ × ℂ => (p.1 : ℂ) * sin (p.2 / p.1)) (atTop ×ˢ 𝓝 z₀) (𝓝 z₀) := by
  have hw : Tendsto (fun p : ℕ × ℂ => p.2 / p.1) (atTop ×ˢ 𝓝 z₀) (𝓝 0) := by
    have h := (tendsto_snd (f := atTop (α := ℕ)) (g := 𝓝 z₀)).mul
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).comp tendsto_fst)
    rw [mul_zero] at h
    exact h.congr fun p => mul_one_div _ _
  -- `sin w = w · dslope sin 0 w`, and `dslope sin 0` is continuous at `0` with value `cos 0 = 1`
  have hd : ContinuousAt (dslope sin 0) 0 := continuousAt_dslope_same.2 (differentiable_sin 0)
  have h := (tendsto_snd (f := atTop (α := ℕ)) (g := 𝓝 z₀)).mul (hd.tendsto.comp hw)
  rw [Function.comp_def, dslope_same, deriv_sin, cos_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_ne_atTop 0)] with p hp
  have hp' : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have hs := sub_smul_dslope sin 0 (p.2 / p.1)
  rw [sub_zero, sin_zero, sub_zero, smul_eq_mul] at hs
  rw [← hs]
  field_simp

end Complex

namespace TauCeti

/-- `n sin (z / 2n)` is eventually bounded by `‖z₀‖ / 2 + 1` as `n → ∞` and `z → z₀`. -/
private theorem eventually_norm_natCast_mul_sin_le (z₀ : ℂ) :
    ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z₀, ‖(p.1 : ℂ) * Complex.sin (p.2 / 2 / p.1)‖ ≤ ‖z₀‖ / 2 + 1 :=
  ((Complex.tendsto_natCast_mul_sin_div_natCast (z₀ / 2)).comp
    (tendsto_fst.prodMk (tendsto_snd.div_const 2))).norm.eventually
    (eventually_le_nhds (by rw [norm_div, Complex.norm_ofNat]; exact lt_add_one _))

/-- The `i`th term of the Mehler–Heine sum for `n^{-α} Pₙ^{(α,β)}(cos (z / n))`, zero for
`i > n`. -/
private noncomputable def mhTerm (α β : ℝ) (n : ℕ) (z : ℂ) (i : ℕ) : ℂ :=
  if i ≤ n then
    (ascPochhammer ℂ i).eval ((β : ℂ) + (n - i : ℕ) + 1) / (n : ℂ) ^ i * mhCoeff α n i *
      ((-((n : ℂ) * Complex.sin (z / 2 / n)) ^ 2) ^ i / i !) *
      (1 - Complex.sin (z / 2 / n) ^ 2) ^ (n - i)
  else 0

/-- The expansion of `n^{-α} Pₙ^{(α,β)}(cos (z / n))` as the finite Mehler–Heine sum. -/
private theorem natCast_cpow_mul_eval_jacobi_cos_eq_sum (α β : ℝ) (n : ℕ) (z : ℂ) :
    (n : ℂ) ^ (-(α : ℂ)) * (jacobi (α : ℂ) (β : ℂ) n).eval (Complex.cos (z / n)) =
      ∑ i ∈ range (n + 1), mhTerm α β n z i := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mhTerm, mhCoeff]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hc : Complex.cos (z / n) = 1 + 2 * -Complex.sin (z / 2 / n) ^ 2 := by
    have h2 : z / n = 2 * (z / 2 / n) := by field_simp
    rw [h2, Complex.cos_two_mul, Complex.cos_sq']
    ring
  rw [hc, eval_one_add_two_mul_jacobi, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  simp only [mhTerm, hi', ↓reduceIte]
  rw [jacobiCoeff_def, mhCoeff, ← eval_eq_smeval, ← eval_eq_smeval, Rat.smul_def]
  push_cast
  field_simp
  ring

/-- `(1 - sin² (z / 2n))^m` is within `S² e^{S²} / n` of `1` for `m ≤ n`, when
`‖n sin (z / 2n)‖ ≤ S`. -/
private theorem norm_one_sub_sin_sq_pow_sub_one_le {n m : ℕ} (hm : m ≤ n) {z : ℂ}
    {S : ℝ} (hS : ‖(n : ℂ) * Complex.sin (z / 2 / n)‖ ≤ S) :
    ‖(1 - Complex.sin (z / 2 / n) ^ 2) ^ m - 1‖ ≤ S ^ 2 / n * Real.exp (S ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.le_zero.1 hm]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s := Complex.sin (z / 2 / n)
  have hs : ‖s‖ ≤ S / n := by
    rw [norm_mul, Complex.norm_natCast] at hS
    rw [le_div_iff₀ hn', mul_comm]
    exact hS
  have hms : (m : ℝ) * ‖-s ^ 2‖ ≤ S ^ 2 / n := by
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    rw [norm_neg, norm_pow]
    calc (m : ℝ) * ‖s‖ ^ 2 ≤ n * (S / n) ^ 2 := by gcongr
      _ = S ^ 2 / n := by field_simp
  have hSn : S ^ 2 / n ≤ S ^ 2 := div_le_self (by positivity) (by exact_mod_cast hn')
  calc ‖(1 - s ^ 2) ^ m - 1‖ = ‖(1 + -s ^ 2) ^ m - 1‖ := by rw [← sub_eq_add_neg]
    _ ≤ m * ‖-s ^ 2‖ * Real.exp (m * ‖-s ^ 2‖) := norm_one_add_pow_sub_one_le_mul_exp _ _
    _ ≤ S ^ 2 / n * Real.exp (S ^ 2) := by
      gcongr
      exact hms.trans hSn

/-- The first factor of the Mehler–Heine terms is bounded by `(‖β‖ + 1)ⁱ`. -/
private theorem norm_ascPochhammer_eval_div_pow_le (β : ℝ) {n i : ℕ} (hi : i ≤ n) :
    ‖(ascPochhammer ℂ i).eval ((β : ℂ) + (n - i : ℕ) + 1) / (n : ℂ) ^ i‖ ≤ (‖β‖ + 1) ^ i := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.le_zero.1 hi]
  have h := norm_ascPochhammer_eval_le_pow (x := (β : ℂ) + (n - i : ℕ) + 1)
    (M := (‖β‖ + 1) * n) (k := i) fun j hj => by
      have hj' : ((n - i : ℕ) : ℝ) + 1 + j ≤ n := by
        rw [Nat.cast_sub hi]; have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hj
        linarith
      calc ‖(β : ℂ) + (n - i : ℕ) + 1 + j‖ ≤ ‖(β : ℂ)‖ + (((n - i : ℕ) : ℝ) + 1 + j) := by
            have : (β : ℂ) + (n - i : ℕ) + 1 + j = β + (((n - i : ℕ) + 1 + j : ℝ) : ℂ) := by
              push_cast; ring
            rw [this]
            refine (norm_add_le _ _).trans_eq ?_
            rw [Complex.norm_of_nonneg (r := ((n - i : ℕ) : ℝ) + 1 + j) (by positivity)]
        _ ≤ (‖β‖ + 1) * n := by
            rw [Complex.norm_real]
            have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
            nlinarith [norm_nonneg β]
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity), ← mul_pow]
  exact h

/-- The first factor `(β + n - i + 1)ᵢ / nⁱ` of the Mehler–Heine terms tends to `1`. -/
private theorem tendsto_ascPochhammer_eval_natCast_sub_div_pow (β : ℝ) (i : ℕ) :
    Tendsto (fun n : ℕ => (ascPochhammer ℂ i).eval ((β : ℂ) + (n - i : ℕ) + 1) / (n : ℂ) ^ i)
      atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ∏ j ∈ range i, (1 + ((β : ℂ) - i + 1 + j) / n)) atTop
      (𝓝 1) := by
    simpa using tendsto_finsetProd (range i) fun j _ =>
      (tendsto_const_div_atTop_nhds_zero_nat ((β : ℂ) - i + 1 + j)).const_add 1
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop i, eventually_ne_atTop 0] with n hi hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  -- `(x)ᵢ / nⁱ = ∏_{j < i} (x + j) / n`
  rw [ascPochhammer_eval_eq_prod_range, show (n : ℂ) ^ i = ∏ _j ∈ range i, (n : ℂ) by simp,
    ← prod_div_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [Nat.cast_sub hi]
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
  have hvS := eventually_norm_natCast_mul_sin_le z₀
  have hfst : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z₀, i + 1 ≤ p.1 :=
    tendsto_fst.eventually (eventually_ge_atTop (i + 1))
  have hA := (tendsto_ascPochhammer_eval_natCast_sub_div_pow β i).comp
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
    exact norm_one_sub_sin_sq_pow_sub_one_le (Nat.sub_le _ _) hp
  have h := ((hA.mul ((tendsto_mhCoeff α i).comp tendsto_fst)).mul
    (((hv.pow 2).neg.pow i).div_const (i ! : ℂ))).mul hW
  rw [Complex.regularizedHGFunCoeff_zero_singleton]
  convert h.congr' ?_ using 2
  · rw [one_mul, mul_one, add_right_comm, mul_inv, div_eq_mul_inv]
    ring
  · filter_upwards [hfst] with p hp
    simp only [mhTerm, (by omega : i ≤ p.1), ↓reduceIte, Function.comp_apply]

/-- The Mehler–Heine terms are dominated by `K Dⁱ / i!` for large `n` and `z` near `z₀`. -/
private theorem exists_eventually_norm_mhTerm_le (α β : ℝ) (z₀ : ℂ) :
    ∃ K D : ℝ, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z₀, ∀ i,
      ‖mhTerm α β p.1 p.2 i‖ ≤ K * (D ^ i / i !) := by
  obtain ⟨B, hB⟩ := exists_eventually_norm_mhCoeff_le α
  set S := ‖z₀‖ / 2 + 1
  set E := 1 + S ^ 2 * Real.exp (S ^ 2)
  refine ⟨max B 0 * E, (‖β‖ + 1) * S ^ 2, ?_⟩
  have hvS := eventually_norm_natCast_mul_sin_le z₀
  filter_upwards [hvS, tendsto_fst.eventually hB, tendsto_fst.eventually (eventually_ne_atTop 0)]
    with p hp hBp hn i
  by_cases hi : i ≤ p.1
  · simp only [mhTerm, hi, ↓reduceIte]
    rw [norm_mul, norm_mul, norm_mul]
    have hW : ‖(1 - Complex.sin (p.2 / 2 / p.1) ^ 2) ^ (p.1 - i)‖ ≤ E := by
      have h := norm_one_sub_sin_sq_pow_sub_one_le (Nat.sub_le p.1 i) hp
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
          · exact norm_ascPochhammer_eval_div_pow_le β hi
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
