/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.DegreeOne
public import TauCeti.Analysis.Fourier.BooleanCube.Influence
public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Basic
public import TauCeti.Algebra.BigOperators.Finset.Powerset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Noise stability on the Boolean cube

The *noise stability* of a real function `f` on the cube `ι → ZMod 2` at a real parameter `ρ` is
the correlation `𝔼 x, f x * noise ρ f x` of `f` with its image under the noise operator. For
`|ρ| ≤ 1` and a sign-valued `f` it is the mean of `f x * f y` over pairs of points whose
coordinates agree independently with probability `(1 + ρ) / 2`. Because the noise operator
multiplies the Walsh coefficient at `S` by `ρ ^ #S`, the noise stability is the polynomial
`∑ S, ρ ^ #S * walshCoeff f S ^ 2` in `ρ`. Its derivative at `ρ = 1` is the total influence and
its derivative at `ρ = 0` is the weight of `f` on the singletons.

The noise stability of the derivative `cubeDeriv i f` in direction `i` is the weight of `f` on the
sets containing `i`, damped by `ρ ^ (#S - 1)`; summed over `i` it is the derivative of the noise
stability in `ρ`. By Jensen's inequality, the part of the noise stability carried by the nonempty
sets is at least `variance f * ρ ^ (totalInfluence f / variance f)` for `0 ≤ ρ`. These are the
spectral identities through which bounds on the noise stability of the derivatives control the
influences.

Among the sign-valued functions of mean zero, the coordinate functions and their negatives are
exactly the most stable ones for `0 < ρ < 1`: their stability is `ρ`, and every other such
function has stability less than `ρ`.

## Main definitions

* `TauCeti.noiseStability ρ f`: the noise stability `𝔼 x, f x * noise ρ f x`.

## Main results

* `TauCeti.noiseStability_eq_sum`: `noiseStability ρ f = ∑ S, ρ ^ #S * walshCoeff f S ^ 2`, for
  every real `ρ`.
* `TauCeti.noiseStability_eq_eval`: as a function of `ρ` the noise stability is a polynomial.
* `TauCeti.hasDerivAt_noiseStability`, `TauCeti.hasDerivAt_noiseStability_one`,
  `TauCeti.hasDerivAt_noiseStability_zero`: the derivative in `ρ`; at `ρ = 1` it is
  `totalInfluence f`, and at `ρ = 0` it is `∑ i, walshCoeff f {i} ^ 2`.
* `TauCeti.noiseStability_cubeDeriv`: `noiseStability ρ (cubeDeriv i f)` is
  `∑ S with i ∈ S, ρ ^ (#S - 1) * walshCoeff f S ^ 2`.
* `TauCeti.sum_noiseStability_cubeDeriv_eq_sum_card_inter`: the sum of these over `i ∈ s` is
  `∑ S, #(S ∩ s) * ρ ^ (#S - 1) * walshCoeff f S ^ 2`.
* `TauCeti.sum_noiseStability_cubeDeriv`: the sum of these over all `i` is
  `∑ S, #S * ρ ^ (#S - 1) * walshCoeff f S ^ 2`.
* `TauCeti.noiseStability_eq_sq_expect_add_sum`: `noiseStability ρ f` is `(𝔼 x, f x) ^ 2` plus
  the weight `∑ S with S.Nonempty, ρ ^ #S * walshCoeff f S ^ 2` of the nonempty sets.
* `TauCeti.variance_mul_rpow_le_noiseStability_sub_sq`: for `0 ≤ ρ`,
  `variance f * ρ ^ (totalInfluence f / variance f) ≤ noiseStability ρ f - (𝔼 x, f x) ^ 2`.
* `TauCeti.noiseStability_eq_cubeNorm_sq`: `noiseStability ρ f = cubeNorm 2 (noise σ f) ^ 2`
  whenever `σ ^ 2 = ρ`.
* `TauCeti.noiseStability_le_sq_expect_add_mul_variance`: for `0 ≤ ρ ≤ 1`,
  `noiseStability ρ f ≤ (𝔼 x, f x) ^ 2 + ρ * variance f`.
* `TauCeti.noiseStability_le_of_expect_eq_zero`: a sign-valued function of mean zero has noise
  stability at most `ρ` for `0 ≤ ρ ≤ 1`.
* `TauCeti.noiseStability_eq_iff_of_expect_eq_zero`: for `0 < ρ < 1`, equality holds exactly for
  the functions `walsh {i}` and `-walsh {i}`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Chapter 2: Definition 2.48, Theorem 2.49 and Propositions 2.50 and 2.51;
  Chapter 9: the proofs of Corollary 9.25 and of the KKL Edge-Isoperimetric Theorem (§9.6).
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **noise stability** of `f` at `ρ`: the correlation `𝔼 x, f x * noise ρ f x` of `f` with
its image under the noise operator. For `|ρ| ≤ 1` and a sign-valued `f` it is the mean of
`f x * f y` over pairs `(x, y)` in which each coordinate of `y` equals that of `x` with
probability `(1 + ρ) / 2`, independently. -/
noncomputable def noiseStability (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) : ℝ :=
  𝔼 x, f x * noise ρ f x

/-- The defining formula of the noise stability. -/
lemma noiseStability_def (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) :
    noiseStability ρ f = 𝔼 x, f x * noise ρ f x := (rfl)

/-- **The spectral formula for noise stability.** For every real `ρ`, the noise stability is the
sum of the squared Walsh coefficients weighted by `ρ ^ #S`. -/
theorem noiseStability_eq_sum (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) :
    noiseStability ρ f = ∑ S, ρ ^ #S * walshCoeff f S ^ 2 := by
  rw [noiseStability_def, expect_mul_eq_sum_walshCoeff]
  simp_rw [walshCoeff_noise]
  exact sum_congr rfl fun S _ ↦ by ring

/-- As a function of `ρ`, the noise stability is the polynomial with coefficient
`walshCoeff f S ^ 2` at `X ^ #S` for each set `S`. -/
theorem noiseStability_eq_eval (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) :
    noiseStability ρ f =
      (∑ S, Polynomial.C (walshCoeff f S ^ 2) * Polynomial.X ^ #S).eval ρ := by
  simp [noiseStability_eq_sum, Polynomial.eval_finsetSum, mul_comm]

/-- At `ρ = 1` the noise stability is the mean square. -/
@[simp] lemma noiseStability_one_left (f : (ι → ZMod 2) → ℝ) :
    noiseStability 1 f = 𝔼 x, f x ^ 2 := by
  simp [noiseStability_def, sq]

/-- At `ρ = 0` the noise stability is the square of the mean. -/
@[simp] lemma noiseStability_zero_left (f : (ι → ZMod 2) → ℝ) :
    noiseStability 0 f = (𝔼 x, f x) ^ 2 := by
  simp [noiseStability_def, ← expect_mul, sq]

/-- The noise stability of the Walsh character `walsh S` at `ρ` is `ρ ^ #S`. -/
@[simp] lemma noiseStability_walsh (ρ : ℝ) (S : Finset ι) :
    noiseStability ρ (walsh S) = ρ ^ #S := by
  simp [noiseStability_eq_sum]

/-- The noise stability of the constant `c` is `c ^ 2`. -/
@[simp] lemma noiseStability_const (ρ c : ℝ) :
    noiseStability ρ (fun _ : ι → ZMod 2 ↦ c) = c ^ 2 := by
  simp [noiseStability_def, sq]

/-- Negating a function does not change its noise stability. -/
@[simp] lemma noiseStability_neg (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) :
    noiseStability ρ (-f) = noiseStability ρ f := by
  simp [noiseStability_eq_sum]

/-- Scaling a function by `c` scales its noise stability by `c ^ 2`. -/
@[simp] lemma noiseStability_smul (ρ c : ℝ) (f : (ι → ZMod 2) → ℝ) :
    noiseStability ρ (c • f) = c ^ 2 * noiseStability ρ f := by
  simp_rw [noiseStability_eq_sum, walshCoeff_smul, mul_sum]
  exact sum_congr rfl fun S _ ↦ by ring

/-- For `0 ≤ ρ` the noise stability is nonnegative. -/
lemma noiseStability_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (f : (ι → ZMod 2) → ℝ) :
    0 ≤ noiseStability ρ f := by
  rw [noiseStability_eq_sum]
  positivity

/-- The noise stability at `ρ` is the squared `L²` norm of `noise σ f` whenever `σ ^ 2 = ρ`. -/
theorem noiseStability_eq_cubeNorm_sq {ρ σ : ℝ} (h : σ ^ 2 = ρ) (f : (ι → ZMod 2) → ℝ) :
    noiseStability ρ f = cubeNorm 2 (noise σ f) ^ 2 := by
  rw [cubeNorm_two_sq, expect_sq_eq_sum_sq_walshCoeff, noiseStability_eq_sum, ← h]
  simp_rw [walshCoeff_noise]
  exact sum_congr rfl fun S _ ↦ by ring

/-! ### Derivatives in the noise parameter -/

/-- The derivative of the noise stability in `ρ` is `∑ S, #S * ρ ^ (#S - 1) * walshCoeff f S ^ 2`.
-/
theorem hasDerivAt_noiseStability (f : (ι → ZMod 2) → ℝ) (ρ : ℝ) :
    HasDerivAt (fun ρ ↦ noiseStability ρ f)
      (∑ S, (#S : ℝ) * ρ ^ (#S - 1) * walshCoeff f S ^ 2) ρ := by
  simp_rw [noiseStability_eq_sum]
  exact HasDerivAt.fun_sum fun S _ ↦ (hasDerivAt_pow #S ρ).mul_const _

/-- The derivative of the noise stability at `ρ = 1` is the total influence. -/
theorem hasDerivAt_noiseStability_one (f : (ι → ZMod 2) → ℝ) :
    HasDerivAt (fun ρ ↦ noiseStability ρ f) (totalInfluence f) 1 := by
  convert hasDerivAt_noiseStability f 1 using 1
  simp [totalInfluence_eq_sum_card_mul_sq]

/-- The derivative of the noise stability at `ρ = 0` is the Walsh weight of `f` on the
singletons. -/
theorem hasDerivAt_noiseStability_zero (f : (ι → ZMod 2) → ℝ) :
    HasDerivAt (fun ρ ↦ noiseStability ρ f) (∑ i, walshCoeff f {i} ^ 2) 0 := by
  convert hasDerivAt_noiseStability f 0 using 1
  -- At `ρ = 0` only the singletons contribute.
  rw [← sum_filter_of_ne (p := fun S : Finset ι ↦ #S = 1), univ_filter_card_eq,
    sum_powersetCard_one]
  · simp
  · intro S _ hS
    by_contra h
    rcases Nat.lt_or_gt_of_ne h with h | h
    · simp [Nat.lt_one_iff.1 h] at hS
    · simp [zero_pow (by omega : #S - 1 ≠ 0)] at hS

/-! ### Noise stability of the coordinate derivatives -/

/-- The noise stability of the derivative in direction `i` is the weight of `f` on the sets
containing `i`, each damped by `ρ ^ (#S - 1)`. -/
theorem noiseStability_cubeDeriv (ρ : ℝ) (i : ι) (f : (ι → ZMod 2) → ℝ) :
    noiseStability ρ (cubeDeriv i f) = ∑ S with i ∈ S, ρ ^ (#S - 1) * walshCoeff f S ^ 2 := by
  rw [noiseStability_eq_sum]
  simp_rw [walshCoeff_cubeDeriv]
  rw [← sum_filter_of_ne (p := fun T ↦ i ∉ T) fun T _ h hT ↦ h (by simp [hT])]
  exact sum_nbij' (insert i ·) (·.erase i) (by simp) (by simp) (by simp_all) (by simp_all)
    (by simp_all [card_insert_of_notMem])

/-- Summed over a set `s` of coordinates, the noise stabilities of the derivatives give
`∑ S, #(S ∩ s) * ρ ^ (#S - 1) * walshCoeff f S ^ 2`: each set `S` is counted once for each of its
coordinates in `s`. -/
theorem sum_noiseStability_cubeDeriv_eq_sum_card_inter (ρ : ℝ) (s : Finset ι)
    (f : (ι → ZMod 2) → ℝ) :
    ∑ i ∈ s, noiseStability ρ (cubeDeriv i f) =
      ∑ S, (#(S ∩ s) : ℝ) * ρ ^ (#S - 1) * walshCoeff f S ^ 2 := by
  simp_rw [noiseStability_cubeDeriv]
  rw [sum_comm' (t' := univ) (s' := fun S ↦ S ∩ s) fun i S ↦ by simp [and_comm]]
  simp [sum_const, nsmul_eq_mul, mul_assoc]

/-- Summed over the coordinates, the noise stabilities of the derivatives give
`∑ S, #S * ρ ^ (#S - 1) * walshCoeff f S ^ 2`, the derivative of the noise stability in `ρ`. -/
theorem sum_noiseStability_cubeDeriv (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) :
    ∑ i, noiseStability ρ (cubeDeriv i f) =
      ∑ S, (#S : ℝ) * ρ ^ (#S - 1) * walshCoeff f S ^ 2 := by
  simp [sum_noiseStability_cubeDeriv_eq_sum_card_inter]

/-! ### Coordinate functions maximize stability -/

/-- The noise stability splits into the square of the mean and the contribution of the nonempty
sets. -/
lemma noiseStability_eq_sq_expect_add_sum (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) :
    noiseStability ρ f =
      (𝔼 x, f x) ^ 2 + ∑ S with S.Nonempty, ρ ^ #S * walshCoeff f S ^ 2 := by
  have h : ({S | S.Nonempty} : Finset (Finset ι)) = univ.erase ∅ := by
    simp_rw [← ne_empty_iff_nonempty, filter_ne']
  rw [noiseStability_eq_sum, h, ← add_sum_erase univ _ (mem_univ ∅)]
  simp

/-- For `0 ≤ ρ ≤ 1`, the noise stability is at most the square of the mean plus `ρ` times the
variance. -/
theorem noiseStability_le_sq_expect_add_mul_variance {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (f : (ι → ZMod 2) → ℝ) :
    noiseStability ρ f ≤ (𝔼 x, f x) ^ 2 + ρ * variance f := by
  rw [noiseStability_eq_sq_expect_add_sum, variance_eq_sum_sq_walshCoeff, mul_sum]
  gcongr with S hS
  exact pow_le_of_le_one h₀ h₁ (mem_filter.1 hS).2.card_pos.ne'

/-- **Coordinate functions maximize stability.** For `0 ≤ ρ ≤ 1`, a sign-valued function of mean
zero has noise stability at most `ρ`. -/
theorem noiseStability_le_of_expect_eq_zero {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) (hmean : 𝔼 x, f x = 0) :
    noiseStability ρ f ≤ ρ := by
  simpa [hmean, variance_eq_one_sub_sq_expect hf] using
    noiseStability_le_sq_expect_add_mul_variance h₀ h₁ f

/-- **The equality case.** For `0 < ρ < 1`, a sign-valued function of mean zero has noise
stability `ρ` if and only if it is a coordinate function `walsh {i}` or the negative of one. -/
theorem noiseStability_eq_iff_of_expect_eq_zero {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) (hmean : 𝔼 x, f x = 0) :
    noiseStability ρ f = ρ ↔ ∃ i, f = walsh {i} ∨ f = -walsh {i} := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- The deficit `ρ - noiseStability ρ f` is a sum of nonnegative terms over the nonempty sets.
    have hsum : ∑ S with S.Nonempty, (ρ - ρ ^ #S) * walshCoeff f S ^ 2 = 0 := by
      have hst := noiseStability_eq_sq_expect_add_sum ρ f
      have hvar := variance_eq_sum_sq_walshCoeff f
      rw [variance_eq_one_sub_sq_expect hf, hmean, zero_pow two_ne_zero, sub_zero] at hvar
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, ← hvar]
      rw [h, hmean] at hst
      linarith
    -- Each term vanishes, so `f` has degree at most one.
    have hdeg (S : Finset ι) (hS : 1 < #S) : walshCoeff f S = 0 := by
      have hmem : S ∈ ({S | S.Nonempty} : Finset (Finset ι)) :=
        mem_filter.2 ⟨mem_univ _, card_pos.1 (by omega)⟩
      have hterm := (sum_eq_zero_iff_of_nonneg fun T hT ↦ mul_nonneg
        (sub_nonneg.2 (pow_le_of_le_one h₀.le h₁.le (mem_filter.1 hT).2.card_pos.ne'))
        (sq_nonneg _)).1 hsum S hmem
      have hlt : 0 < ρ - ρ ^ #S := sub_pos.2 (pow_lt_self_of_lt_one₀ h₀ h₁ hS)
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hterm).resolve_left hlt.ne')
    obtain ⟨T, hT, hfT⟩ := (forall_walshCoeff_eq_zero_iff_exists_eq_walsh hf).1 hdeg
    -- The constants `±1` do not have mean zero, so `T` is a singleton.
    have hne : T.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      rintro rfl
      rcases hfT with rfl | rfl <;> simp at hmean
    obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm hT hne.card_pos)
    exact ⟨i, hfT⟩
  · rintro ⟨i, rfl | rfl⟩ <;> simp

/-! ### A lower bound through the total influence -/

/-- For `0 ≤ ρ`, the noise stability exceeds the square of the mean by at least
`variance f * ρ ^ (totalInfluence f / variance f)`. Equivalently, the weight
`∑ S with S.Nonempty, ρ ^ #S * walshCoeff f S ^ 2` of the nonempty sets is at least `ρ` raised to
the ratio of total influence to variance, times the variance. -/
theorem variance_mul_rpow_le_noiseStability_sub_sq {ρ : ℝ} (hρ : 0 ≤ ρ)
    (f : (ι → ZMod 2) → ℝ) :
    variance f * ρ ^ (totalInfluence f / variance f) ≤ noiseStability ρ f - (𝔼 x, f x) ^ 2 := by
  rw [noiseStability_eq_sq_expect_add_sum, add_sub_cancel_left]
  have hsum : 0 ≤ ∑ S with S.Nonempty, ρ ^ #S * walshCoeff f S ^ 2 := by positivity
  rcases (variance_nonneg f).eq_or_lt with hV | hV
  · rwa [← hV, zero_mul]
  have hr : 0 < totalInfluence f / variance f :=
    div_pos (hV.trans_le (variance_le_totalInfluence f)) hV
  rcases hρ.eq_or_lt with rfl | hρ
  · rwa [Real.zero_rpow hr.ne', mul_zero]
  -- Jensen's inequality for the convex function `t ↦ ρ ^ t`, with the weights
  -- `walshCoeff f S ^ 2` on the nonempty sets: their total is `variance f`, and the mean size is
  -- `totalInfluence f / variance f`.
  have hJ := (convexOn_rpow_left hρ).map_centerMass_le (t := {S | S.Nonempty})
    (w := fun S ↦ walshCoeff f S ^ 2) (p := fun S ↦ (#S : ℝ)) (fun S _ ↦ by positivity)
    (by rwa [← variance_eq_sum_sq_walshCoeff]) fun _ _ ↦ Set.mem_univ _
  simp only [centerMass, ← variance_eq_sum_sq_walshCoeff, smul_eq_mul, Function.comp_apply,
    Real.rpow_natCast, mul_comm (walshCoeff f _ ^ 2), ← totalInfluence_eq_sum_nonempty] at hJ
  rwa [inv_mul_eq_div, le_inv_mul_iff₀ hV] at hJ

end TauCeti
