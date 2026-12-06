/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.NumberTheory.EisensteinKronecker.Series

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# The completed Eisenstein–Kronecker series as a Mellin transform

For a full lattice `Λ ⊆ ℂ^ι`, a positive definite diagonal Hermitian form `H` and a multi-index
`ν`, the *completed* Eisenstein–Kronecker series is

`M^ν(z, w, s) = π^(-s) Γ(s) K^ν(z, w, s)`,

the normalization in which the functional equation of `K^ν` is symmetric under
`s ↦ d + |ν| - s`. In the half-plane `Re s > d + |ν| / 2` of absolute convergence it is the Mellin
transform of the theta function

`Θ^ν(z, w, t) = ∑_{λ ∈ Λ, λ ≠ -z} conj(z + λ)^ν · exp(2πi Im H(λ, w)) · exp(-π t H(z + λ, z + λ))`,

the singular term `λ = -z` being omitted as in `K^ν`
(`TauCeti.EisensteinKronecker.mellin_kroneckerTheta`).
This follows from `∫₀^∞ t^(s-1) exp(-π a t) dt = π^(-s) Γ(s) a^(-s)` summed over the lattice.
The theta function converges for every `t > 0`, faster than any power of the lattice vector.
Splitting its Mellin integral at `t = 1` and applying the theta transformation formula to the
part near `0` is the route to the meromorphic continuation and the functional equation of `K^ν`.

## Main definitions

* `TauCeti.EisensteinKronecker.kroneckerThetaTerm`: a summand of the theta function.
* `TauCeti.EisensteinKronecker.kroneckerTheta`: the theta function `Θ^ν(z, w, t)`.
* `TauCeti.EisensteinKronecker.completedKroneckerSeries`: the completed series
  `π^(-s) Γ(s) K^ν(z, w, s)`.

## Main results

* `TauCeti.EisensteinKronecker.hasSum_kroneckerTheta`: the theta function converges absolutely
  for `t > 0`.
* `TauCeti.EisensteinKronecker.mellin_kroneckerTheta`: for `Re s > d + |ν| / 2` the Mellin
  transform of `Θ^ν` is `π^(-s) Γ(s) K^ν`.
* `TauCeti.EisensteinKronecker.differentiableOn_completedKroneckerSeries`: the completed series is
  holomorphic in that half-plane.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of
  Hecke L-functions and p-adic interpolation*, Definition 3.11 and the proof of
  Proposition 3.13.
-/

public section

noncomputable section

open Complex ComplexConjugate Finset

namespace TauCeti.EisensteinKronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The summand of the Eisenstein–Kronecker theta function at `l`:
`conj(z + l)^ν · exp(2πi Im H(l, w)) · exp(-π H(z + l, z + l) t)`, and `0` at the singular point
`l = -z`, as for `TauCeti.EisensteinKronecker.kroneckerTerm`. -/
def kroneckerThetaTerm (h : ι → ℝ) (ν : ι → ℕ) (z w : ι → ℂ) (t : ℝ) (l : ι → ℂ) : ℂ :=
  if l = -z then 0 else
    (∏ i, conj (z i + l i) ^ ν i) * exp (2 * Real.pi * I * (hermitianPairing h l w).im) *
      Real.exp (-Real.pi * (hermitianPairing h (z + l) (z + l)).re * t)

/-- The Eisenstein–Kronecker theta function
`Θ^ν(z, w, t) = ∑_{l ∈ Λ, l ≠ -z} conj(z + l)^ν · exp(2πi Im H(l, w)) · exp(-π t H(z + l, z + l))`,
the sum of the summands `kroneckerThetaTerm` over `Λ`. It converges absolutely for `t > 0`
(`hasSum_kroneckerTheta`), and its Mellin transform is the completed Eisenstein–Kronecker series
(`mellin_kroneckerTheta`). -/
def kroneckerTheta (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ) (z w : ι → ℂ)
    (t : ℝ) : ℂ :=
  ∑' l : Λ, kroneckerThetaTerm h ν z w t l

/-- The completed generalized Eisenstein–Kronecker series `π^(-s) Γ(s) K^ν(z, w, s)`. Like
`kroneckerSeries`, it is defined from the total sum at every `s`, which is the series only in the
half-plane `Re s > d + |ν| / 2`; there it is the Mellin transform of the theta function
(`mellin_kroneckerTheta`). -/
def completedKroneckerSeries (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ)
    (z w : ι → ℂ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-s) * Gamma s * kroneckerSeries h Λ ν z w s

theorem kroneckerTheta_eq_tsum (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ)
    (z w : ι → ℂ) (t : ℝ) :
    kroneckerTheta h Λ ν z w t = ∑' l : Λ, kroneckerThetaTerm h ν z w t l :=
  (rfl)

theorem completedKroneckerSeries_def (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ)
    (z w : ι → ℂ) (s : ℂ) :
    completedKroneckerSeries h Λ ν z w s =
      (Real.pi : ℂ) ^ (-s) * Gamma s * kroneckerSeries h Λ ν z w s :=
  (rfl)

variable {h : ι → ℝ} (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ) (z w : ι → ℂ)

/-- The theta summand at the singular point `l = -z` is omitted. -/
@[simp]
theorem kroneckerThetaTerm_neg_self (t : ℝ) : kroneckerThetaTerm h ν z w t (-z) = 0 := by
  simp [kroneckerThetaTerm]

/-- For a positive definite form, a summand of the series is
`conj(z + l)^ν · exp(2πi Im H(l, w)) / (Re H(z + l, z + l))^s` for every `l`, including the
singular point `l = -z`, where both sides vanish, provided `s ≠ 0`. -/
theorem kroneckerTerm_eq_div_cpow_re (hh : ∀ i, 0 < h i) {s : ℂ} (hs : s ≠ 0) (l : ι → ℂ) :
    kroneckerTerm h ν z w s l =
      (∏ i, conj (z i + l i) ^ ν i) * exp (2 * Real.pi * I * (hermitianPairing h l w).im) /
        ((hermitianPairing h (z + l) (z + l)).re : ℂ) ^ s := by
  by_cases hl : l = -z
  · subst hl
    simp [zero_cpow hs]
  · rw [kroneckerTerm_eq_cpow _ _ _ _ hh hl, hermitianPairing_self, ofReal_re]

/-- The norm of a summand of the series is
`‖conj(z + l)^ν · exp(2πi Im H(l, w))‖ / (Re H(z + l, z + l))^(Re s)` when `Re s ≠ 0`. -/
private theorem norm_kroneckerTerm_eq_div_rpow (hh : ∀ i, 0 < h i) {s : ℂ} (hs : s.re ≠ 0)
    (l : ι → ℂ) :
    ‖kroneckerTerm h ν z w s l‖ =
      ‖(∏ i, conj (z i + l i) ^ ν i) * exp (2 * Real.pi * I * (hermitianPairing h l w).im)‖ /
        (hermitianPairing h (z + l) (z + l)).re ^ s.re := by
  rw [norm_kroneckerTerm]
  split_ifs with hl
  · subst hl
    simp [Real.zero_rpow hs]
  · have hpos := re_hermitianPairing_self_pos hh (add_eq_zero_iff_eq_neg'.not.2 hl)
    simp only [norm_mul, norm_exp, norm_prod, norm_pow, Complex.norm_conj, mul_re, re_ofNat,
      ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, I_re, zero_mul, mul_im, I_im, mul_one,
      add_zero, Real.exp_zero]
    rw [Real.rpow_def_of_pos hpos, mul_comm (Real.log _)]

/-- A theta summand at `t > 0` is at most `k! (π t)⁻ᵏ` times the norm of the summand of the
series at `s = k`, since `exp(-x) ≤ k! x⁻ᵏ` for `x > 0`. -/
private theorem norm_kroneckerThetaTerm_le (hh : ∀ i, 0 < h i) {t : ℝ} (ht : 0 < t) (k : ℕ)
    (l : ι → ℂ) :
    ‖kroneckerThetaTerm h ν z w t l‖ ≤
      k.factorial * (Real.pi * t)⁻¹ ^ k * ‖kroneckerTerm h ν z w k l‖ := by
  rw [norm_kroneckerTerm]
  unfold kroneckerThetaTerm
  split_ifs with hl
  · simp
  have hzl : z + l ≠ 0 := add_eq_zero_iff_eq_neg'.not.2 hl
  set N := (hermitianPairing h (z + l) (z + l)).re
  have hN : 0 < N := re_hermitianPairing_self_pos hh hzl
  have hx : 0 < Real.pi * N * t := by positivity
  rw [norm_mul, norm_mul, norm_exp, norm_real, Real.norm_eq_abs, Real.abs_exp, norm_prod]
  simp only [norm_pow, Complex.norm_conj, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im,
    mul_zero, sub_zero, I_re, zero_mul, mul_im, I_im, mul_one, add_zero, natCast_re]
  rw [Real.exp_zero, mul_one, Real.exp_natCast_mul, Real.exp_log hN]
  have key : Real.exp (-Real.pi * N * t) ≤ k.factorial * (Real.pi * t)⁻¹ ^ k / N ^ k := by
    have hexp := Real.pow_div_factorial_le_exp (Real.pi * N * t) hx.le k
    calc Real.exp (-Real.pi * N * t) = (Real.exp (Real.pi * N * t))⁻¹ := by
          rw [← Real.exp_neg, neg_mul, neg_mul]
      _ ≤ ((Real.pi * N * t) ^ k / k.factorial)⁻¹ := inv_anti₀ (by positivity) hexp
      _ = _ := by
        rw [inv_pow, ← div_eq_mul_inv, inv_div, mul_right_comm _ N, mul_pow, div_div]
  calc (∏ x, ‖z x + l x‖ ^ ν x) * Real.exp (-Real.pi * N * t)
      ≤ (∏ x, ‖z x + l x‖ ^ ν x) * (k.factorial * (Real.pi * t)⁻¹ ^ k / N ^ k) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- The Eisenstein–Kronecker theta function converges absolutely for `t > 0`. -/
theorem summable_norm_kroneckerThetaTerm [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hh : ∀ i, 0 < h i) {t : ℝ} (ht : 0 < t) :
    Summable fun l : Λ ↦ ‖kroneckerThetaTerm h ν z w t l‖ := by
  set k := Fintype.card ι + ∑ i, ν i + 1
  have hk : (Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2 < ((k : ℂ)).re := by
    have : (0 : ℝ) ≤ ∑ i, (ν i : ℝ) := by positivity
    simp only [natCast_re, k]
    push_cast
    linarith
  exact .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun l ↦ norm_kroneckerThetaTerm_le ν z w hh ht k l)
    ((summable_norm_kroneckerTerm Λ ν z w hh hk).mul_left _)

/-- For `t > 0` the theta summands sum to `kroneckerTheta`. -/
theorem hasSum_kroneckerTheta [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hh : ∀ i, 0 < h i) {t : ℝ} (ht : 0 < t) :
    HasSum (fun l : Λ ↦ kroneckerThetaTerm h ν z w t l) (kroneckerTheta h Λ ν z w t) :=
  (summable_norm_kroneckerThetaTerm Λ ν z w hh ht).of_norm.hasSum

/-- **The completed Eisenstein–Kronecker series is a Mellin transform.** In the half-plane
`Re s > d + |ν| / 2` the Mellin transform of the theta function `Θ^ν(z, w, ·)` is
`π^(-s) Γ(s) K^ν(z, w, s)`. -/
theorem mellin_kroneckerTheta [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hh : ∀ i, 0 < h i) {s : ℂ}
    (hs : (Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2 < s.re) :
    mellin (kroneckerTheta h Λ ν z w) s = completedKroneckerSeries h Λ ν z w s := by
  have hs0 : 0 < s.re := lt_of_le_of_lt (by positivity) hs
  have hs0' : s ≠ 0 := fun h0 ↦ by simp [h0] at hs0
  -- The theta function and the series are the Mellin pair of `hasSum_mellin_pi_mul₀` with
  -- coefficients `a l` and exponents `p l`, which vanish exactly at the singular point.
  set a : Λ → ℂ := fun l ↦
    (∏ i, conj (z i + (l : ι → ℂ) i) ^ ν i) * exp (2 * Real.pi * I * (hermitianPairing h l w).im)
  set p : Λ → ℝ := fun l ↦ (hermitianPairing h (z + l) (z + l)).re
  have hp0 (l : Λ) : p l = 0 ↔ (l : ι → ℂ) = -z := by
    rw [← add_eq_zero_iff_eq_neg', ← hermitianPairing_self_eq_zero_iff hh, hermitianPairing_self,
      ofReal_eq_zero, ← re_hermitianPairing_self]
  have hF (t : ℝ) (ht : t ∈ Set.Ioi 0) : HasSum
      (fun l ↦ if p l = 0 then 0 else a l * Real.exp (-Real.pi * p l * t))
      (kroneckerTheta h Λ ν z w t) := by
    convert hasSum_kroneckerTheta Λ ν z w hh ht using 2 with l
    simp only [hp0, kroneckerThetaTerm, a, p]
  have hsum : Summable fun l ↦ ‖a l‖ / p l ^ s.re :=
    (summable_norm_kroneckerTerm Λ ν z w hh hs).congr fun l ↦
      norm_kroneckerTerm_eq_div_rpow ν z w hh hs0.ne' l
  refine (hasSum_mellin_pi_mul₀ (fun l ↦ re_hermitianPairing_self_nonneg (fun i ↦ (hh i).le) _)
    hs0 hF hsum).unique ?_
  refine ((hasSum_kroneckerSeries Λ ν z w hh hs).mul_left
    ((Real.pi : ℂ) ^ (-s) * Gamma s)).congr_fun fun l ↦ ?_
  rw [mul_div_assoc, kroneckerTerm_eq_div_cpow_re ν z w hh hs0' l]

/-- The completed Eisenstein–Kronecker series is holomorphic in `s` on the half-plane
`Re s > d + |ν| / 2` of absolute convergence. -/
theorem differentiableOn_completedKroneckerSeries [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hh : ∀ i, 0 < h i) :
    DifferentiableOn ℂ (fun s ↦ completedKroneckerSeries h Λ ν z w s)
      {s | (Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2 < s.re} := by
  intro s hs
  have hs0 : 0 < s.re := lt_of_le_of_lt (by positivity) hs
  have hGamma : DifferentiableAt ℂ Gamma s := differentiableAt_Gamma s fun m hm ↦ by
    have := congrArg re hm
    simp only [neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hpi : DifferentiableAt ℂ (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl (ofReal_ne_zero.2 Real.pi_pos.ne'))
  exact ((hpi.mul hGamma).differentiableWithinAt.mul
    (differentiableOn_kroneckerSeries Λ ν z w hh s hs))

end TauCeti.EisensteinKronecker
