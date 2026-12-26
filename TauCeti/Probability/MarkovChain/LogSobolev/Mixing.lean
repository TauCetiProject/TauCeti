/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.LogSobolev.Gross
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Probability.MarkovChain.LogSobolev.Redraw
import TauCeti.Probability.Moments.Variance

/-!
# Mixing of a finite Markov chain from its logarithmic Sobolev constant

Let `κ` be a Markov kernel on a finite state space, reversible for a probability measure `π`, with
heat semigroup `H_t = exp (t (P - 1))`, spectral gap `γ` and logarithmic Sobolev constant `α > 0`.
If a state `x` has `0 < π {x} ≤ e⁻¹`, then for every `c ≥ 0` and every time

  `t ≥ log (log (1 / π {x})) / (4 α) + c / γ`

the chain started at `x` satisfies

  `Σ_y π {y} (H_t(x, y) / π {y} - 1)² ≤ e ^ (2 (1 - c))` and
  `½ Σ_y |H_t(x, y) - π {y}| ≤ e ^ (1 - c) / 2`.

Using only the decay of the variance at rate `2 γ`, the first term of the time would be of order
`log (1 / π {x}) / γ`; the logarithmic Sobolev constant replaces the logarithm of `1 / π {x}` by its
iterated logarithm, with `α` in place of `γ`.

The left side of the first bound, the chi-squared distance from `H_t(x, ·)` to `π`, is the variance
of `H_t h` for the normalized point mass `h = 1_{x} / π {x}`, by reversibility. Write `t = s + u`
with `s = log (log (1 / π {x})) / (4 α)`. Gross's theorem bounds the `L²` norm of `H_s h` by the
`L^p` norm of `h` with `p = 1 + 1 / log (1 / π {x})`, which is at most `e`. During the remaining
time `u ≥ c / γ` the variance decays by the factor `e ^ (-2 γ u)`. The second bound follows from the
first by the Cauchy–Schwarz inequality.

## Main declarations

* `ProbabilityTheory.Kernel.IsReversible.sum_measureReal_mul_heatSemigroup_div_sub_one_sq_eq`: the
  chi-squared distance as a variance.
* `ProbabilityTheory.Kernel.IsReversible.sum_abs_heatSemigroup_sub_sq_le`: the `ℓ¹` distance is at
  most the square root of the chi-squared distance.
* `ProbabilityTheory.Kernel.IsReversible.sum_measureReal_mul_heatSemigroup_div_sub_one_sq_le`: the
  bound on the chi-squared distance.
* `ProbabilityTheory.Kernel.IsReversible.sum_abs_heatSemigroup_sub_div_two_le`: the bound on the
  total variation distance.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 8,
  Section 4, Theorem 26(a), for finite irreducible reversible chains. The proof there applies
  hypercontractivity from `L²` and duality; here it is applied from `L^p` with `p ≤ 2`.
  Irreducibility is not assumed, and states other than `x` may have mass zero.
* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Annals of Applied Probability 6 (1996), 695–750.
-/

public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]

/-- **The chi-squared distance as a variance.** For a Markov kernel reversible for a probability
measure `π` and a state `x` with `π {x} ≠ 0`, the chi-squared distance
`Σ_y π {y} (H_t(x, y) / π {y} - 1)²` from the row `H_t(x, ·)` to `π` is the variance under `π` of
`H_t h`, where `h = 1_{x} / π {x}`. -/
theorem IsReversible.sum_measureReal_mul_heatSemigroup_div_sub_one_sq_eq (hrev : κ.IsReversible π)
    {x : S} (hx : π.real {x} ≠ 0) (t : ℝ) :
    ∑ y, π.real {y} * (κ.heatSemigroup t x y / π.real {y} - 1) ^ 2 =
      Var[κ.heatSemigroup t *ᵥ Pi.single x (π.real {x})⁻¹; π] := by
  have hmean : ∫ y, (Pi.single x (π.real {x})⁻¹ : S → ℝ) y ∂π = 1 := by
    simp [integral_fintype Integrable.of_finite, Pi.single_apply, hx]
  rw [TauCeti.variance_fintype, hrev.invariant.integral_heatSemigroup_mulVec, hmean]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases eq_or_ne (π.real {y}) 0 with hy | hy
  · rw [hy, zero_mul, zero_mul]
  · have h := Matrix.hasDetailedBalance_iff.1 (hrev.hasDetailedBalance_heatSemigroup t) x y
    rw [Matrix.mulVec_single, op_smul_eq_smul, Pi.smul_apply, Matrix.col_apply,
      smul_eq_mul, ← div_eq_inv_mul, (div_eq_div_iff hy hx).2 (by linarith)]

omit [IsMarkovKernel κ] in
/-- For a kernel reversible for a probability measure `π` and a state `x` with `π {x} ≠ 0`, the
square of `Σ_y |H_t(x, y) - π {y}|` is at most the chi-squared distance
`Σ_y π {y} (H_t(x, y) / π {y} - 1)²`. -/
theorem IsReversible.sum_abs_heatSemigroup_sub_sq_le (hrev : κ.IsReversible π)
    {x : S} (hx : π.real {x} ≠ 0) (t : ℝ) :
    (∑ y, |κ.heatSemigroup t x y - π.real {y}|) ^ 2 ≤
      ∑ y, π.real {y} * (κ.heatSemigroup t x y / π.real {y} - 1) ^ 2 := by
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun y => π.real {y})
    (g := fun y => π.real {y} * (κ.heatSemigroup t x y / π.real {y} - 1) ^ 2)
    (fun _ _ => measureReal_nonneg)
    (fun _ _ => mul_nonneg measureReal_nonneg (sq_nonneg _)) fun y _ => le_of_eq ?_).trans_eq ?_
  · rw [sq_abs]
    rcases eq_or_ne (π.real {y}) 0 with hy | hy
    · have h := Matrix.hasDetailedBalance_iff.1 (hrev.hasDetailedBalance_heatSemigroup t) x y
      rw [hy, zero_mul] at h
      simp [hy, (mul_eq_zero.1 h).resolve_left hx]
    · field_simp
  · rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]

omit [Fintype S] in
/-- The normalized point mass at a state `x` with `0 < π {x} < 1` has norm at most `e` in `L^p` for
`p = 1 + 1 / log (1 / π {x})`. -/
private theorem lpNorm_single_inv_le [Finite S] {x : S} (hx : 0 < π.real {x})
    (hx1 : π.real {x} < 1) :
    lpNorm (Pi.single x (π.real {x})⁻¹ : S → ℝ)
      (ENNReal.ofReal (1 + (Real.log (1 / π.real {x}))⁻¹)) π ≤ Real.exp 1 := by
  have := Fintype.ofFinite S
  set L := Real.log (1 / π.real {x})
  have hL0 : 0 < L := Real.log_pos (one_lt_one_div hx hx1)
  have hπ : π.real {x} = Real.exp (-L) := by
    rw [← Real.log_inv, one_div, inv_inv, Real.exp_log hx]
  have hp : 0 < 1 + L⁻¹ := by positivity
  rw [lpNorm_eq_sum_norm_rpow_toReal (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun y _ hy => by
      simp [hy, hp.ne'], Pi.single_eq_same, norm_inv, Real.norm_of_nonneg hx.le, hπ,
    ← Real.exp_neg, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_mul]
  refine Real.exp_le_exp.2 ?_
  have : (-L + - -L * (1 + L⁻¹)) = 1 := by field_simp; ring
  rw [this, one_mul]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (inv_pos.2 hL0).le)

/-- **Mixing from the logarithmic Sobolev constant, in chi-squared distance.** Let `κ` be a Markov
kernel reversible for a probability measure `π`, with spectral gap `γ` and logarithmic Sobolev
constant `α > 0`, and let `0 < π {x} ≤ e⁻¹`. If `c ≥ 0` and
`t ≥ log (log (1 / π {x})) / (4 α) + c / γ`, then
`Σ_y π {y} (H_t(x, y) / π {y} - 1)² ≤ e ^ (2 (1 - c))`. -/
theorem IsReversible.sum_measureReal_mul_heatSemigroup_div_sub_one_sq_le (hrev : κ.IsReversible π)
    (hα : 0 < κ.logSobolevConstant π) {x : S} (hx : 0 < π.real {x})
    (hx1 : π.real {x} ≤ Real.exp (-1)) {c t : ℝ} (hc : 0 ≤ c)
    (ht : Real.log (Real.log (1 / π.real {x})) / (4 * κ.logSobolevConstant π) +
      c / κ.spectralGap π ≤ t) :
    ∑ y, π.real {y} * (κ.heatSemigroup t x y / π.real {y} - 1) ^ 2 ≤
      Real.exp (2 * (1 - c)) := by
  set α := κ.logSobolevConstant π
  set γ := κ.spectralGap π
  set L := Real.log (1 / π.real {x})
  set s := Real.log L / (4 * α)
  set h : S → ℝ := Pi.single x (π.real {x})⁻¹
  have hγ : 0 < γ := by linarith [κ.two_mul_logSobolevConstant_le_spectralGap π]
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le (one_div_pos.2 hx)).2 <| by
    rwa [le_one_div (Real.exp_pos 1) hx, one_div, ← Real.exp_neg]
  have hL0 : 0 < L := one_pos.trans_le hL
  have hs : 0 ≤ s := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hu : c / γ ≤ t - s := by linarith
  -- Up to time `s`, hypercontractivity from `L^p` to `L²` with `p = 1 + 1 / L`.
  have hnorm : lpNorm (κ.heatSemigroup s *ᵥ h) 2 π ≤ Real.exp 1 := by
    have hexp : Real.exp (4 * α * s) = L := by
      rw [mul_div_cancel₀ _ (by positivity), Real.exp_log hL0]
    have := hrev.lpNorm_heatSemigroup_mulVec_le (q := 2) (p := 1 + L⁻¹) le_rfl hs
      (le_add_of_nonneg_right (inv_pos.2 hL0).le) (by
        rw [hexp, add_sub_cancel_left, inv_mul_cancel₀ hL0.ne']; norm_num) h
    rw [ENNReal.ofReal_ofNat] at this
    exact this.trans
      (lpNorm_single_inv_le hx (hx1.trans_lt (Real.exp_lt_one_iff.2 (by norm_num))))
  have hvar : Var[κ.heatSemigroup s *ᵥ h; π] ≤ Real.exp 1 ^ 2 := by
    refine (variance_le_expectation_sq .of_discrete).trans ?_
    rw [lpNorm_two_eq_sqrt_integral_norm_sq .of_discrete, Real.sqrt_le_left (Real.exp_pos 1).le]
      at hnorm
    simpa using hnorm
  -- From time `s` to `t`, the variance decays at rate `2 γ`.
  have hdecay := hrev.invariant.variance_heatSemigroup_mulVec_le (κ.heatSemigroup s *ᵥ h)
    ((div_nonneg hc hγ.le).trans hu)
  rw [Matrix.mulVec_mulVec, ← heatSemigroup_add, sub_add_cancel] at hdecay
  rw [hrev.sum_measureReal_mul_heatSemigroup_div_sub_one_sq_eq hx.ne']
  refine hdecay.trans ((mul_le_mul_of_nonneg_left hvar (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := (div_le_iff₀ hγ).1 hu
  push_cast
  linarith

/-- **Mixing from the logarithmic Sobolev constant, in total variation.** Let `κ` be a Markov
kernel reversible for a probability measure `π`, with spectral gap `γ` and logarithmic Sobolev
constant `α > 0`, and let `0 < π {x} ≤ e⁻¹`. If `c ≥ 0` and
`t ≥ log (log (1 / π {x})) / (4 α) + c / γ`, then the total variation distance
`½ Σ_y |H_t(x, y) - π {y}|` is at most `e ^ (1 - c) / 2`. -/
theorem IsReversible.sum_abs_heatSemigroup_sub_div_two_le (hrev : κ.IsReversible π)
    (hα : 0 < κ.logSobolevConstant π) {x : S} (hx : 0 < π.real {x})
    (hx1 : π.real {x} ≤ Real.exp (-1)) {c t : ℝ} (hc : 0 ≤ c)
    (ht : Real.log (Real.log (1 / π.real {x})) / (4 * κ.logSobolevConstant π) +
      c / κ.spectralGap π ≤ t) :
    (∑ y, |κ.heatSemigroup t x y - π.real {y}|) / 2 ≤ Real.exp (1 - c) / 2 := by
  have h := (hrev.sum_abs_heatSemigroup_sub_sq_le hx.ne' t).trans
    (hrev.sum_measureReal_mul_heatSemigroup_div_sub_one_sq_le hα hx hx1 hc ht)
  rw [two_mul, Real.exp_add, ← sq] at h
  have := le_of_abs_le (abs_le_of_sq_le_sq h (Real.exp_pos _).le)
  linarith

/-! ### Examples -/

/-- The chain that redraws from the uniform law on three points has `α = 1 / (3 log 2)` and `γ = 1`,
so it is within `e ^ (1 - c) / 2` of equilibrium at time `(3 log 2 / 4) log (log 3) + c`. -/
example (ν : Measure (Fin 3)) [IsProbabilityMeasure ν] (hν : ∀ x, ν.real {x} = 1 / 3) (x : Fin 3)
    {c : ℝ} (hc : 0 ≤ c) :
    (∑ y, |(Kernel.const (Fin 3) ν).heatSemigroup
        (3 * Real.log 2 / 4 * Real.log (Real.log 3) + c) x y - ν.real {y}|) / 2 ≤
      Real.exp (1 - c) / 2 := by
  have hrev : (Kernel.const (Fin 3) ν).IsReversible ν :=
    isReversible_iff_singleton.2 fun x y => by simp only [const_apply, mul_comm]
  have hα : (Kernel.const (Fin 3) ν).logSobolevConstant ν = 1 / (3 * Real.log 2) := by
    rw [logSobolevConstant_const ν fun x => by norm_num [hν x]]
    simp only [hν, ciInf_const]
    rw [Real.twoPointConstant_of_ne (by norm_num),
      show (1 - 1 / 3) / (1 / 3) = (2 : ℝ) by norm_num]
    field_simp
    norm_num
  have hγ : (Kernel.const (Fin 3) ν).spectralGap ν = 1 :=
    spectralGap_const ν fun x => by norm_num [hν x]
  refine hrev.sum_abs_heatSemigroup_sub_div_two_le (hα ▸ by positivity) (by norm_num [hν x]) ?_ hc
    (le_of_eq ?_)
  · rw [hν, Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
  · rw [hα, hγ, hν, one_div_one_div]
    field_simp

/-- The hypothesis `α > 0` is needed: the identity kernel on three points with the uniform law has
`α = γ = 0`, so the condition on the time reads `t ≥ 0`, but the chain never moves and stays at
distance `2/3 > e⁻¹ / 2`, the bound for `c = 2`. -/
example (ν : Measure (Fin 3)) [IsProbabilityMeasure ν] (hν : ∀ x, ν.real {x} = 1 / 3) (x : Fin 3) :
    Real.log (Real.log (1 / ν.real {x})) / (4 * (Kernel.id : Kernel (Fin 3) _).logSobolevConstant ν)
        + 2 / (Kernel.id : Kernel (Fin 3) _).spectralGap ν = 0 ∧
      Real.exp (1 - 2) / 2 <
        (∑ y, |(Kernel.id : Kernel (Fin 3) _).heatSemigroup 0 x y - ν.real {y}|) / 2 := by
  have hE (f : Fin 3 → ℝ) : (Kernel.id : Kernel (Fin 3) _).dirichletForm ν f = 0 := by
    simp [(Invariant.id ν).dirichletForm_eq_sum_sub_sum_mulVec]
  refine ⟨by simp [logSobolevConstant_eq_zero_of_forall_dirichletForm_eq_zero _ _ hE,
    spectralGap_eq_zero_of_forall_dirichletForm_eq_zero hE], ?_⟩
  have hsum : ∑ y, |(Kernel.id : Kernel (Fin 3) _).heatSemigroup 0 x y - ν.real {y}| = 4 / 3 := by
    simp only [heatSemigroup_zero, hν, Fin.sum_univ_three]
    fin_cases x <;> norm_num [Matrix.one_apply]
  have hexp : Real.exp (1 - 2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  rw [hsum]
  exact (div_lt_div_of_pos_right hexp two_pos).trans (by norm_num)

end ProbabilityTheory.Kernel
