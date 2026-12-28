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
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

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
* `TauCeti.EisensteinKronecker.continuousOn_kroneckerTheta`,
  `TauCeti.EisensteinKronecker.kroneckerTheta_isBigO_rpow_atTop`: it is continuous on `t > 0` and
  decays faster than every power of `t` as `t → ∞`.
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

/-- On `ℂ⁰` the Eisenstein–Kronecker series vanishes (`kroneckerSeries_of_isEmpty`), and so does
its completion. -/
theorem completedKroneckerSeries_of_isEmpty [IsEmpty ι] :
    completedKroneckerSeries h Λ ν z w = 0 := by
  funext s
  simp [completedKroneckerSeries_def, kroneckerSeries_of_isEmpty]

/-- Where `Re s > 0`, `π^s Γ(s)⁻¹` undoes the completion `M^ν = π^(-s) Γ(s) K^ν` of the series. -/
theorem pi_cpow_mul_inv_Gamma_mul_completedKroneckerSeries {s : ℂ} (hs : 0 < s.re) :
    (Real.pi : ℂ) ^ s * (Gamma s)⁻¹ * completedKroneckerSeries h Λ ν z w s =
      kroneckerSeries h Λ ν z w s := by
  have hpi : (Real.pi : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 Real.pi_pos.ne'))
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  rw [completedKroneckerSeries_def, cpow_neg]
  field_simp

/-- The theta summand at the singular point `l = -z` is omitted. -/
@[simp]
theorem kroneckerThetaTerm_neg_self (t : ℝ) : kroneckerThetaTerm h ν z w t (-z) = 0 := by
  simp [kroneckerThetaTerm]

/-- Away from the singular point `l = -z`, a theta summand is given by its defining formula. -/
theorem kroneckerThetaTerm_of_ne (t : ℝ) {l : ι → ℂ} (hl : l ≠ -z) :
    kroneckerThetaTerm h ν z w t l =
      (∏ i, conj (z i + l i) ^ ν i) * exp (2 * Real.pi * I * (hermitianPairing h l w).im) *
        Real.exp (-Real.pi * (hermitianPairing h (z + l) (z + l)).re * t) := by
  simp [kroneckerThetaTerm, hl]

/-- A theta summand at `t > 0` is at most `k! (π t)⁻ᵏ` times the norm of the summand of the
series at `s = k`. -/
private theorem norm_kroneckerThetaTerm_le (hh : ∀ i, 0 < h i) {t : ℝ} (ht : 0 < t) (k : ℕ)
    (l : ι → ℂ) :
    ‖kroneckerThetaTerm h ν z w t l‖ ≤
      k.factorial * (Real.pi * t)⁻¹ ^ k * ‖kroneckerTerm h ν z w k l‖ := by
  by_cases hl : l = -z
  · simp [hl]
  have hzl : z + l ≠ 0 := add_eq_zero_iff_eq_neg'.not.2 hl
  have hN := re_hermitianPairing_self_pos hh hzl
  rw [kroneckerThetaTerm_of_ne ν z w t hl, norm_mul, norm_prod_conj_pow_mul_exp_im]
  simp only [norm_kroneckerTerm, hl, ↓reduceIte, norm_real, Real.norm_eq_abs, Real.abs_exp,
    natCast_re, Real.exp_natCast_mul, Real.exp_log hN, neg_mul]
  set N := (hermitianPairing h (z + l) (z + l)).re
  calc (∏ x, ‖z x + l x‖ ^ ν x) * Real.exp (-(Real.pi * N * t))
      ≤ (∏ x, ‖z x + l x‖ ^ ν x) * (k.factorial / (Real.pi * N * t) ^ k) :=
        mul_le_mul_of_nonneg_left (TauCeti.exp_neg_le_factorial_div_pow (by positivity) k)
          (by positivity)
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

/-- The norm of a theta summand is antitone in `t`. -/
private theorem norm_kroneckerThetaTerm_le_of_le (hh : ∀ i, 0 ≤ h i) {a t : ℝ} (hat : a ≤ t)
    (l : ι → ℂ) : ‖kroneckerThetaTerm h ν z w t l‖ ≤ ‖kroneckerThetaTerm h ν z w a l‖ := by
  by_cases hl : l = -z
  · simp [hl]
  rw [kroneckerThetaTerm_of_ne ν z w t hl, kroneckerThetaTerm_of_ne ν z w a hl, norm_mul,
    norm_mul (_ * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  have hN := mul_nonneg Real.pi_pos.le (re_hermitianPairing_self_nonneg hh (z + l))
  nlinarith [mul_nonneg hN (sub_nonneg.2 hat)]

/-- The Eisenstein–Kronecker theta function is continuous on `t > 0`. -/
theorem continuousOn_kroneckerTheta [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hh : ∀ i, 0 < h i) :
    ContinuousOn (kroneckerTheta h Λ ν z w) (Set.Ioi 0) := by
  rw [funext (kroneckerTheta_eq_tsum h Λ ν z w)]
  intro t ht
  -- On `[t / 2, ∞)` the summands are dominated by their norms at `t / 2`.
  have hcont : ContinuousOn (fun t ↦ ∑' l : Λ, kroneckerThetaTerm h ν z w t l)
      (Set.Ici (t / 2)) :=
    continuousOn_tsum (fun l ↦ by unfold kroneckerThetaTerm; split_ifs <;> fun_prop)
      (summable_norm_kroneckerThetaTerm Λ ν z w hh (half_pos ht))
      fun l _ hx ↦ norm_kroneckerThetaTerm_le_of_le ν z w (fun i ↦ (hh i).le) hx l
  exact (hcont.continuousAt (Ici_mem_nhds (half_lt_self ht))).continuousWithinAt

/-- The Eisenstein–Kronecker theta function decays faster than every power of `t` as
`t → ∞`. -/
theorem kroneckerTheta_isBigO_rpow_atTop [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hh : ∀ i, 0 < h i) (r : ℝ) :
    kroneckerTheta h Λ ν z w =O[Filter.atTop] (· ^ r) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (-r) ((Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2))
  have hkr : -r ≤ k := (le_max_left _ _).trans hk.le
  have hsum := summable_norm_kroneckerTerm Λ ν z w hh (s := k)
    (by simpa using (le_max_right _ _).trans_lt hk)
  set C := k.factorial * Real.pi⁻¹ ^ k * ∑' l : Λ, ‖kroneckerTerm h ν z w k l‖
  have hC : 0 ≤ C := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ norm_nonneg _)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have ht0 : 0 < t := one_pos.trans_le ht
  rw [kroneckerTheta_eq_tsum]
  calc ‖∑' l : Λ, kroneckerThetaTerm h ν z w t l‖
      ≤ ∑' l : Λ, ‖kroneckerThetaTerm h ν z w t l‖ :=
        norm_tsum_le_tsum_norm (summable_norm_kroneckerThetaTerm Λ ν z w hh ht0)
    _ ≤ ∑' l : Λ, k.factorial * (Real.pi * t)⁻¹ ^ k * ‖kroneckerTerm h ν z w k l‖ :=
        Summable.tsum_le_tsum (fun l ↦ norm_kroneckerThetaTerm_le ν z w hh ht0 k l)
          (summable_norm_kroneckerThetaTerm Λ ν z w hh ht0) (hsum.mul_left _)
    _ = C * t ^ (-(k : ℝ)) := by
        rw [tsum_mul_left, Real.rpow_neg ht0.le, Real.rpow_natCast, mul_inv, mul_pow]
        ring
    _ ≤ C * ‖t ^ r‖ := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le r)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) hC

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
    by_cases hl : (l : ι → ℂ) = -z
    · simp [hp0, hl]
    · simp only [hp0, hl, ↓reduceIte, kroneckerThetaTerm_of_ne ν z w t hl, a, p]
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
