/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.PowerSeries
public import TauCeti.RingTheory.PowerSeries.ComplexPower

import Mathlib.Analysis.Complex.Asymptotics
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Asymptotics.Expansion.Poincare
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Topology.Algebra.Order.Group

/-!
# Principal complex powers and logarithms of asymptotic power series

This file establishes the closure of complex asymptotic power series in a small variable `w → 0`
under principal complex logarithms and principal complex powers when the constant coefficient lies
in `Complex.slitPlane` (NIST DLMF §2.1(iii)). It also turns an expansion
`g(t) ∼ ∑ cₛ (t - a) ^ (s + κ)` in complex powers of `t - a` as `t → a+` into the asymptotic power
series of `g(a + u) / u ^ κ` as `u → 0+`.

## Main results

* `Asymptotics.hasAsymptoticExpansion_pow_log`: principal complex logarithm `Complex.log ∘ f`
  for `constantCoeff P ∈ Complex.slitPlane`.
* `Asymptotics.hasAsymptoticExpansion_pow_cpow`: principal complex power `fun x => f x ^ r`
  using `P.formalCpow (Complex.log (constantCoeff P)) r`.
* `Asymptotics.hasAsymptoticExpansion_div_cpow`, `Asymptotics.hasAsymptoticExpansion_div_rpow`:
  an expansion `g(t) ∼ ∑ cₛ (t - a) ^ (s + κ)` as `t → a+` makes `g(a + u) / u ^ κ` an asymptotic
  power series in `u` as `u → 0+`, for complex and for real data.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.1(iii),
  <https://dlmf.nist.gov/2.1#iii>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 1, §8.
-/

public section

open Filter Topology Finset PowerSeries

namespace Asymptotics

private lemma hasAsymptoticExpansion_pow_unit_sub_one {α : Type*} {l : Filter α} {w : α → ℂ}
    {P : ℂ⟦X⟧} {f : α → ℂ}
    (hf : HasAsymptoticExpansion l (fun n x => w x ^ n) (fun n => coeff n P) f) :
    HasAsymptoticExpansion l (fun n x => w x ^ n)
      (fun n => coeff n (C (Complex.exp (-Complex.log (constantCoeff P))) * P - 1))
      (fun x => Complex.exp (-Complex.log (constantCoeff P)) * f x - 1) :=
  ((hasAsymptoticExpansion_pow_sub
    (hasAsymptoticExpansion_pow_const_mul (Complex.exp (-Complex.log (constantCoeff P))) hf)
    (hasAsymptoticExpansion_pow_const (l := l) (w := w) (1 : ℂ))).congr_coeff
    fun n => by simp only [map_one]).congr'
    (Eventually.of_forall fun _ => by simp only [Pi.sub_apply])

private lemma tendsto_C_cexp_neg_log_mul_sub_one {α : Type*} {l : Filter α} {w : α → ℂ}
    (hw : Tendsto w l (𝓝 0)) {P : ℂ⟦X⟧} {f : α → ℂ}
    (hP : constantCoeff P ∈ Complex.slitPlane)
    (hf : HasAsymptoticExpansion l (fun n x => w x ^ n) (fun n => coeff n P) f) :
    Tendsto (fun x => Complex.exp (-Complex.log (constantCoeff P)) * f x - 1) l (𝓝 0) := by
  have hU0 : constantCoeff (C (Complex.exp (-Complex.log (constantCoeff P))) * P - 1) = 0 :=
    constantCoeff_C_cexp_neg_mul_sub_one
      (Complex.exp_log (Complex.mem_slitPlane_iff_arg.mp hP).2).symm
  simpa only [hU0] using
    (hasAsymptoticExpansion_pow_unit_sub_one hf).tendsto_constantCoeff hw

/-- Principal logarithm of a complex asymptotic power series whose constant coefficient lies in
`Complex.slitPlane` (DLMF §2.1(iii)). -/
theorem hasAsymptoticExpansion_pow_log {α : Type*} {l : Filter α} {w : α → ℂ}
    (hw : Tendsto w l (𝓝 0)) {P : ℂ⟦X⟧} {f : α → ℂ}
    (hP : constantCoeff P ∈ Complex.slitPlane)
    (hf : HasAsymptoticExpansion l (fun n x => w x ^ n) (fun n => coeff n P) f) :
    HasAsymptoticExpansion l (fun n x => w x ^ n)
      (fun n => coeff n (C (Complex.log (constantCoeff P)) +
        PowerSeries.logOf (C (Complex.exp (-Complex.log (constantCoeff P))) * P)))
      fun x => Complex.log (f x) := by
  have hp₀_ne : constantCoeff P ≠ 0 := (Complex.mem_slitPlane_iff_arg.mp hP).2
  have hU0 : constantCoeff (C (Complex.exp (-Complex.log (constantCoeff P))) * P - 1) = 0 :=
    constantCoeff_C_cexp_neg_mul_sub_one (Complex.exp_log hp₀_ne).symm
  have hu_exp := hasAsymptoticExpansion_pow_unit_sub_one hf
  have hu0 := tendsto_C_cexp_neg_log_mul_sub_one hw hP hf
  have hlog_at0 : HasAsymptoticExpansion (𝓝 (0 : ℂ)) (fun n z => z ^ n)
      (fun n => coeff n (PowerSeries.log ℂ)) (fun z => Complex.log (1 + z)) := by
    refine hasFPowerSeriesAt_clog_one_add.hasAsymptoticExpansion_zero.congr_coeff fun n => ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_log]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, map_div₀, map_pow, map_neg, map_one, map_natCast]
      rw [pow_succ, pow_succ]
      ring
  have hcomp := hasAsymptoticExpansion_pow_subst hw hu0 hU0 hlog_at0 hu_exp
  have hadd := hasAsymptoticExpansion_pow_add
    (hasAsymptoticExpansion_pow_const (l := l) (w := w) (Complex.log (constantCoeff P))) hcomp
  refine (hadd.congr_coeff fun n => by rw [PowerSeries.logOf_eq]).congr' ?_
  filter_upwards [(constantCoeff P).eventually_log_mul_one_add hP hu0] with x hx
  dsimp only [Pi.add_apply]
  conv_rhs =>
    rw [(constantCoeff P).eq_mul_one_add_cexp_neg_log_mul_sub_one hp₀_ne (f x), hx]

/-- Principal complex power of a complex asymptotic power series whose constant coefficient lies in
`Complex.slitPlane` (DLMF §2.1(iii)). -/
theorem hasAsymptoticExpansion_pow_cpow {α : Type*} {l : Filter α} {w : α → ℂ}
    (hw : Tendsto w l (𝓝 0)) {P : ℂ⟦X⟧} {f : α → ℂ}
    (hP : constantCoeff P ∈ Complex.slitPlane)
    (hf : HasAsymptoticExpansion l (fun n x => w x ^ n) (fun n => coeff n P) f) (r : ℂ) :
    HasAsymptoticExpansion l (fun n x => w x ^ n)
      (fun n => coeff n (P.formalCpow (Complex.log (constantCoeff P)) r))
      fun x => f x ^ r := by
  set p₀ : ℂ := constantCoeff P
  set ℓ : ℂ := Complex.log p₀
  have hp₀_ne : p₀ ≠ 0 := (Complex.mem_slitPlane_iff_arg.mp hP).2
  have hU0 : constantCoeff (C (Complex.exp (-ℓ)) * P - 1) = 0 :=
    constantCoeff_C_cexp_neg_mul_sub_one (Complex.exp_log hp₀_ne).symm
  have hu_exp := hasAsymptoticExpansion_pow_unit_sub_one hf
  have hu0 := tendsto_C_cexp_neg_log_mul_sub_one hw hP hf
  have hbin_at0 : HasAsymptoticExpansion (𝓝 (0 : ℂ)) (fun n z => z ^ n)
      (fun n => coeff n (PowerSeries.binomialSeries ℂ r)) (fun z => (1 + z) ^ r) :=
    .of_isBigO fun N => (TauCeti.isBigO_one_add_cpow_sub_sum r N).congr_left fun z => by
      simp [PowerSeries.binomialSeries_coeff, mul_comm]
  have hcomp := hasAsymptoticExpansion_pow_subst hw hu0 hU0 hbin_at0 hu_exp
  have hmul := hasAsymptoticExpansion_pow_const_mul (Complex.exp (r * ℓ)) hcomp
  refine (hmul.congr_coeff fun n => by rw [formalCpow_def, binomialPow_def]).congr' ?_
  filter_upwards [p₀.eventually_log_mul_one_add hP hu0,
    (hf.tendsto_constantCoeff hw).eventually_ne hp₀_ne] with x hx hfne
  have hfx := p₀.eq_mul_one_add_cexp_neg_log_mul_sub_one hp₀_ne (f x)
  have h1ne : 1 + (Complex.exp (-ℓ) * f x - 1) ≠ 0 :=
    right_ne_zero_of_mul (hfx ▸ hfne)
  conv_rhs => rw [hfx, Complex.cpow_def_of_ne_zero (hfx ▸ hfne), hx]
  rw [Complex.cpow_def_of_ne_zero h1ne, add_mul, Complex.exp_add, mul_comm ℓ r]

/-! ### Expansions in powers of `t - a` at a right endpoint -/

/-- An expansion `g(t) ∼ ∑ cₛ (t - a) ^ (s + κ)` as `t → a+` makes `g(a + u) / u ^ κ` an
asymptotic power series in `u` as `u → 0+`. -/
theorem hasAsymptoticExpansion_div_cpow {g : ℝ → ℂ} {a : ℝ} {c : ℕ → ℂ} {κ : ℂ}
    (hg : ∀ N, (fun t => g t - ∑ s ∈ range N, c s * ((t - a : ℝ) : ℂ) ^ ((s : ℂ) + κ))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + κ.re)) :
    HasAsymptoticExpansion (𝓝[>] 0) (fun n (u : ℝ) => (u : ℂ) ^ n) (fun n => coeff n (mk c))
      fun u => g (a + u) / (u : ℂ) ^ κ := by
  refine .of_isBigO fun N => ?_
  have hgN : (fun u : ℝ => g (a + u) - ∑ s ∈ range N, c s * (u : ℂ) ^ ((s : ℂ) + κ))
      =O[𝓝[>] 0] fun u => u ^ ((N : ℝ) + κ.re) := by
    simpa only [Function.comp_def, add_sub_cancel_left] using
      (hg N).comp_tendsto (TauCeti.tendsto_const_add_nhdsGT_zero a)
  have h1 : (fun u : ℝ => (u : ℂ) ^ (-κ)) =O[𝓝[>] 0] fun u => u ^ (-κ.re) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _),
      one_mul, Complex.neg_re]
  refine ((hgN.mul h1).trans (IsBigO.of_bound 1 ?_)).congr' ?_ EventuallyEq.rfl
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [← Real.rpow_add hu, add_neg_cancel_right, Real.rpow_natCast, one_mul, norm_pow, norm_pow,
      Complex.norm_real]
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    simp only [coeff_mk, smul_eq_mul, sub_mul, Finset.sum_mul, Complex.cpow_neg,
      div_eq_mul_inv]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [Complex.cpow_add _ _ hu0, Complex.cpow_natCast]
    field_simp [Complex.cpow_ne_zero_iff, hu0]

/-- The real form of `Asymptotics.hasAsymptoticExpansion_div_cpow`: an expansion
`g(t) ∼ ∑ cₛ (t - a) ^ (s + κ)` as `t → a+` with real data makes `g(a + u) / u ^ κ` an asymptotic
power series in `u` as `u → 0+`. -/
theorem hasAsymptoticExpansion_div_rpow {g : ℝ → ℝ} {a : ℝ} {c : ℕ → ℝ} {κ : ℝ}
    (hg : ∀ N, (fun t => g t - ∑ s ∈ range N, c s * (t - a) ^ ((s : ℝ) + κ))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + κ)) :
    HasAsymptoticExpansion (𝓝[>] 0) (fun n (u : ℝ) => (u : ℂ) ^ n)
      (fun n => coeff n (mk fun s => (c s : ℂ))) fun u => ((g (a + u) / u ^ κ : ℝ) : ℂ) := by
  refine (hasAsymptoticExpansion_div_cpow (g := fun t => (g t : ℂ)) (a := a) (κ := κ)
    fun N => ?_).congr' ?_
  · refine (Complex.isBigO_ofReal_left.2 (hg N)).congr' ?_ (by simp)
    filter_upwards [self_mem_nhdsWithin] with t (ht : a < t)
    simp [Complex.ofReal_cpow (sub_pos.2 ht).le]
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    simp [Complex.ofReal_cpow hu.le]

end Asymptotics
