/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Nat.Cast.SetInterval
import Mathlib.MeasureTheory.Integral.MeanValue
import TauCeti.Analysis.Asymptotics.Sum.EulerMaclaurin
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.NumberTheory.ZetaValues

/-!
# The Euler–Maclaurin expansion of the composite trapezoidal rule

For `a < b`, `N ≥ 1`, the mesh width `h = (b - a) / N` and `f` of class `C^{2m+2}` on `[a, b]`,
the composite trapezoidal rule `T(h) = trapezoidal_integral f N a b` satisfies

`T(h) = ∫_a^b f + ∑_{l=1}^m B_{2l}/(2l)! h^{2l} (f^{(2l-1)}(b) - f^{(2l-1)}(a))`
`      + B_{2m+2}/(2m+2)! h^{2m+2} (b - a) f^{(2m+2)}(ξ)`

for some `ξ ∈ (a, b)`, with derivatives taken within `[a, b]`. For a `(b - a)`-periodic `f` of
class `C^{2m+2}` on `ℝ` the boundary terms cancel, and the error `T(h) - ∫_a^b f` is the
remainder term alone.

The proof applies the even-order Euler–Maclaurin formula `TauCeti.sum_Icc_eq_eulerMaclaurin` with
`m + 1` terms to `t ↦ f (a + t h)` on `[0, N]`. Its remainder is the integral of
`f^{(2m+2)}` against the kernel `(B_{2m+2} - B_{2m+2}({x})) / (2m+2)!`, which has constant sign
(`TauCeti.neg_one_pow_mul_bernoulli_sub_bernoulliFun_fract_nonneg`) and integral
`B_{2m+2} N / (2m+2)!`; the mean value theorem for weighted integrals gives an interior point.

## Main results

* `TauCeti.exists_integral_bernoulli_sub_bernoulliFun_fract_mul_eq`: the mean value form of the
  Euler–Maclaurin remainder on `[0, N]`.
* `TauCeti.exists_compositeTrapezoid_eulerMaclaurin`: the Euler–Maclaurin expansion of the
  composite trapezoidal rule with mean value remainder.
* `TauCeti.trapezoidal_sub_integral_of_periodic`: the periodic case.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Section 3.3, (3.3.4), pp. 157–159.
* H. Brass and K. Petras, *Quadrature Theory*, AMS, 2011, Theorem 7.1.1, p. 212.
* Adapted from the user project `lean-NASC` (https://github.com/bjbraams/lean-NASC), file
  `NASC/Quadrature/Errors.lean`, theorem `NASC.exists_compositeTrapezoid_eulerMaclaurin` and its
  helpers.
-/

public section

open MeasureTheory Set
open scoped Nat

namespace TauCeti

/-- **Mean value form of the Euler–Maclaurin remainder.** For `k ≠ 0`, `0 < N` and `g` continuous
on `[0, N]`, the integral of `g` against the kernel `(B_{2k} - B_{2k}({x})) / (2k)!` over `[0, N]`
is `B_{2k} / (2k)! * N * g z` for some `z ∈ (0, N)`: the kernel has constant sign and integral
`B_{2k} N / (2k)!`. -/
theorem exists_integral_bernoulli_sub_bernoulliFun_fract_mul_eq {g : ℝ → ℝ} {k N : ℕ}
    (hk : k ≠ 0) (hN : 0 < N) (hg : ContinuousOn g (Icc 0 (N : ℝ))) :
    ∃ z ∈ Ioo (0 : ℝ) N,
      ∫ x in (0 : ℝ)..N,
          ((bernoulli (2 * k) : ℝ) - bernoulliFun (2 * k) (Int.fract x)) / (2 * k)! * g x =
        (bernoulli (2 * k) : ℝ) / (2 * k)! * N * g z := by
  set b : ℝ := (bernoulli (2 * k) : ℝ)
  set B : ℝ → ℝ := fun x ↦ bernoulliFun (2 * k) (Int.fract x)
  set q : ℝ := (-1) ^ (k + 1)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hI {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 N) :
      IntervalIntegrable (fun x ↦ (b - B x) * u x) volume 0 N := by
    simpa only [sub_mul, B, smul_eq_mul] using
      (hu.const_mul b).sub (hu.bernoulliFun_fract_smul (2 * k))
  have hrestrict {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 N) :
      IntegrableOn u (Ioo 0 (N : ℝ)) := by
    simpa only [IntegrableOn, restrict_Ioo_eq_restrict_Ioc] using hu.1
  have hW : IntervalIntegrable (fun x ↦ q * (b - B x)) volume 0 N := by
    simpa only [mul_one] using (hI (intervalIntegrable_const (c := (1 : ℝ)))).const_mul q
  have hWg : IntervalIntegrable (fun x ↦ g x * (q * (b - B x))) volume 0 N := by
    simpa only [mul_assoc, mul_comm (g _), mul_left_comm (g _)] using
      (hI (hg.intervalIntegrable_of_Icc hN'.le)).const_mul q
  obtain ⟨z, hz, hmean⟩ := exists_eq_const_mul_setIntegral_of_nonneg (isConnected_Ioo hN')
    measurableSet_Ioo (hg.mono Ioo_subset_Icc_self) (hrestrict hW) (hrestrict hWg)
    fun x _ ↦ neg_one_pow_mul_bernoulli_sub_bernoulliFun_fract_nonneg k x
  simp only [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hN'.le] at hmean
  have hweight : ∫ x in (0 : ℝ)..N, b - B x = N * b := by
    have hB := integral_bernoulliFun_fract_add_intCast_eq_zero (k := 2 * k) (by omega) 0 N
    rw [zero_add, Int.cast_natCast] at hB
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (by simpa only [smul_eq_mul, mul_one] using
        (intervalIntegrable_const (c := (1 : ℝ))).bernoulliFun_fract_smul (2 * k)),
      intervalIntegral.integral_const, hB, smul_eq_mul, sub_zero, sub_zero]
  have hraw : ∫ x in (0 : ℝ)..N, (b - B x) * g x = N * b * g z := by
    refine mul_left_cancel₀ (pow_ne_zero (k + 1) (neg_ne_zero.mpr one_ne_zero) : q ≠ 0) ?_
    simp only [mul_comm (g _), mul_assoc, intervalIntegral.integral_const_mul, hweight] at hmean
    simpa only [mul_assoc, mul_left_comm (g _), intervalIntegral.integral_const_mul] using hmean
  refine ⟨z, hz, ?_⟩
  calc _ = ((2 * k)! : ℝ)⁻¹ * ∫ x in (0 : ℝ)..N, (b - B x) * g x := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
    _ = _ := by rw [hraw]; ring

/-- The composite trapezoidal sum of `g` on the unit mesh of `[0, N]` with mean value
Euler–Maclaurin remainder. -/
private theorem exists_trapezoid_natCast_eulerMaclaurin {g : ℝ → ℝ} (m : ℕ) {N : ℕ} (hN : 0 < N)
    (hg : ContDiffOn ℝ (2 * m + 2 : ℕ) g (Icc 0 (N : ℝ))) :
    ∃ z ∈ Ioo (0 : ℝ) N,
      (g 0 + g N) / 2 + ∑ k ∈ Finset.range (N - 1), g (k + 1) =
        (∫ x in (0 : ℝ)..N, g x) +
        ∑ l ∈ Finset.Icc 1 m, (bernoulli (2 * l) : ℝ) / (2 * l)! *
          (iteratedDerivWithin (2 * l - 1) g (Icc 0 (N : ℝ)) N -
            iteratedDerivWithin (2 * l - 1) g (Icc 0 (N : ℝ)) 0) +
        (bernoulli (2 * m + 2) : ℝ) / (2 * m + 2)! * N *
          iteratedDerivWithin (2 * m + 2) g (Icc 0 (N : ℝ)) z := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hC : ContinuousOn (iteratedDerivWithin (2 * (m + 1)) g (Icc 0 (N : ℝ))) (Icc 0 (N : ℝ)) :=
    hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hN')
  obtain ⟨z, hz, hzR⟩ := exists_integral_bernoulli_sub_bernoulliFun_fract_mul_eq (k := m + 1)
    (by omega) hN hC
  have hem := sum_Icc_eq_eulerMaclaurin (f := g) (a := 0) (n := N) (by positivity) (m := m + 1)
    (by omega) (by rw [show 2 * (m + 1) = 2 * m + 2 by ring]; simpa using hg)
  simp only [Int.cast_zero, Int.cast_natCast, Finset.Ico_add_one_right_eq_Icc, smul_eq_mul] at hem
  rw [hzR] at hem
  -- pass from the integer interval `[0, N]` to the trapezoidal sum
  have hmap : (Finset.Icc 0 N).map Nat.castEmbedding = Finset.Icc (0 : ℤ) N := by
    simpa [← Finset.coe_inj] using Nat.image_cast_int_Icc 0 N
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [← hmap, Finset.sum_map, ← Finset.Ico_add_one_right_eq_Icc, ← Finset.range_eq_Ico,
    Finset.sum_range_succ, Finset.sum_range_succ'] at hem
  simp only [Nat.castEmbedding_apply] at hem
  push_cast at hem
  refine ⟨z, hz, ?_⟩
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linear_combination hem

/-- **The Euler–Maclaurin expansion of the composite trapezoidal rule.** For `a < b`, `0 < N`,
`h = (b - a) / N` and `f` of class `C^{2m+2}` on `[a, b]`, there is `ξ ∈ (a, b)` with
`T(h) = ∫_a^b f + ∑_{l=1}^m B_{2l}/(2l)! h^{2l} (f^{(2l-1)}(b) - f^{(2l-1)}(a))
  + B_{2m+2}/(2m+2)! h^{2m+2} (b - a) f^{(2m+2)}(ξ)`, the derivatives taken within `[a, b]`. -/
theorem exists_compositeTrapezoid_eulerMaclaurin {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (m : ℕ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * m + 2 : ℕ) f (Icc a b)) :
    ∃ ξ ∈ Ioo a b, trapezoidal_integral f N a b =
      (∫ x in a..b, f x) +
        ∑ l ∈ Finset.Icc 1 m, (bernoulli (2 * l) : ℝ) / (2 * l)! * ((b - a) / N) ^ (2 * l) *
          (iteratedDerivWithin (2 * l - 1) f (Icc a b) b -
            iteratedDerivWithin (2 * l - 1) f (Icc a b) a) +
        (bernoulli (2 * m + 2) : ℝ) / (2 * m + 2)! * ((b - a) / N) ^ (2 * m + 2) * (b - a) *
          iteratedDerivWithin (2 * m + 2) f (Icc a b) ξ := by
  set h := (b - a) / N with hh_def
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hN'
  have hhN : (N : ℝ) • h = b - a := by rw [smul_eq_mul, hh_def]; field_simp
  have hb : a + (N : ℝ) • h = b := by rw [hhN]; ring
  have hmaps : MapsTo (fun t : ℝ ↦ a + t • h) (Icc 0 (N : ℝ)) (Icc a b) := fun t ht ↦
    ⟨le_add_of_nonneg_right (smul_nonneg ht.1 hh.le),
      hb ▸ add_le_add_right (smul_le_smul_of_nonneg_right ht.2 hh.le) a⟩
  have hg : ContDiffOn ℝ (2 * m + 2 : ℕ) (fun t ↦ f (a + t • h)) (Icc 0 (N : ℝ)) :=
    hf.comp (by fun_prop) hmaps
  have hD {j : ℕ} (hj : j ≤ 2 * m + 2) {t : ℝ} (ht : t ∈ Icc 0 (N : ℝ)) :=
    hf.iteratedDerivWithin_comp_add_smul (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc hN') hmaps
      (k := j) (by exact_mod_cast hj) ht
  obtain ⟨z, hz, hquad⟩ := exists_trapezoid_natCast_eulerMaclaurin m hN hg
  refine ⟨a + z • h, ⟨?_, ?_⟩, ?_⟩
  · simpa using mul_pos hz.1 hh
  · rw [← hb]
    gcongr
    exact hz.2
  have hint : h * ∫ t in (0 : ℝ)..N, f (a + t • h) = ∫ x in a..b, f x := by
    have hb' : a + h * N = b := by rw [mul_comm, ← smul_eq_mul, hb]
    simpa only [smul_eq_mul, mul_comm _ h, mul_zero, add_zero, hb'] using
      intervalIntegral.smul_integral_comp_add_mul f (a := 0) (b := (N : ℝ)) h a
  have hnode (k : ℕ) : f (a + (k + 1) * (b - a) / N) = f (a + ((k : ℝ) + 1) • h) := by
    rw [smul_eq_mul, hh_def, mul_div_assoc]
  have hodd {l : ℕ} (hl : l ∈ Finset.Icc 1 m) :
      h * ((bernoulli (2 * l) : ℝ) / (2 * l)! *
        (iteratedDerivWithin (2 * l - 1) (fun t ↦ f (a + t • h)) (Icc 0 (N : ℝ)) N -
          iteratedDerivWithin (2 * l - 1) (fun t ↦ f (a + t • h)) (Icc 0 (N : ℝ)) 0)) =
      (bernoulli (2 * l) : ℝ) / (2 * l)! * h ^ (2 * l) *
        (iteratedDerivWithin (2 * l - 1) f (Icc a b) b -
          iteratedDerivWithin (2 * l - 1) f (Icc a b) a) := by
    have hl' := Finset.mem_Icc.mp hl
    rw [hD (by omega) (right_mem_Icc.mpr hN'.le), hD (by omega) (left_mem_Icc.mpr hN'.le), hb,
      zero_smul, add_zero, smul_eq_mul, smul_eq_mul, ← mul_sub,
      show 2 * l = 2 * l - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
    ring
  rw [trapezoidal_integral, Finset.sum_congr rfl fun k _ ↦ hnode k, ← hh_def]
  simp only [zero_smul, add_zero] at hquad
  rw [hb] at hquad
  rw [hquad, mul_add, mul_add, hint, Finset.mul_sum, Finset.sum_congr rfl fun l hl ↦ hodd hl,
    hD le_rfl (Ioo_subset_Icc_self hz), smul_eq_mul, ← hhN, smul_eq_mul]
  ring

/-- **The trapezoidal rule for periodic integrands.** For `a < b`, `0 < N`, `h = (b - a) / N` and a
`(b - a)`-periodic `f` of class `C^{2m+2}` on `ℝ`, the boundary terms of the Euler–Maclaurin
expansion cancel: `T(h) - ∫_a^b f = B_{2m+2}/(2m+2)! h^{2m+2} (b - a) f^{(2m+2)}(ξ)` for some
`ξ ∈ (a, b)`. -/
theorem trapezoidal_sub_integral_of_periodic {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * m + 2 : ℕ) f) (hper : Function.Periodic f (b - a)) :
    ∃ ξ ∈ Ioo a b, trapezoidal_integral f N a b - ∫ x in a..b, f x =
      (bernoulli (2 * m + 2) : ℝ) / (2 * m + 2)! * ((b - a) / N) ^ (2 * m + 2) * (b - a) *
        iteratedDeriv (2 * m + 2) f ξ := by
  have hderiv {k : ℕ} (hk : k ≤ 2 * m + 2) {x : ℝ} (hx : x ∈ Icc a b) :
      iteratedDerivWithin k f (Icc a b) x = iteratedDeriv k f x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.contDiffAt.of_le (by exact_mod_cast hk)) hx
  obtain ⟨ξ, hξ, heq⟩ := exists_compositeTrapezoid_eulerMaclaurin hab hN m hf.contDiffOn
  refine ⟨ξ, hξ, ?_⟩
  have hzero : ∀ l ∈ Finset.Icc 1 m, (bernoulli (2 * l) : ℝ) / (2 * l)! * ((b - a) / N) ^ (2 * l) *
      (iteratedDerivWithin (2 * l - 1) f (Icc a b) b -
        iteratedDerivWithin (2 * l - 1) f (Icc a b) a) = 0 := fun l hl ↦ by
    have hl' := (Finset.mem_Icc.mp hl).2
    rw [hderiv (by omega) (right_mem_Icc.mpr hab.le), hderiv (by omega) (left_mem_Icc.mpr hab.le),
      ← (hper.iteratedDeriv _) a, add_sub_cancel, sub_self, mul_zero]
  rw [heq, Finset.sum_eq_zero hzero, hderiv le_rfl (Ioo_subset_Icc_self hξ)]
  ring

end TauCeti
