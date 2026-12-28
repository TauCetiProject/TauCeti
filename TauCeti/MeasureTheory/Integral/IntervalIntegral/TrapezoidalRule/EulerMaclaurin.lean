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
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Asymptotics.Sum.EulerMaclaurin
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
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
`f^{(2m+2)}` against the kernel `(B_{2m+2} - B_{2m+2}({x})) / (2m+2)!`, and
`TauCeti.exists_integral_bernoulli_sub_bernoulliFun_fract_mul_eq` (the kernel has constant sign
and integral `B_{2m+2} N / (2m+2)!`) gives an interior point.

If instead `f` is only of class `C^{2m}`, `m ≥ 1`, but its odd derivatives
`f^{(1)}, f^{(3)}, …, f^{(2m-1)}` agree at `a` and at `b`, all boundary terms of the
Euler–Maclaurin formula of order `2m` cancel, and so does the constant part `B_{2m}` of its kernel,
whose integral against `f^{(2m)}` is `f^{(2m-1)}(b) - f^{(2m-1)}(a) = 0`. What is left is

`T(h) - ∫_a^b f = -h^{2m}/(2m)! ∫_a^b B_{2m}({(x - a)/h}) f^{(2m)}(x) dx`,

and `|B_{2m}(u)| ≤ |B_{2m}|` on `[0, 1]` (`TauCeti.abs_bernoulliFun_even_fract_le`) bounds the
error by `|B_{2m}|/(2m)! h^{2m} ∫_a^b |f^{(2m)}|`. This applies to one period of a periodic `f` of
class `C^{2m}`.

## Main results

* `TauCeti.trapezoidal_error_eq_eulerMaclaurin`: the Euler–Maclaurin expansion of the composite
  trapezoidal rule with integral remainder.
* `TauCeti.exists_compositeTrapezoid_eulerMaclaurin`: the Euler–Maclaurin expansion of the
  composite trapezoidal rule with mean value remainder.
* `TauCeti.trapezoidal_sub_integral_of_periodic`: the periodic case.
* `TauCeti.trapezoidal_error_eq_neg_integral_bernoulliFun_of_odd_deriv_eq`: the error as an
  integral against the periodic Bernoulli function when the odd derivatives match at the ends.
* `TauCeti.abs_trapezoidal_error_le_of_odd_deriv_eq`: the resulting error bound.
* `TauCeti.abs_trapezoidal_error_le_of_periodic`: the bound for periodic integrands.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Section 3.3, (3.3.4), pp. 157–159.
* H. Brass and K. Petras, *Quadrature Theory*, AMS, 2011, Theorem 7.1.1, p. 212.
* Adapted from the user project `lean-NASC` (https://github.com/bjbraams/lean-NASC), file
  `NASC/Quadrature/Errors.lean`, theorem `NASC.exists_compositeTrapezoid_eulerMaclaurin` and its
  helpers.
* NIST *Digital Library of Mathematical Functions*, §24.9, formula 24.9.1, for
  `|B_{2m}(u)| ≤ |B_{2m}|` on `[0, 1]`.
-/

public section

open MeasureTheory Set
open scoped Nat

namespace TauCeti

/-- For `0 < N`, the sum of `g` over the integers of `[0, N]` is `g 0 + g N` plus the sum over the
interior nodes `1, …, N - 1`. -/
private theorem sum_Icc_intCast_eq {g : ℝ → ℝ} {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.Icc (0 : ℤ) N, g k = g 0 + g N + ∑ k ∈ Finset.range (N - 1), g ((k : ℝ) + 1) := by
  have hmap : (Finset.Icc 0 N).map Nat.castEmbedding = Finset.Icc (0 : ℤ) N := by
    simpa [← Finset.coe_inj] using Nat.image_cast_int_Icc 0 N
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [← hmap, Finset.sum_map, ← Finset.Ico_add_one_right_eq_Icc, ← Finset.range_eq_Ico,
    Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.castEmbedding_apply, Nat.add_sub_cancel]
  push_cast
  ring

/-- For `a ≤ b` and `0 < N`, the map `t ↦ a + t h` with `h = (b - a) / N` sends `[0, N]` into
`[a, b]`. -/
private theorem mapsTo_add_smul_Icc {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N) :
    MapsTo (fun t : ℝ ↦ a + t • ((b - a) / N)) (Icc 0 (N : ℝ)) (Icc a b) := fun t ht ↦ by
  have hh : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  have hb : a + (N : ℝ) • ((b - a) / N) = b := by
    rw [smul_eq_mul]; field_simp [(Nat.cast_pos.mpr hN).ne']; ring
  exact ⟨le_add_of_nonneg_right (smul_nonneg ht.1 hh),
    (add_le_add_right (smul_le_smul_of_nonneg_right ht.2 hh) a).trans_eq hb⟩

/-- **Rescaling the trapezoidal error to the unit mesh.** For `0 < N` and `h = (b - a) / N`, the
trapezoidal error on `[a, b]` is `h` times the trapezoidal error of `t ↦ f (a + t h)` on the unit
mesh of `[0, N]`. -/
private theorem trapezoidal_error_eq_mul_unit_mesh (f : ℝ → ℝ) (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    trapezoidal_error f N a b = (b - a) / N *
      ((f a + f b) / 2 + ∑ k ∈ Finset.range (N - 1), f (a + ((k : ℝ) + 1) • ((b - a) / N)) -
        ∫ t in (0 : ℝ)..N, f (a + t • ((b - a) / N))) := by
  have hb : a + (b - a) / N * N = b := by field_simp [(Nat.cast_pos.mpr hN).ne']; ring
  have hint := intervalIntegral.smul_integral_comp_add_mul f (a := 0) (b := (N : ℝ))
    ((b - a) / N) a
  simp only [mul_zero, add_zero, hb] at hint
  simp only [mul_comm ((b - a) / N)] at hint
  rw [trapezoidal_error, trapezoidal_integral, ← hint, smul_eq_mul, ← mul_sub]
  simp only [smul_eq_mul, mul_div_assoc]

/-- **Rescaling a remainder integral to the unit mesh.** For `a < b`, `0 < N` and
`h = (b - a) / N`, the substitution `x = a + t h` turns `h ∫_0^N w(t) F(a + t h) dt` into
`∫_a^b w((x - a)/h) F(x) dx`. -/
private theorem mul_integral_unit_mesh (w F : ℝ → ℝ) {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 0 < N) :
    (b - a) / N * ∫ t in (0 : ℝ)..N, w t * F (a + t • ((b - a) / N)) =
      ∫ x in a..b, w (N * (x - a) / (b - a)) * F x := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hb : a + (b - a) / N * N = b := by field_simp; ring
  have hfract (t : ℝ) : (N : ℝ) * (a + (b - a) / N * t - a) / (b - a) = t := by
    rw [add_sub_cancel_left]
    field_simp
  have hsub := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := (N : ℝ))
    (fun x ↦ w (N * (x - a) / (b - a)) * F x) ((b - a) / N) a
  simp only [hfract, mul_zero, add_zero, hb] at hsub
  simp only [← hsub, smul_eq_mul, mul_comm ((b - a) / N)]

/-- **The Euler–Maclaurin formula for the composite trapezoidal rule, with integral remainder.** For
`a ≤ b`, `m ≥ 1`, `0 < N`, `h = (b - a) / N` and `f` of class `C^{2m}` on `[a, b]`,
`T(h) - ∫_a^b f = ∑_{s=1}^{m-1} B_{2s}/(2s)! h^{2s} (f^{(2s-1)}(b) - f^{(2s-1)}(a))
  + h^{2m}/(2m)! ∫_a^b (B_{2m} - B_{2m}({(x - a)/h})) f^{(2m)}(x) dx`,
the derivatives taken within `[a, b]`, where `B_{2m}({u})` is the periodic Bernoulli function and
`(x - a)/h = N (x - a)/(b - a)`. -/
theorem trapezoidal_error_eq_eulerMaclaurin {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {m N : ℕ}
    (hm : 1 ≤ m) (hN : 0 < N) (hf : ContDiffOn ℝ (2 * m : ℕ) f (Icc a b)) :
    trapezoidal_error f N a b =
      ∑ s ∈ Finset.Ico 1 m, (bernoulli (2 * s) : ℝ) / (2 * s)! * ((b - a) / N) ^ (2 * s) *
        (iteratedDerivWithin (2 * s - 1) f (Icc a b) b -
          iteratedDerivWithin (2 * s - 1) f (Icc a b) a) +
      ((b - a) / N) ^ (2 * m) / (2 * m)! *
        ∫ x in a..b, ((bernoulli (2 * m) : ℝ) -
          bernoulliFun (2 * m) (Int.fract (N * (x - a) / (b - a)))) *
            iteratedDerivWithin (2 * m) f (Icc a b) x := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [trapezoidal_error_eq]
  have hmaps := mapsTo_add_smul_Icc hab.le hN
  have herr := trapezoidal_error_eq_mul_unit_mesh f a b hN
  rw [← mul_integral_unit_mesh (fun t ↦ (bernoulli (2 * m) : ℝ) -
    bernoulliFun (2 * m) (Int.fract t)) (iteratedDerivWithin (2 * m) f (Icc a b)) hab hN]
  set h := (b - a) / N with hh_def
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : a + (N : ℝ) • h = b := by rw [smul_eq_mul, hh_def]; field_simp; ring
  have hD {j : ℕ} (hj : j ≤ 2 * m) {t : ℝ} (ht : t ∈ Icc 0 (N : ℝ)) :=
    hf.iteratedDerivWithin_comp_add_smul (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc hN') hmaps
      (k := j) (by exact_mod_cast hj) ht
  have hem := sum_Icc_eq_eulerMaclaurin (f := fun t ↦ f (a + t • h)) (a := 0) (n := N)
    (by positivity) hm (by simpa [Function.comp_def] using hf.comp (by fun_prop) hmaps)
  rw [sum_Icc_intCast_eq (g := fun t ↦ f (a + t • h)) hN] at hem
  simp only [Int.cast_zero, Int.cast_natCast, zero_smul, add_zero, hb] at hem
  -- Each derivative of `t ↦ f (a + t h)` at an endpoint contributes a power of `h`.
  have hmid : h * ∑ s ∈ Finset.Ico 1 m, (bernoulli (2 * s) / (2 * s)! : ℝ) •
      (iteratedDerivWithin (2 * s - 1) (fun t ↦ f (a + t • h)) (Icc 0 (N : ℝ)) N -
        iteratedDerivWithin (2 * s - 1) (fun t ↦ f (a + t • h)) (Icc 0 (N : ℝ)) 0) =
      ∑ s ∈ Finset.Ico 1 m, (bernoulli (2 * s) : ℝ) / (2 * s)! * h ^ (2 * s) *
        (iteratedDerivWithin (2 * s - 1) f (Icc a b) b -
          iteratedDerivWithin (2 * s - 1) f (Icc a b) a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := Finset.mem_Ico.mp hs
    have hpow : h ^ (2 * s) = h ^ (2 * s - 1) * h := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hD (by omega) (right_mem_Icc.mpr hN'.le), hD (by omega) (left_mem_Icc.mpr hN'.le), hb,
      zero_smul, add_zero, hpow]
    simp only [smul_eq_mul]
    ring
  have hrem : ∫ x in (0 : ℝ)..N, ((bernoulli (2 * m) - bernoulliFun (2 * m) (Int.fract x)) /
      (2 * m)! : ℝ) • iteratedDerivWithin (2 * m) (fun t ↦ f (a + t • h)) (Icc 0 (N : ℝ)) x =
      h ^ (2 * m) / (2 * m)! * ∫ t in (0 : ℝ)..N, ((bernoulli (2 * m) : ℝ) -
        bernoulliFun (2 * m) (Int.fract t)) *
          iteratedDerivWithin (2 * m) f (Icc a b) (a + t • h) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hN'.le] at ht
    rw [hD le_rfl ht]
    simp only [smul_eq_mul]
    ring
  rw [hrem] at hem
  rw [herr, ← hmid]
  simp only [smul_eq_mul] at hem ⊢
  linear_combination h * hem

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
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < (b - a) / N := div_pos (sub_pos.mpr hab) hN'
  have hhN : (N : ℝ) • ((b - a) / N) = b - a := by rw [smul_eq_mul]; field_simp
  have hF := hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  obtain ⟨z, hz, hzR⟩ := exists_integral_bernoulli_sub_bernoulliFun_fract_mul_eq (k := m + 1)
    (by omega) hN (hF.comp (by fun_prop) (mapsTo_add_smul_Icc hab.le hN))
  refine ⟨a + z • ((b - a) / N), ⟨by simpa using mul_pos hz.1 hh, ?_⟩, ?_⟩
  · calc a + z • ((b - a) / N) < a + (N : ℝ) • ((b - a) / N) := by gcongr; exact hz.2
      _ = b := by rw [hhN]; ring
  -- On the unit mesh the remainder of the integral form is the integral that `hzR` evaluates.
  have hem := trapezoidal_error_eq_eulerMaclaurin hab.le (m := m + 1) (by omega) hN
    (by simpa [mul_add] using hf)
  rw [← mul_integral_unit_mesh (fun t ↦ (bernoulli (2 * (m + 1)) : ℝ) -
    bernoulliFun (2 * (m + 1)) (Int.fract t)) (iteratedDerivWithin (2 * (m + 1)) f (Icc a b))
    hab hN, trapezoidal_error, Finset.Ico_add_one_right_eq_Icc] at hem
  simp only [Function.comp_apply, div_mul_eq_mul_div _ _ (iteratedDerivWithin _ _ _ _),
    intervalIntegral.integral_div, mul_add_one] at hzR
  rw [smul_eq_mul] at hhN
  simp only [mul_add_one] at hem ⊢
  linear_combination hem + ((b - a) / N) ^ (2 * m + 2) * ((b - a) / N) * hzR +
    (bernoulli (2 * m + 2) : ℝ) / (2 * m + 2)! *
    ((b - a) / N) ^ (2 * m + 2) *
      iteratedDerivWithin (2 * m + 2) f (Icc a b) (a + z • ((b - a) / N)) * hhN

/-- **The trapezoidal rule for periodic integrands.** For `a < b`, `0 < N`, `h = (b - a) / N` and a
`(b - a)`-periodic `f` of class `C^{2m+2}` on `ℝ`, the boundary terms of the Euler–Maclaurin
expansion cancel: `T(h) - ∫_a^b f = B_{2m+2}/(2m+2)! h^{2m+2} (b - a) f^{(2m+2)}(ξ)` for some
`ξ ∈ (a, b)`. -/
theorem trapezoidal_sub_integral_of_periodic {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * m + 2 : ℕ) f) (hper : Function.Periodic f (b - a)) :
    ∃ ξ ∈ Ioo a b, trapezoidal_integral f N a b - ∫ x in a..b, f x =
      (bernoulli (2 * m + 2) : ℝ) / (2 * m + 2)! * ((b - a) / N) ^ (2 * m + 2) * (b - a) *
        iteratedDeriv (2 * m + 2) f ξ := by
  obtain ⟨ξ, hξ, heq⟩ := exists_compositeTrapezoid_eulerMaclaurin hab hN m hf.contDiffOn
  refine ⟨ξ, hξ, ?_⟩
  have hzero : ∀ l ∈ Finset.Icc 1 m, (bernoulli (2 * l) : ℝ) / (2 * l)! * ((b - a) / N) ^ (2 * l) *
      (iteratedDerivWithin (2 * l - 1) f (Icc a b) b -
        iteratedDerivWithin (2 * l - 1) f (Icc a b) a) = 0 := fun l hl ↦ by
    have hl' := (Finset.mem_Icc.mp hl).2
    rw [hper.iteratedDerivWithin_Icc_left_eq_right hab hf (by omega), sub_self, mul_zero]
  rw [heq, Finset.sum_eq_zero hzero, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    hf.contDiffAt (Ioo_subset_Icc_self hξ)]
  ring

/-- **The trapezoidal error for matching odd derivatives.** For `a ≤ b`, `m ≥ 1`, `0 < N`,
`h = (b - a) / N` and `f` of class `C^{2m}` on `[a, b]` whose odd derivatives
`f^{(1)}, f^{(3)}, …, f^{(2m-1)}` (taken within `[a, b]`) agree at `a` and at `b`,
`T(h) - ∫_a^b f = -h^{2m}/(2m)! ∫_a^b B_{2m}({(x - a)/h}) f^{(2m)}(x) dx`, where
`B_{2m}({u})` is the periodic Bernoulli function and `(x - a)/h = N (x - a)/(b - a)`. -/
theorem trapezoidal_error_eq_neg_integral_bernoulliFun_of_odd_deriv_eq {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (hf : ContDiffOn ℝ (2 * m : ℕ) f (Icc a b))
    (hodd : ∀ j < m, iteratedDerivWithin (2 * j + 1) f (Icc a b) a =
      iteratedDerivWithin (2 * j + 1) f (Icc a b) b) :
    trapezoidal_error f N a b = -(((b - a) / N) ^ (2 * m) / (2 * m)! *
      ∫ x in a..b, bernoulliFun (2 * m) (Int.fract (N * (x - a) / (b - a))) *
        iteratedDerivWithin (2 * m) f (Icc a b) x) := by
  have hFi : IntervalIntegrable (iteratedDerivWithin (2 * m) f (Icc a b)) volume a b :=
    hf.intervalIntegrable_iteratedDerivWithin_Icc le_rfl hab
  -- `∫_a^b f^{(2m)} = f^{(2m-1)}(b) - f^{(2m-1)}(a)` vanishes by the hypothesis for `j = m - 1`.
  have hFTC : ∫ x in a..b, iteratedDerivWithin (2 * m) f (Icc a b) x = 0 := by
    have h2m : 2 * m = 2 * (m - 1) + 1 + 1 := by omega
    rw [h2m, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hf.continuousOn_iteratedDerivWithin_Icc (by norm_cast; omega))
      (fun x hx ↦ hf.hasDerivAt_iteratedDerivWithin (by norm_cast; omega) (Icc_mem_nhds hx.1 hx.2))
      (h2m ▸ hFi), hodd (m - 1) (by omega), sub_self]
  have hmid : ∑ s ∈ Finset.Ico 1 m, (bernoulli (2 * s) : ℝ) / (2 * s)! * ((b - a) / N) ^ (2 * s) *
      (iteratedDerivWithin (2 * s - 1) f (Icc a b) b -
        iteratedDerivWithin (2 * s - 1) f (Icc a b) a) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rw [show 2 * s - 1 = 2 * (s - 1) + 1 by have := (Finset.mem_Ico.mp hs).1; omega,
        hodd (s - 1) (by have := (Finset.mem_Ico.mp hs).2; omega), sub_self, mul_zero]
  have hBi : IntervalIntegrable (fun x ↦ bernoulliFun (2 * m) (Int.fract (N * (x - a) / (b - a))) *
      iteratedDerivWithin (2 * m) f (Icc a b) x) volume a b :=
    have hm : Measurable fun x ↦ bernoulliFun (2 * m) (Int.fract (N * (x - a) / (b - a))) :=
      (continuous_bernoulliFun _).measurable.comp (measurable_fract.comp (by fun_prop))
    have hle (μ : Measure ℝ) : ∀ᵐ x ∂μ,
        ‖bernoulliFun (2 * m) (Int.fract (N * (x - a) / (b - a)))‖ ≤ |(bernoulli (2 * m) : ℝ)| :=
      Filter.Eventually.of_forall fun x ↦ abs_bernoulliFun_even_fract_le m _
    ⟨hFi.1.bdd_mul hm.aestronglyMeasurable (hle _), hFi.2.bdd_mul hm.aestronglyMeasurable (hle _)⟩
  rw [trapezoidal_error_eq_eulerMaclaurin hab hm hN hf, hmid, zero_add]
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (hFi.const_mul _) hBi, intervalIntegral.integral_const_mul,
    hFTC, mul_zero, zero_sub, mul_neg]

/-- **Trapezoidal error bound for matching odd derivatives.** For `a ≤ b`, `m ≥ 1`, `0 < N`,
`h = (b - a) / N` and `f` of class `C^{2m}` on `[a, b]` whose odd derivatives
`f^{(1)}, f^{(3)}, …, f^{(2m-1)}` (taken within `[a, b]`) agree at `a` and at `b`,
`|T(h) - ∫_a^b f| ≤ |B_{2m}|/(2m)! h^{2m} ∫_a^b |f^{(2m)}|`. This applies to one period of a
smooth periodic function. -/
theorem abs_trapezoidal_error_le_of_odd_deriv_eq {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (hf : ContDiffOn ℝ (2 * m : ℕ) f (Icc a b))
    (hodd : ∀ j < m, iteratedDerivWithin (2 * j + 1) f (Icc a b) a =
      iteratedDerivWithin (2 * j + 1) f (Icc a b) b) :
    |trapezoidal_error f N a b| ≤ |(bernoulli (2 * m) : ℝ)| / (2 * m)! * ((b - a) / N) ^ (2 * m) *
      ∫ x in a..b, |iteratedDerivWithin (2 * m) f (Icc a b) x| := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [trapezoidal_error_eq]
  have hh : 0 ≤ ((b - a) / N) ^ (2 * m) / (2 * m)! :=
    div_nonneg (pow_nonneg (div_nonneg (sub_pos.mpr hab).le (Nat.cast_nonneg N)) _)
      (Nat.cast_nonneg _)
  have hle : |∫ x in a..b, bernoulliFun (2 * m) (Int.fract (N * (x - a) / (b - a))) *
      iteratedDerivWithin (2 * m) f (Icc a b) x| ≤
      ∫ x in a..b, |(bernoulli (2 * m) : ℝ)| * |iteratedDerivWithin (2 * m) f (Icc a b) x| := by
    have hF := hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hab.le
      (Filter.Eventually.of_forall fun x _ ↦ ?_)
      ((continuousOn_const.mul hF.abs).intervalIntegrable_of_Icc hab.le)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_bernoulliFun_even_fract_le m _) (abs_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hle
  rw [trapezoidal_error_eq_neg_integral_bernoulliFun_of_odd_deriv_eq hab.le hm hN hf hodd,
    abs_neg, abs_mul, abs_of_nonneg hh]
  calc _ ≤ ((b - a) / N) ^ (2 * m) / (2 * m)! *
        (|(bernoulli (2 * m) : ℝ)| * ∫ x in a..b, |iteratedDerivWithin (2 * m) f (Icc a b) x|) :=
        mul_le_mul_of_nonneg_left hle hh
    _ = _ := by ring

/-- **Trapezoidal error bound for periodic integrands.** For `a ≤ b`, `m ≥ 1`, `0 < N`,
`h = (b - a) / N` and a `(b - a)`-periodic `f` of class `C^{2m}` on `ℝ`,
`|T(h) - ∫_a^b f| ≤ |B_{2m}|/(2m)! h^{2m} ∫_a^b |f^{(2m)}|`. -/
theorem abs_trapezoidal_error_le_of_periodic {a b : ℝ} (hab : a ≤ b) {m N : ℕ} (hm : 1 ≤ m)
    (hN : 0 < N) {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * m : ℕ) f)
    (hper : Function.Periodic f (b - a)) :
    |trapezoidal_error f N a b| ≤ |(bernoulli (2 * m) : ℝ)| / (2 * m)! * ((b - a) / N) ^ (2 * m) *
      ∫ x in a..b, |iteratedDeriv (2 * m) f x| := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [trapezoidal_error_eq]
  convert abs_trapezoidal_error_le_of_odd_deriv_eq hab.le hm hN hf.contDiffOn
    (fun j hj ↦ hper.iteratedDerivWithin_Icc_left_eq_right hab hf (by omega))
    using 2
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hab.le] at hx
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hf.contDiffAt hx]

end TauCeti
