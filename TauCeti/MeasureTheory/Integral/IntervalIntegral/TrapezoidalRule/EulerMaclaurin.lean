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
    (by omega) (by simpa [mul_add] using hg)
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
    have hpow : h ^ (2 * l) = h ^ (2 * l - 1) * h := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hD (by omega) (right_mem_Icc.mpr hN'.le), hD (by omega) (left_mem_Icc.mpr hN'.le), hb,
      zero_smul, add_zero, smul_eq_mul, smul_eq_mul, ← mul_sub, hpow]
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


/-- On the unit mesh of `[0, N]`, for `g` of class `C^{2m}`, `m ≥ 1`, whose odd derivatives of
order at most `2m - 1` agree at `0` and `N`, the trapezoidal sum minus the integral is
`-∫_0^N B_{2m}({x})/(2m)! g^{(2m)}(x) dx`. -/
private theorem trapezoid_natCast_sub_integral_of_odd_deriv_eq {g : ℝ → ℝ} {m N : ℕ}
    (hm : 1 ≤ m) (hN : 0 < N) (hg : ContDiffOn ℝ (2 * m : ℕ) g (Icc 0 (N : ℝ)))
    (hodd : ∀ j < m, iteratedDerivWithin (2 * j + 1) g (Icc 0 (N : ℝ)) 0 =
      iteratedDerivWithin (2 * j + 1) g (Icc 0 (N : ℝ)) N) :
    (g 0 + g N) / 2 + ∑ k ∈ Finset.range (N - 1), g (k + 1) - ∫ x in (0 : ℝ)..N, g x =
      -∫ x in (0 : ℝ)..N, bernoulliFun (2 * m) (Int.fract x) / (2 * m)! *
        iteratedDerivWithin (2 * m) g (Icc 0 (N : ℝ)) x := by
  set G := iteratedDerivWithin (2 * m) g (Icc 0 (N : ℝ)) with hG
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hU := uniqueDiffOn_Icc hN'
  have hGi : IntervalIntegrable G volume 0 N :=
    (hg.continuousOn_iteratedDerivWithin le_rfl hU).intervalIntegrable_of_Icc hN'.le
  -- `∫_0^N g^{(2m)} = g^{(2m-1)}(N) - g^{(2m-1)}(0)` vanishes by the hypothesis for `j = m - 1`
  have hFTC : ∫ x in (0 : ℝ)..N, G x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hN'.le
      (hg.continuousOn_iteratedDerivWithin (m := 2 * m - 1) (by norm_cast; omega) hU)
      (fun x hx ↦ ?_) hGi,
      show 2 * m - 1 = 2 * (m - 1) + 1 by omega, hodd (m - 1) (by omega), sub_self]
    have hx' : Icc 0 (N : ℝ) ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    have hd := hg.differentiableOn_iteratedDerivWithin (m := 2 * m - 1) (by norm_cast; omega) hU
      x (Ioo_subset_Icc_self hx)
    rw [hG, show 2 * m = 2 * m - 1 + 1 by omega, iteratedDerivWithin_succ,
      derivWithin_of_mem_nhds hx']
    exact (hd.differentiableAt hx').hasDerivAt
  have hBG : IntervalIntegrable (fun x ↦ bernoulliFun (2 * m) (Int.fract x) / (2 * m)! * G x)
      volume 0 N := by
    convert (hGi.bernoulliFun_fract_smul (2 * m)).const_mul ((2 * m)! : ℝ)⁻¹ using 1
    ext x
    simp only [smul_eq_mul]
    ring
  have hR : ∫ x in (0 : ℝ)..N, ((bernoulli (2 * m) - bernoulliFun (2 * m) (Int.fract x)) /
      (2 * m)! : ℝ) • G x =
      -∫ x in (0 : ℝ)..N, bernoulliFun (2 * m) (Int.fract x) / (2 * m)! * G x := by
    have h := intervalIntegral.integral_sub (hGi.const_mul ((bernoulli (2 * m) : ℝ) / (2 * m)!))
      hBG
    rw [intervalIntegral.integral_const_mul, hFTC, mul_zero, zero_sub] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp only [smul_eq_mul]; ring
  have hmid : ∑ s ∈ Finset.Ico 1 m, (bernoulli (2 * s) / (2 * s)! : ℝ) •
      (iteratedDerivWithin (2 * s - 1) g (Icc 0 (N : ℝ)) N -
        iteratedDerivWithin (2 * s - 1) g (Icc 0 (N : ℝ)) 0) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rw [show 2 * s - 1 = 2 * (s - 1) + 1 by have := (Finset.mem_Ico.mp hs).1; omega,
        hodd (s - 1) (by have := (Finset.mem_Ico.mp hs).2; omega), sub_self, smul_zero]
  have hem := sum_Icc_eq_eulerMaclaurin (f := g) (a := 0) (n := N) (by positivity) hm
    (by simpa using hg)
  simp only [Int.cast_zero, Int.cast_natCast] at hem
  rw [hmid, hR] at hem
  -- pass from the integer interval `[0, N]` to the trapezoidal sum
  have hmap : (Finset.Icc 0 N).map Nat.castEmbedding = Finset.Icc (0 : ℤ) N := by
    simpa [← Finset.coe_inj] using Nat.image_cast_int_Icc 0 N
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [← hmap, Finset.sum_map, ← Finset.Ico_add_one_right_eq_Icc, ← Finset.range_eq_Ico,
    Finset.sum_range_succ, Finset.sum_range_succ'] at hem
  simp only [Nat.castEmbedding_apply, smul_eq_mul] at hem
  push_cast at hem ⊢
  linear_combination hem

/-- The trapezoidal error for matching odd derivatives, with the remainder integral written on the
unit mesh of `[0, N]`: for `a < b` and `h = (b - a) / N`, `T(h) - ∫_a^b f` is
`-h ∫_0^N B_{2m}({t})/(2m)! h^{2m} f^{(2m)}(a + t h) dt`. -/
private theorem trapezoidal_error_eq_neg_mul_integral_of_odd_deriv_eq {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (hf : ContDiffOn ℝ (2 * m : ℕ) f (Icc a b))
    (hodd : ∀ j < m, iteratedDerivWithin (2 * j + 1) f (Icc a b) a =
      iteratedDerivWithin (2 * j + 1) f (Icc a b) b) :
    trapezoidal_error f N a b = -((b - a) / N * ∫ t in (0 : ℝ)..N,
      bernoulliFun (2 * m) (Int.fract t) / (2 * m)! *
        (((b - a) / N) ^ (2 * m) *
          iteratedDerivWithin (2 * m) f (Icc a b) (a + (b - a) / N * t))) := by
  set h := (b - a) / N with hh_def
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hN'
  have hb : a + (N : ℝ) • h = b := by rw [smul_eq_mul, hh_def]; field_simp; ring
  have hmaps : MapsTo (fun t : ℝ ↦ a + t • h) (Icc 0 (N : ℝ)) (Icc a b) := fun t ht ↦
    ⟨le_add_of_nonneg_right (smul_nonneg ht.1 hh.le),
      hb ▸ add_le_add_right (smul_le_smul_of_nonneg_right ht.2 hh.le) a⟩
  have hg : ContDiffOn ℝ (2 * m : ℕ) (fun t ↦ f (a + t • h)) (Icc 0 (N : ℝ)) :=
    hf.comp (by fun_prop) hmaps
  have hD {j : ℕ} (hj : j ≤ 2 * m) {t : ℝ} (ht : t ∈ Icc 0 (N : ℝ)) :=
    hf.iteratedDerivWithin_comp_add_smul (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc hN') hmaps
      (k := j) (by exact_mod_cast hj) ht
  have hodd' (j : ℕ) (hj : j < m) :
      iteratedDerivWithin (2 * j + 1) (fun t ↦ f (a + t • h)) (Icc 0 (N : ℝ)) 0 =
        iteratedDerivWithin (2 * j + 1) (fun t ↦ f (a + t • h)) (Icc 0 (N : ℝ)) N := by
    rw [hD (by omega) (left_mem_Icc.mpr hN'.le), hD (by omega) (right_mem_Icc.mpr hN'.le),
      zero_smul, add_zero, hb, hodd j hj]
  have hunit := trapezoid_natCast_sub_integral_of_odd_deriv_eq hm hN hg hodd'
  have hint : h * ∫ t in (0 : ℝ)..N, f (a + t • h) = ∫ x in a..b, f x := by
    have hb' : a + h * N = b := by rw [mul_comm, ← smul_eq_mul, hb]
    simpa only [smul_eq_mul, mul_comm _ h, mul_zero, add_zero, hb'] using
      intervalIntegral.smul_integral_comp_add_mul f (a := 0) (b := (N : ℝ)) h a
  have hnode (k : ℕ) : f (a + (k + 1) * (b - a) / N) = f (a + ((k : ℝ) + 1) • h) := by
    rw [smul_eq_mul, hh_def, mul_div_assoc]
  have hrem : ∫ t in (0 : ℝ)..N, bernoulliFun (2 * m) (Int.fract t) / (2 * m)! *
      iteratedDerivWithin (2 * m) (fun t ↦ f (a + t • h)) (Icc 0 (N : ℝ)) t =
      ∫ t in (0 : ℝ)..N, bernoulliFun (2 * m) (Int.fract t) / (2 * m)! *
        (h ^ (2 * m) * iteratedDerivWithin (2 * m) f (Icc a b) (a + h * t)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hN'.le] at ht
      rw [hD le_rfl ht, smul_eq_mul, smul_eq_mul, mul_comm t h]
  simp only [zero_smul, add_zero, hb] at hunit
  rw [trapezoidal_error, trapezoidal_integral, Finset.sum_congr rfl fun k _ ↦ hnode k, ← hh_def,
    ← hint, ← mul_sub, hunit, hrem, mul_neg]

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
  rcases hab.eq_or_lt with rfl | hab
  · simp [trapezoidal_error_eq]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hsub := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := (N : ℝ))
    (fun x ↦ bernoulliFun (2 * m) (Int.fract (N * (x - a) / (b - a))) *
      iteratedDerivWithin (2 * m) f (Icc a b) x) ((b - a) / N) a
  have hend : a + (b - a) / N * N = b := by field_simp; ring
  simp only [mul_zero, add_zero, hend, smul_eq_mul] at hsub
  rw [trapezoidal_error_eq_neg_mul_integral_of_odd_deriv_eq hab hm hN hf hodd, ← hsub,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have ht : (N : ℝ) * (a + (b - a) / N * t - a) / (b - a) = t := by
    rw [add_sub_cancel_left]
    field_simp
  simp only [ht]
  ring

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
  set h := (b - a) / N with hh_def
  set F := iteratedDerivWithin (2 * m) f (Icc a b)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hN'
  have hend : a + h * N = b := by rw [hh_def]; field_simp; ring
  have hmaps : MapsTo (fun t : ℝ ↦ a + h * t) (Icc 0 (N : ℝ)) (Icc a b) := fun t ht ↦
    ⟨le_add_of_nonneg_right (mul_nonneg hh.le ht.1),
      by rw [← hend]; dsimp only; gcongr; exact ht.2⟩
  have hF : ContinuousOn (fun t ↦ F (a + h * t)) (Icc 0 (N : ℝ)) :=
    (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).comp (by fun_prop) hmaps
  have hFi : IntervalIntegrable (fun t ↦ h ^ (2 * m) * F (a + h * t)) volume 0 N :=
    (continuousOn_const.mul hF).intervalIntegrable_of_Icc hN'.le
  have hKi : IntervalIntegrable (fun t ↦ bernoulliFun (2 * m) (Int.fract t) / (2 * m)! *
      (h ^ (2 * m) * F (a + h * t))) volume 0 N := by
    convert (hFi.bernoulliFun_fract_smul (2 * m)).const_mul ((2 * m)! : ℝ)⁻¹ using 1
    ext t
    simp only [smul_eq_mul]
    ring
  have hle : |∫ t in (0 : ℝ)..N, bernoulliFun (2 * m) (Int.fract t) / (2 * m)! *
      (h ^ (2 * m) * F (a + h * t))| ≤
      ∫ t in (0 : ℝ)..N,
        |(bernoulli (2 * m) : ℝ)| / (2 * m)! * (h ^ (2 * m) * |F (a + h * t)|) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hN'.le).trans
      (intervalIntegral.integral_mono_on hN'.le hKi.abs
        ((continuousOn_const.mul (continuousOn_const.mul hF.abs)).intervalIntegrable_of_Icc
          hN'.le) fun t _ ↦ ?_)
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h ^ (2 * m)),
      Nat.abs_cast]
    gcongr ?_ / _ * _
    exact abs_bernoulliFun_even_fract_le m t
  have hsub := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := (N : ℝ))
    (fun x ↦ |F x|) h a
  simp only [mul_zero, add_zero, hend, smul_eq_mul] at hsub
  rw [trapezoidal_error_eq_neg_mul_integral_of_odd_deriv_eq hab hm hN hf hodd, abs_neg, abs_mul,
    abs_of_pos hh, ← hsub]
  calc _ ≤ h * ∫ t in (0 : ℝ)..N,
        |(bernoulli (2 * m) : ℝ)| / (2 * m)! * (h ^ (2 * m) * |F (a + h * t)|) :=
        mul_le_mul_of_nonneg_left hle hh.le
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring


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
  have hderiv {k : ℕ} (hk : k ≤ 2 * m) {x : ℝ} (hx : x ∈ Icc a b) :
      iteratedDerivWithin k f (Icc a b) x = iteratedDeriv k f x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.contDiffAt.of_le (by exact_mod_cast hk)) hx
  have hodd (j : ℕ) (hj : j < m) : iteratedDerivWithin (2 * j + 1) f (Icc a b) a =
      iteratedDerivWithin (2 * j + 1) f (Icc a b) b := by
    rw [hderiv (by omega) (left_mem_Icc.mpr hab.le), hderiv (by omega) (right_mem_Icc.mpr hab.le),
      ← (hper.iteratedDeriv _) a, add_sub_cancel]
  convert abs_trapezoidal_error_le_of_odd_deriv_eq hab.le hm hN hf.contDiffOn hodd using 2
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hab.le] at hx
  rw [hderiv le_rfl hx]

end TauCeti
