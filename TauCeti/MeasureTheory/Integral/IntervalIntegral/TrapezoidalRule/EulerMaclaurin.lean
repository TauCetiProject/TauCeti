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
  rw [hzR, sum_Icc_intCast_eq hN] at hem
  exact ⟨z, hz, by linear_combination hem⟩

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
  have hmaps := mapsTo_add_smul_Icc hab.le hN
  have herr := trapezoidal_error_eq_mul_unit_mesh f a b hN
  set h := (b - a) / N with hh_def
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hN'
  have hhN : (N : ℝ) • h = b - a := by rw [smul_eq_mul, hh_def]; field_simp
  have hb : a + (N : ℝ) • h = b := by rw [hhN]; ring
  have hD {j : ℕ} (hj : j ≤ 2 * m + 2) {t : ℝ} (ht : t ∈ Icc 0 (N : ℝ)) :=
    hf.iteratedDerivWithin_comp_add_smul (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc hN') hmaps
      (k := j) (by exact_mod_cast hj) ht
  have hg : ContDiffOn ℝ (2 * m + 2 : ℕ) (fun t ↦ f (a + t • h)) (Icc 0 (N : ℝ)) :=
    hf.comp (by fun_prop) hmaps
  obtain ⟨z, hz, hquad⟩ := exists_trapezoid_natCast_eulerMaclaurin m hN hg
  refine ⟨a + z • h, ⟨?_, ?_⟩, ?_⟩
  · simpa using mul_pos hz.1 hh
  · rw [← hb]
    gcongr
    exact hz.2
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
  simp only [zero_smul, add_zero, hb] at hquad
  rw [hquad, add_sub_right_comm, add_sub_right_comm, sub_self, zero_add, mul_add, Finset.mul_sum,
    Finset.sum_congr rfl fun l hl ↦ hodd hl, hD le_rfl (Ioo_subset_Icc_self hz), smul_eq_mul,
    trapezoidal_error] at herr
  rw [← hhN, smul_eq_mul]
  linear_combination herr

/-- For `a < b` and a `(b - a)`-periodic `f` of class `C^n` on `ℝ`, the iterated derivatives of `f`
of order `k ≤ n` within `[a, b]` agree at `a` and at `b`. -/
private theorem iteratedDerivWithin_Icc_left_eq_right_of_periodic {a b : ℝ} (hab : a < b) {n : ℕ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (hper : Function.Periodic f (b - a)) {k : ℕ} (hk : k ≤ n) :
    iteratedDerivWithin k f (Icc a b) a = iteratedDerivWithin k f (Icc a b) b := by
  have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast hk)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hfk.contDiffAt
      (left_mem_Icc.mpr hab.le),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hfk.contDiffAt
      (right_mem_Icc.mpr hab.le), ← (hper.iteratedDeriv _) a, add_sub_cancel]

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
    rw [iteratedDerivWithin_Icc_left_eq_right_of_periodic hab hf hper (by omega), sub_self,
      mul_zero]
  rw [heq, Finset.sum_eq_zero hzero, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    hf.contDiffAt (Ioo_subset_Icc_self hξ)]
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
    have h2m : 2 * m = 2 * (m - 1) + 1 + 1 := by omega
    rw [hG, h2m, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hN'.le
      (hg.continuousOn_iteratedDerivWithin (by norm_cast; omega) hU)
      (fun x hx ↦ hg.hasDerivAt_iteratedDerivWithin (by norm_cast; omega) (Icc_mem_nhds hx.1 hx.2))
      (h2m ▸ hGi), hodd (m - 1) (by omega), sub_self]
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
  rw [hmid, hR, sum_Icc_intCast_eq hN] at hem
  simp only [smul_eq_mul] at hem
  linear_combination hem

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
  have hmaps := mapsTo_add_smul_Icc hab.le hN
  have herr := trapezoidal_error_eq_mul_unit_mesh f a b hN
  have hsub := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := (N : ℝ))
    (fun x ↦ bernoulliFun (2 * m) (Int.fract (N * (x - a) / (b - a))) *
      iteratedDerivWithin (2 * m) f (Icc a b) x) ((b - a) / N) a
  set h := (b - a) / N with hh_def
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : a + (N : ℝ) • h = b := by rw [smul_eq_mul, hh_def]; field_simp; ring
  have hD {j : ℕ} (hj : j ≤ 2 * m) {t : ℝ} (ht : t ∈ Icc 0 (N : ℝ)) :=
    hf.iteratedDerivWithin_comp_add_smul (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc hN') hmaps
      (k := j) (by exact_mod_cast hj) ht
  have hg : ContDiffOn ℝ (2 * m : ℕ) (fun t ↦ f (a + t • h)) (Icc 0 (N : ℝ)) :=
    hf.comp (by fun_prop) hmaps
  have hunit := trapezoid_natCast_sub_integral_of_odd_deriv_eq hm hN hg fun j hj ↦ by
    rw [hD (by omega) (left_mem_Icc.mpr hN'.le), hD (by omega) (right_mem_Icc.mpr hN'.le),
      zero_smul, add_zero, hb, hodd j hj]
  simp only [zero_smul, add_zero, hb] at hunit
  have hb' : a + h * N = b := by rw [mul_comm, ← smul_eq_mul, hb]
  simp only [mul_zero, add_zero, hb', smul_eq_mul] at hsub
  rw [herr, hunit, ← hsub, mul_neg, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hN'.le] at ht
  have ht' : (N : ℝ) * (a + h * t - a) / (b - a) = t := by
    rw [add_sub_cancel_left, hh_def]
    field_simp
  rw [hD le_rfl ht]
  simp only [ht', smul_eq_mul, mul_comm t h]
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
    (fun j hj ↦ iteratedDerivWithin_Icc_left_eq_right_of_periodic hab hf hper (by omega))
    using 2
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hab.le] at hx
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hf.contDiffAt hx]

end TauCeti
