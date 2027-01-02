/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Level sets of the complex cosine and shifted sine

`Complex.exists_sphere_sin_pi_mul_sub_ne_zero` gives arbitrarily small circles about any center
avoiding the zeros of a shifted sine.

The complex cosine is surjective, and it takes each value `c` at a point `θ` with
`0 ≤ Re θ ≤ π` (`Complex.exists_cos_eq_re_mem_Icc`). Since `cos x = cos y` exactly when
`y = 2kπ ± x` for some `k ∈ ℤ`, the solutions `ν` of `cos πν = c` are then `±ν₀ + 2n`, `n ∈ ℤ`,
with `ν₀ = θ / π` and `0 ≤ Re ν₀ ≤ 1` (`Complex.exists_re_mem_Icc_forall_cos_pi_mul_eq_iff`).
The derivative `-π sin πν` of `ν ↦ cos πν - c` vanishes exactly at the integers, and its second
derivative `-π² cos πν` vanishes at none of them, so a solution `ν` of `cos πν = c` is a simple
zero of `ν ↦ cos πν - c` if `ν ∉ ℤ` and a double zero if `ν ∈ ℤ`.

## Main results

* `Complex.exists_cos_eq_re_mem_Icc`: every `c ∈ ℂ` is `cos θ` for some `θ` with
  `0 ≤ Re θ ≤ π`.
* `Complex.exists_re_mem_Icc_forall_cos_pi_mul_eq_iff`: the solutions of `cos πν = c` are the
  numbers `±ν₀ + 2n`, `n ∈ ℤ`, for some `ν₀` with `0 ≤ Re ν₀ ≤ 1`.
* `Complex.analyticOrderAt_cos_pi_mul_sub_of_forall_ne`,
  `Complex.analyticOrderAt_cos_pi_mul_sub_intCast`: a solution `ν` of `cos πν = c` is a zero of
  order `1` of `ν ↦ cos πν - c` if `ν` is not an integer, and of order `2` if it is.

## References

The description of the solutions of `cos πν = c` follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/Mathieu/Properties/FloquetExponents.lean`
(`DLMF.Mathieu.isMathieuCharExp_iff`, `re_arccosPrincipal_mathieuWI_div_pi_mem`,
`isMathieuCharExp_double_iff`), where `c = w_I(π; a, q)` for Mathieu's equation and `ν₀` is given
by a principal arccosine.
-/

public section

open Set
open scoped Real

namespace Complex

/-- The normalized sine `sin (π c) / π` vanishes exactly at the integers. -/
theorem sin_pi_mul_div_pi_ne_zero_iff {c : ℂ} :
    sin (π * c) / π ≠ 0 ↔ ∀ n : ℤ, c ≠ n := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [ne_eq, div_eq_zero_iff, hπ, or_false, sin_eq_zero_iff, not_exists]
  exact forall_congr' fun n => not_congr (by rw [mul_comm, mul_left_inj' hπ])

/-- Every complex number is the cosine of a number with real part in `[0, π]`. -/
theorem exists_cos_eq_re_mem_Icc (c : ℂ) : ∃ θ : ℂ, cos θ = c ∧ θ.re ∈ Icc 0 π := by
  obtain ⟨z, rfl⟩ := cos_surjective c
  set k : ℤ := round (z.re / (2 * π))
  have hre : (z - k * (2 * π)).re = 2 * π * (z.re / (2 * π) - k) := by
    simp only [sub_re, mul_re, intCast_re, re_ofNat, ofReal_re, intCast_im, im_ofNat, ofReal_im,
      mul_zero, sub_zero, zero_mul]
    field_simp
  have habs : |(z - k * (2 * π)).re| ≤ π := by
    rw [hre, abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [abs_sub_round (z.re / (2 * π)), Real.pi_pos]
  obtain ⟨hlo, hhi⟩ := abs_le.1 habs
  rcases le_total 0 (z - k * (2 * π)).re with h | h
  · exact ⟨z - k * (2 * π), cos_sub_int_mul_two_pi z k, h, hhi⟩
  · refine ⟨-(z - k * (2 * π)), by rw [cos_neg, cos_sub_int_mul_two_pi], ?_, ?_⟩ <;>
      simp only [neg_re] <;> linarith

/-- **The level sets of the complex cosine.** For every `c ∈ ℂ` there is `ν₀` with
`0 ≤ Re ν₀ ≤ 1` such that the solutions of `cos πν = c` are exactly the numbers `ν₀ + 2n` and
`-ν₀ + 2n` with `n ∈ ℤ`. -/
theorem exists_re_mem_Icc_forall_cos_pi_mul_eq_iff (c : ℂ) :
    ∃ ν₀ : ℂ, ν₀.re ∈ Icc 0 1 ∧ ∀ ν : ℂ,
      cos (π * ν) = c ↔ ∃ n : ℤ, ν = ν₀ + 2 * n ∨ ν = -ν₀ + 2 * n := by
  obtain ⟨θ, rfl, h0, h1⟩ := exists_cos_eq_re_mem_Icc c
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨θ / π, ⟨?_, ?_⟩, fun ν ↦ ?_⟩
  · rw [div_ofReal_re]
    exact div_nonneg h0 Real.pi_pos.le
  · rw [div_ofReal_re, div_le_one Real.pi_pos]
    exact h1
  · rw [eq_comm, cos_eq_cos_iff]
    refine exists_congr fun n ↦ or_congr ?_ ?_ <;>
      constructor <;> intro h
    · field_simp
      linear_combination h
    · rw [h]
      field_simp
      ring
    · field_simp
      linear_combination h
    · rw [h]
      field_simp
      ring

/-- The derivative of `ν ↦ cos πν - c` is `ν ↦ -π sin πν`. -/
theorem deriv_cos_pi_mul_sub (c : ℂ) :
    deriv (fun z : ℂ ↦ cos (π * z) - c) = fun z ↦ -(π * sin (π * z)) := by
  funext z
  have h := ((hasDerivAt_id' z).const_mul (π : ℂ)).ccos.sub_const c
  rw [h.deriv]
  ring

/-- A solution `ν ∉ ℤ` of `cos πν = c` is a simple zero of `ν ↦ cos πν - c`. -/
theorem analyticOrderAt_cos_pi_mul_sub_of_forall_ne {c ν : ℂ} (hν : cos (π * ν) = c)
    (hne : ∀ n : ℤ, ν ≠ n) : analyticOrderAt (fun z : ℂ ↦ cos (π * z) - c) ν = 1 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by fun_prop)
    (sub_eq_zero.2 hν) ?_
  rw [deriv_cos_pi_mul_sub, neg_ne_zero]
  refine mul_ne_zero hπ fun hs ↦ ?_
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
  exact hne n (mul_left_cancel₀ hπ (hn.trans (mul_comm _ _)))

/-- An integer solution `n` of `cos πn = c` is a double zero of `ν ↦ cos πν - c`. -/
theorem analyticOrderAt_cos_pi_mul_sub_intCast {c : ℂ} {n : ℤ} (hn : cos (π * n) = c) :
    analyticOrderAt (fun z : ℂ ↦ cos (π * z) - c) n = 2 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsin : sin (π * n) = 0 := sin_eq_zero_iff.2 ⟨n, mul_comm _ _⟩
  have hcos : cos (π * n) ≠ 0 := fun h ↦ by
    simpa [h, hsin] using sin_sq_add_cos_sq (π * (n : ℂ))
  have hd : deriv (fun z : ℂ ↦ -(π * sin (π * z))) n ≠ 0 := by
    have h : HasDerivAt (fun z : ℂ ↦ -(π * sin (π * z))) (-(π * (cos (π * n) * (π * 1)))) n :=
      (((hasDerivAt_id' (n : ℂ)).const_mul (π : ℂ)).csin.const_mul (π : ℂ)).neg
    rw [h.deriv]
    simp [hπ, hcos]
  have h1 : analyticOrderAt (deriv fun z : ℂ ↦ cos (π * z) - c) n = 1 := by
    rw [deriv_cos_pi_mul_sub]
    exact AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by fun_prop)
      (by simp [hsin]) hd
  have h2 := AnalyticAt.analyticOrderAt_deriv_add_one
    (f := fun z : ℂ ↦ cos (π * z) - c) (x := n) (by fun_prop)
  simp only [hn, sub_self, sub_zero, h1] at h2
  rw [← h2]
  norm_num

/-- A solution of `cos πν = c` is a double zero of `ν ↦ cos πν - c` exactly when
`ν` is an integer. -/
theorem analyticOrderAt_cos_pi_mul_sub_eq_two_iff {c ν : ℂ} (hν : cos (π * ν) = c) :
    analyticOrderAt (fun z : ℂ ↦ cos (π * z) - c) ν = 2 ↔ ∃ n : ℤ, ν = n := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · by_contra hne
    rw [analyticOrderAt_cos_pi_mul_sub_of_forall_ne hν fun n hn ↦ hne ⟨n, hn⟩] at h
    exact absurd h (by decide)
  · subst hn
    exact analyticOrderAt_cos_pi_mul_sub_intCast hν

/-- Every center admits circles of arbitrarily small positive radius avoiding all integer
translates of `d`. -/
theorem exists_sphere_sin_pi_mul_sub_ne_zero (d c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Set.Ioo 0 ε, ∀ c' ∈ Metric.sphere c r, sin (π * (c' - d)) ≠ 0 := by
  obtain ⟨r, hr, hr₀, hrε⟩ := ((Set.countable_range fun n : ℤ => dist (d + n) c).dense_compl
    ℝ).exists_between hε
  refine ⟨r, ⟨hr₀, hrε⟩, fun c' hc' hs => hr ?_⟩
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp hs
  refine ⟨n, ?_⟩
  rw [← Metric.mem_sphere.mp hc']
  simp only
  congr 1
  apply mul_left_cancel₀ (show (π : ℂ) ≠ 0 by simp)
  linear_combination -hn

private theorem natAbs_cast_sq (k : ℤ) : (k.natAbs : ℂ) ^ 2 = (k : ℂ) ^ 2 := by
  simpa only [Int.cast_natCast, Nat.cast_pow, Int.cast_pow] using
    congrArg (Int.cast : ℤ → ℂ) (Int.natAbs_sq k)

/-- If `sin (sπ/2) = 0`, then `s²` is the square of an even natural number. -/
theorem exists_sq_eq_of_sin_mul_pi_div_two_eq_zero {s : ℂ} (h : Complex.sin (s * (π / 2)) = 0) :
    ∃ m : ℕ, s ^ 2 = ((2 * m : ℕ) : ℂ) ^ 2 := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  have hs : s = 2 * k := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    exact mul_right_cancel₀ hpi (by linear_combination 2 * hk)
  refine ⟨k.natAbs, ?_⟩
  rw [hs, Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_pow, natAbs_cast_sq]

/-- If `cos (sπ/2) = 0`, then `s²` is the square of an odd natural number. -/
theorem exists_sq_eq_of_cos_mul_pi_div_two_eq_zero {s : ℂ} (h : Complex.cos (s * (π / 2)) = 0) :
    ∃ m : ℕ, s ^ 2 = ((2 * m + 1 : ℕ) : ℂ) ^ 2 := by
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h
  have hs : s = (2 * k + 1 : ℤ) := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    exact mul_right_cancel₀ hpi (by linear_combination 2 * hk)
  obtain ⟨m, hm⟩ : ∃ m, (2 * k + 1).natAbs = 2 * m + 1 := ⟨(2 * k + 1).natAbs / 2, by omega⟩
  exact ⟨m, by rw [hs, ← hm, natAbs_cast_sq]⟩

/-- The only zero of sine in the open strip `|Re z| < π` is the origin. -/
theorem sin_ne_zero_of_abs_re_lt {z : ℂ} (hz : |z.re| < π) (hz₀ : z ≠ 0) : sin z ≠ 0 := by
  intro hs
  obtain ⟨n, rfl⟩ := sin_eq_zero_iff.mp hs
  have hn : n ≠ 0 := by rintro rfl; simp at hz₀
  have h : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  simp only [mul_re, intCast_re, ofReal_re, intCast_im, zero_mul, sub_zero, abs_mul,
    abs_of_pos Real.pi_pos] at hz
  exact hz.not_ge (le_mul_of_one_le_left Real.pi_pos.le h)

end Complex
