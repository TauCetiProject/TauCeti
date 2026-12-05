/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.HalfPlaneIdentity
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.Complex.Periodic.Carlson
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegerTranslates
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Dougall's bilateral sum

Dougall's bilateral summation (DLMF 15.4.25; G. E. Andrews, R. Askey and R. Roy, *Special
Functions*, Theorem 2.8.2): for `a, b ∉ ℤ` and `Re(c + d - a - b) > 1`,

`∑_{n ∈ ℤ} Γ(a + n) Γ(b + n) / (Γ(c + n) Γ(d + n))
  = π² / (sin (π a) sin (π b)) · Γ(c + d - a - b - 1) / (Γ(c - a) Γ(d - a) Γ(c - b) Γ(d - b))`,

with the reciprocal Gamma factors read as entire functions, so that `c` and `d` are arbitrary.

The proof is the one of Andrews–Askey–Roy, in the variable `d` for fixed `a`, `b`, `c`:

* the terms are `O(|n|^{Re(a + b - c - d)})` as `n → ±∞`, uniformly on vertical strips up to a
  factor `(1 + |Im d|)^K e^{π |Im d|}`, so the series converges absolutely and locally uniformly on
  `Re(c + d - a - b) > 1` and is holomorphic in `d` there;
* both sides satisfy the same first-order recurrence under `d ↦ d + 1` (a telescoping identity
  for the terms);
* at an integer `d = m` the terms with `m + n ≤ 0` vanish and the series is a regularized Gauss
  series at `1`, summed by Gauss's theorem;
* the series times `Γ(d - a) Γ(d - b) / Γ(c + d - a - b - 1)`, minus its expected value, is
  `1`-periodic on a right half-plane, vanishes at the integers and grows like `e^{π |Im d| / 2}`
  on vertical strips, so it vanishes by the periodic form of Carlson's theorem
  (`TauCeti.Periodic.eqOn_zero_of_periodic_of_norm_le`); the identity theorem extends the equality
  to the whole half-plane of convergence.

## Main definitions

* `Complex.dougallTerm a b c d n`: the term `Γ(a + n) Γ(b + n) Γ(c + n)⁻¹ Γ(d + n)⁻¹`.

## Main results

* `Complex.exists_norm_dougallTerm_le`: a summable majorant, uniform on vertical strips.
* `Complex.summable_dougallTerm`, `Complex.differentiableOn_tsum_dougallTerm`: absolute
  convergence and holomorphy in `d`.
* `Complex.mul_dougallTerm_add_one_sub_mul_dougallTerm`, `Complex.mul_tsum_dougallTerm_add_one`,
  `Complex.tsum_dougallTerm_add_one_mul`: the recurrence in `d`, and the periodicity of the
  normalized sum.
* `Complex.dougallTerm_intCast_eq_zero`, `Complex.hasSum_dougallTerm_intCast`: the sum at an
  integer `d`.
* `Complex.hasSum_dougall`: Dougall's bilateral sum.

The proofs are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Hypergeometric/Identities/Dougall.lean` (`DougallSeries.summable_term`,
`DougallSeries.differentiableOn_tsum`, `DougallSeries.term_recurrence`,
`DougallSeries.tsum_recurrence`, `DougallSeries.tsum_at_int`, `DougallSeries.tsum_eq_of_not_int`),
with the integer values taken from the regularized Gauss sum, which removes the source's
restriction `c ∉ ℤ`.
-/

public section

open Filter Set
open scoped Real Topology

namespace Complex

/-- The `n`-th term `Γ(a + n) Γ(b + n) Γ(c + n)⁻¹ Γ(d + n)⁻¹` of Dougall's bilateral series. -/
noncomputable def dougallTerm (a b c d : ℂ) (n : ℤ) : ℂ :=
  Gamma (a + n) * Gamma (b + n) * (Gamma (c + n))⁻¹ * (Gamma (d + n))⁻¹

/-- Unfolding lemma for `Complex.dougallTerm`. -/
theorem dougallTerm_def (a b c d : ℂ) (n : ℤ) :
    dougallTerm a b c d n =
      Gamma (a + n) * Gamma (b + n) * (Gamma (c + n))⁻¹ * (Gamma (d + n))⁻¹ := (rfl)

/-- Dougall's terms are symmetric in the two denominator parameters. -/
theorem dougallTerm_comm (a b c d : ℂ) (n : ℤ) : dougallTerm a b c d n = dougallTerm a b d c n := by
  simp only [dougallTerm_def]
  ring

variable {a b c : ℂ}

/-- The weight bounding `1 / Γ(d + n)` uniformly on the strip `x₁ ≤ Re d ≤ x₁ + 1`: the ratio
`Γ(x₁ + N) / Γ(x₁ + n)` for `n ≥ N`, the reflected value `Γ(1 - x₁ - n) / π` for `n ≤ -N`, and `1`
in between. -/
private noncomputable def invGammaWeight (x₁ : ℝ) (N : ℕ) (n : ℤ) : ℝ :=
  if (N : ℤ) ≤ n then Real.Gamma (x₁ + N) / Real.Gamma (x₁ + n)
  else if n ≤ -N then Real.Gamma (1 - x₁ - n) / π else 1

private theorem invGammaWeight_nonneg {x₁ : ℝ} {N : ℕ} (hN₁ : 0 < x₁ + N) (hN₂ : x₁ + 2 ≤ N)
    (n : ℤ) : 0 ≤ invGammaWeight x₁ N n := by
  unfold invGammaWeight
  split_ifs with h₁ h₂
  · have : (N : ℝ) ≤ n := by exact_mod_cast h₁
    exact div_nonneg (Real.Gamma_pos_of_pos hN₁).le (Real.Gamma_pos_of_pos (by linarith)).le
  · have : (n : ℝ) ≤ -N := by exact_mod_cast h₂
    exact div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le Real.pi_pos.le
  · exact zero_le_one

/-- A uniform bound for `1 / Γ(d + n)`, `n ∈ ℤ`, on the strip `x₁ ≤ Re d ≤ x₁ + 1`. -/
private theorem exists_norm_inv_Gamma_add_intCast_le {x₁ : ℝ} {N : ℕ} (hN₁ : 0 < x₁ + N)
    (hN₂ : x₁ + 2 ≤ N) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ d : ℂ, d.re ∈ Icc x₁ (x₁ + 1) → ∀ n : ℤ,
      ‖(Gamma (d + n))⁻¹‖ ≤
        C * (1 + |d.im|) ^ K * Real.exp (π * |d.im|) * invGammaWeight x₁ N n := by
  obtain ⟨C₀, hC₀, hC⟩ := TauCeti.exists_norm_inv_Gamma_vertical_strip_le (x₁ - N) (x₁ + 1 + N)
  refine ⟨max C₀ 1, N + 1 / 2 - x₁, by positivity, by linarith, fun d hd n => ?_⟩
  have hE : Real.exp ((π / 2) * |d.im|) ≤ Real.exp (π * |d.im|) :=
    Real.exp_le_exp.2 (by nlinarith [abs_nonneg d.im, Real.pi_pos])
  have hP : 1 ≤ (1 + |d.im|) ^ (N + 1 / 2 - x₁) :=
    Real.one_le_rpow (by linarith [abs_nonneg d.im]) (by linarith)
  -- the bound of `1 / Γ` on the wide strip `x₁ - N ≤ Re s ≤ x₁ + 1 + N`
  have hmid : ∀ s : ℂ, s.re ∈ Icc (x₁ - N) (x₁ + 1 + N) → s.im = d.im →
      ‖(Gamma s)⁻¹‖ ≤ max C₀ 1 * (1 + |d.im|) ^ (N + 1 / 2 - x₁) * Real.exp (π * |d.im|) := by
    intro s hs him
    refine (hC s hs).trans ?_
    rw [him]
    gcongr ?_ * ?_ * ?_
    · exact le_max_left _ _
    · exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg d.im]) (by linarith [hs.1])
  unfold invGammaWeight
  split_ifs with h₁ h₂
  · -- `n ≥ N`: compare with `Γ(x₁ + n)`
    have hG := norm_inv_Gamma_add_intCast_le (s := d) (N := N) (by exact_mod_cast hN₁) hd.1 h₁
    rw [Int.cast_natCast, Int.cast_natCast] at hG
    have hn : (N : ℝ) ≤ n := by exact_mod_cast h₁
    refine hG.trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.Gamma_pos_of_pos hN₁).le
      (Real.Gamma_pos_of_pos (by linarith)).le))
    exact hmid _ (by rw [add_re, natCast_re]; constructor <;> linarith [hd.1, hd.2])
      (by rw [add_im, natCast_im, add_zero])
  · -- `n ≤ -N`: the reflection formula
    have hn : (n : ℝ) ≤ -N := by exact_mod_cast h₂
    refine (norm_inv_Gamma_le_of_re_lt_one (by rw [add_re, intCast_re]; linarith [hd.2])).trans ?_
    have hmono : Real.Gamma (1 - (d + n).re) ≤ Real.Gamma (1 - x₁ - n) := by
      simp only [add_re, intCast_re]
      exact Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.2 (by linarith [hd.2]))
        (mem_Ici.2 (by linarith))
        (by linarith [hd.1])
    have hG : 0 < Real.Gamma (1 - x₁ - n) := Real.Gamma_pos_of_pos (by linarith)
    simp only [add_im, intCast_im, add_zero]
    calc Real.Gamma (1 - (d + n).re) * Real.exp (π * |d.im|) / π
        ≤ Real.Gamma (1 - x₁ - n) * Real.exp (π * |d.im|) / π := by gcongr
      _ = 1 * 1 * Real.exp (π * |d.im|) * (Real.Gamma (1 - x₁ - n) / π) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · -- `|n| < N`: the bound on the wide strip
    push Not at h₁ h₂
    have h₁' : (n : ℝ) + 1 ≤ N := by exact_mod_cast h₁
    have h₂' : -(N : ℝ) + 1 ≤ n := by exact_mod_cast h₂
    rw [mul_one]
    exact hmid _ (by rw [add_re, intCast_re]; constructor <;> linarith [hd.1, hd.2])
      (by rw [add_im, intCast_im, add_zero])

/-- The right tail of the `n`-independent part of the majorant is summable. -/
private theorem summable_norm_mul_invGammaWeight_natCast {x₁ : ℝ}
    (hx : 1 + (a + b - c).re < x₁) (N : ℕ) :
    Summable fun k : ℕ => ‖Gamma (a + ((k + N : ℕ) : ℤ)) * Gamma (b + ((k + N : ℕ) : ℤ)) *
      (Gamma (c + ((k + N : ℕ) : ℤ)))⁻¹‖ * invGammaWeight x₁ N ((k + N : ℕ) : ℤ) := by
  simp only [sub_re, add_re] at hx
  have hq := (summable_norm_Gamma_quotient_natCast_add (p := a + N) (q := b + N) (r := c + N)
    (s := ((x₁ + N : ℝ) : ℂ))
    (by simp only [add_re, sub_re, natCast_re, ofReal_re]; linarith)).mul_left
    |Real.Gamma (x₁ + N)|
  -- the terms agree with those of `hq` up to sign
  refine Summable.of_norm (hq.congr fun k => ?_)
  have hw : invGammaWeight x₁ N ((k + N : ℕ) : ℤ) =
      Real.Gamma (x₁ + N) / Real.Gamma (x₁ + N + k) := by
    have hkN : (N : ℤ) ≤ ((k + N : ℕ) : ℤ) := by omega
    rw [invGammaWeight, ite_eq_left hkN]
    push_cast
    congr 2; ring
  have hnorm : ‖(Gamma ((k : ℂ) + ((x₁ + N : ℝ) : ℂ)))⁻¹‖ = |Real.Gamma (x₁ + N + k)|⁻¹ := by
    -- The typed equality combines real casts inside Gamma before applying `Gamma_ofReal`;
    -- this rearrangement is algebraic, so reflexivity cannot identify the arguments.
    rw [show (k : ℂ) + ((x₁ + N : ℝ) : ℂ) = ((x₁ + N + k : ℝ) : ℂ) by push_cast; ring,
      Gamma_ofReal, ← ofReal_inv, norm_real, Real.norm_eq_abs, abs_inv]
  have e : ∀ z : ℂ, z + (((k + N : ℕ) : ℤ) : ℂ) = k + (z + N) := fun z => by push_cast; ring
  rw [hw, e a, e b, e c]
  simp only [norm_mul, hnorm, norm_inv, Real.norm_eq_abs, abs_div, abs_norm]
  ring

private theorem eventually_Gamma_add_neg_natCast_eq_zero {N : ℕ} {z : ℂ}
    (hz : ∃ j : ℤ, z = j) :
    ∀ᶠ k : ℕ in atTop, Gamma (z + (-((k + N : ℕ) : ℤ) : ℤ)) = 0 := by
  obtain ⟨j, rfl⟩ := hz
  filter_upwards [eventually_ge_atTop j.toNat] with k hk
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j + -((k + N : ℕ) : ℤ) = -(m : ℤ) :=
    ⟨(k + N - j).toNat, by omega⟩
  exact (Gamma_eq_zero_iff _).2 ⟨m, by exact_mod_cast hm⟩

/-- The left tail of the `n`-independent part of the majorant is summable: by the reflection
formula, and trivially when `a` or `b` is an integer, since the tail then vanishes. -/
private theorem summable_norm_mul_invGammaWeight_neg_natCast {x₁ : ℝ}
    (hx : 1 + (a + b - c).re < x₁) {N : ℕ} (hN₁ : 0 < x₁ + N) (hN₂ : x₁ + 2 ≤ N)
    (hN₃ : c.re ≤ N) :
    Summable fun k : ℕ => ‖Gamma (a + (-((k + N : ℕ) : ℤ) : ℤ)) *
      Gamma (b + (-((k + N : ℕ) : ℤ) : ℤ)) * (Gamma (c + (-((k + N : ℕ) : ℤ) : ℤ)))⁻¹‖ *
        invGammaWeight x₁ N (-((k + N : ℕ) : ℤ)) := by
  by_cases hab : (∃ j : ℤ, a = j) ∨ ∃ j : ℤ, b = j
  · refine summable_zero.congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    rcases hab with h | h <;>
      filter_upwards [eventually_Gamma_add_neg_natCast_eq_zero (N := N) h] with k hk <;>
        rw [hk] <;> simp
  obtain ⟨ha, hb⟩ : a ∈ integerComplement ∧ b ∈ integerComplement := by
    simpa [mem_integerComplement_iff, not_or, eq_comm] using hab
  have hq := ((summable_nat_add_iff N).2 (summable_norm_Gamma_quotient_natCast_add
    (p := 1 - c) (q := ((1 - x₁ : ℝ) : ℂ)) (r := 1 - a) (s := 1 - b)
    (by simp only [add_re, sub_re, one_re, ofReal_re] at hx ⊢; linarith))).mul_left
    (‖sin (π * c)‖ / (‖sin (π * a)‖ * ‖sin (π * b)‖))
  refine hq.congr fun k => ?_
  set m : ℕ := k + N
  have hm : (m : ℝ) = k + N := by simp [m]
  have hA := norm_Gamma_mul_norm_sin_pi_mul (s := a - m) fun j => by
    simpa only [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] using
      integerComplement_add_ne_intCast ha (-(m : ℤ)) (-(j : ℤ))
  have hB := norm_Gamma_mul_norm_sin_pi_mul (s := b - m) fun j => by
    simpa only [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] using
      integerComplement_add_ne_intCast hb (-(m : ℤ)) (-(j : ℤ))
  have hC := (norm_Gamma_mul_norm_sin_pi_mul (s := m + (1 - c))
    (ne_neg_natCast_of_re_pos (by
      simp only [add_re, sub_re, natCast_re, one_re, hm]
      linarith))).symm
  have hsin (z : ℂ) : ‖sin (π * (z - m))‖ = ‖sin (π * z)‖ := by
    simpa only [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] using
      norm_sin_pi_mul_add_intCast z (-(m : ℤ))
  -- Each typed rewrite below aligns a reflected Gamma or sine argument with its translate.
  -- These ring identities are not definitional equalities; normalize the arguments first
  -- so that the special functions remain opaque during the final algebraic calculation.
  rw [hsin, show 1 - (a - m) = (m : ℂ) + (1 - a) by ring] at hA
  rw [hsin, show 1 - (b - m) = (m : ℂ) + (1 - b) by ring] at hB
  have hsinC : ‖sin (π * ((m : ℂ) + (1 - c)))‖ = ‖sin (π * c)‖ := by
    rw [show (m : ℂ) + (1 - c) = 1 - (c - m) by ring, mul_sub, mul_one, sin_pi_sub, hsin]
  rw [hsinC, show 1 - ((m : ℂ) + (1 - c)) = c - m by ring] at hC
  have hpos : 0 < Real.Gamma (1 - x₁ + m) := Real.Gamma_pos_of_pos (by rw [hm]; linarith)
  have hw : invGammaWeight x₁ N (-((m : ℕ) : ℤ)) = Real.Gamma (1 - x₁ + m) / π := by
    have hN1 : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ N)
    simp only [invGammaWeight, ite_eq_right (by omega : ¬((N : ℤ) ≤ -(m : ℤ))),
      ite_eq_left (by omega : -(m : ℤ) ≤ -(N : ℤ)), Int.cast_neg, Int.cast_natCast, sub_neg_eq_add]
  have hnorm : ‖Gamma ((m : ℂ) + ((1 - x₁ : ℝ) : ℂ))‖ = Real.Gamma (1 - x₁ + m) := by
    rw [show (m : ℂ) + ((1 - x₁ : ℝ) : ℂ) = ((1 - x₁ + m : ℝ) : ℂ) by push_cast; ring,
      Gamma_ofReal, norm_real, Real.norm_of_nonneg hpos.le]
  have hsa := norm_ne_zero_iff.2 (sin_pi_mul_ne_zero ha)
  have hsb := norm_ne_zero_iff.2 (sin_pi_mul_ne_zero hb)
  rw [mul_comm π, ← div_eq_iff Real.pi_ne_zero] at hA hB
  rw [hw]
  simp only [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg, norm_mul, hnorm, ← hA, ← hB]
  field_simp
  simp only [one_div]
  linear_combination -(‖Gamma (a - m)‖ * ‖Gamma (b - m)‖) * hC

/-- **A summable majorant for Dougall's terms**, uniform on vertical strips: for
`x₁ > 1 + Re(a + b - c)` there are `C, K ≥ 0` and a summable `u ≥ 0` with
`‖Γ(a + n) Γ(b + n) / (Γ(c + n) Γ(d + n))‖ ≤ C (1 + |Im d|)^K e^{π |Im d|} u n` whenever
`x₁ ≤ Re d ≤ x₁ + 1`. -/
theorem exists_norm_dougallTerm_le {x₁ : ℝ} (hx : 1 + (a + b - c).re < x₁) :
    ∃ C K : ℝ, ∃ u : ℤ → ℝ, 0 ≤ C ∧ 0 ≤ K ∧ Summable u ∧ (∀ n, 0 ≤ u n) ∧
      ∀ d : ℂ, d.re ∈ Icc x₁ (x₁ + 1) → ∀ n : ℤ,
        ‖dougallTerm a b c d n‖ ≤ C * (1 + |d.im|) ^ K * Real.exp (π * |d.im|) * u n := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, |x₁| + |c.re| + 2 ≤ N := ⟨⌈|x₁| + |c.re|⌉₊ + 2, by
    simp only [Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.le_ceil (|x₁| + |c.re|)]⟩
  have hN₁ : 0 < x₁ + N := by linarith [neg_abs_le x₁, abs_nonneg c.re]
  have hN₂ : x₁ + 2 ≤ N := by linarith [le_abs_self x₁, abs_nonneg c.re]
  have hN₃ : c.re ≤ N := by linarith [le_abs_self c.re, abs_nonneg x₁]
  obtain ⟨C, K, hC, hK, hbound⟩ := exists_norm_inv_Gamma_add_intCast_le hN₁ hN₂
  refine ⟨C, K, fun n : ℤ => ‖Gamma (a + n) * Gamma (b + n) * (Gamma (c + n))⁻¹‖ *
    invGammaWeight x₁ N n, hC, hK, Summable.of_nat_of_neg ((summable_nat_add_iff N).1 ?_)
    ((summable_nat_add_iff N).1 ?_),
    fun n => mul_nonneg (norm_nonneg _) (invGammaWeight_nonneg hN₁ hN₂ n), fun d hd n => ?_⟩
  · exact summable_norm_mul_invGammaWeight_natCast hx N
  · exact summable_norm_mul_invGammaWeight_neg_natCast hx hN₁ hN₂ hN₃
  rw [dougallTerm_def, norm_mul]
  calc ‖Gamma (a + n) * Gamma (b + n) * (Gamma (c + n))⁻¹‖ * ‖(Gamma (d + n))⁻¹‖
      ≤ ‖Gamma (a + n) * Gamma (b + n) * (Gamma (c + n))⁻¹‖ *
          (C * (1 + |d.im|) ^ K * Real.exp (π * |d.im|) * invGammaWeight x₁ N n) := by
        gcongr
        exact hbound d hd n
    _ = _ := by ring

/-- **Convergence of Dougall's series.** For `Re(c + d - a - b) > 1` the bilateral series
`∑_{n ∈ ℤ} Γ(a + n) Γ(b + n) / (Γ(c + n) Γ(d + n))` converges absolutely. -/
theorem summable_dougallTerm {d : ℂ} (h : 1 < (c + d - a - b).re) :
    Summable (dougallTerm a b c d) := by
  obtain ⟨C, K, u, -, -, hu, -, hbd⟩ := exists_norm_dougallTerm_le (a := a) (b := b)
    (c := c) (x₁ := d.re)
    (by simp only [sub_re, add_re] at h ⊢; linarith)
  exact Summable.of_norm_bounded (hu.mul_left (C * (1 + |d.im|) ^ K * Real.exp (π * |d.im|)))
    fun n => hbd d ⟨le_rfl, by linarith⟩ n

/-- **Holomorphy of Dougall's sum** in `d` on its half-plane of convergence
`Re(c + d - a - b) > 1`. -/
theorem differentiableOn_tsum_dougallTerm :
    DifferentiableOn ℂ (fun d => ∑' n : ℤ, dougallTerm a b c d n)
      {d : ℂ | 1 + (a + b - c).re < d.re} := by
  intro d₀ hd₀
  simp only [mem_ofPred_eq, sub_re, add_re] at hd₀
  set r : ℝ := min (1 / 2) (((c + d₀ - a - b).re - 1) / 2)
  have hr0 : 0 < r := lt_min (by norm_num) (by simp only [sub_re, add_re]; linarith)
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hr2 : r ≤ ((c + d₀ - a - b).re - 1) / 2 := min_le_right _ _
  simp only [sub_re, add_re] at hr2
  obtain ⟨C, K, u, hC, hK, hu, hu0, hbd⟩ := exists_norm_dougallTerm_le (a := a) (b := b)
    (c := c) (x₁ := d₀.re - r) (by simp only [sub_re, add_re]; linarith)
  have hball : DifferentiableOn ℂ (fun d => ∑' n : ℤ, dougallTerm a b c d n)
      (Metric.ball d₀ r) := by
    refine differentiableOn_tsum_of_summable_norm (hu.mul_left
      (C * (2 + |d₀.im|) ^ K * Real.exp (π * (|d₀.im| + 1)))) (fun n => ?_) Metric.isOpen_ball
      (fun n d hd => ?_)
    · simp only [dougallTerm_def]
      exact ((differentiable_one_div_Gamma.comp (differentiable_id.add_const _)).const_mul
        _).differentiableOn
    · have hdist : ‖d - d₀‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hd
      have hre : |d.re - d₀.re| < r :=
        lt_of_le_of_lt (by simpa using abs_re_le_norm (d - d₀)) hdist
      have him : |d.im - d₀.im| < r :=
        lt_of_le_of_lt (by simpa using abs_im_le_norm (d - d₀)) hdist
      have him' : |d.im| ≤ |d₀.im| + 1 := by
        have := abs_sub_abs_le_abs_sub d.im d₀.im
        linarith
      refine (hbd d ⟨by linarith [abs_lt.1 hre], by linarith [abs_lt.1 hre]⟩ n).trans ?_
      have := hu0 n
      gcongr C * ?_ ^ K * Real.exp (π * ?_) * u n
      linarith
  exact (hball.differentiableAt (Metric.ball_mem_nhds _ hr0)).differentiableWithinAt

/-- The telescoping identity behind the recurrence of Dougall's sum in `d`. -/
theorem mul_dougallTerm_add_one_sub_mul_dougallTerm (ha : ∀ n : ℤ, a ≠ n) (hb : ∀ n : ℤ, b ≠ n)
    (d : ℂ) (n : ℤ) :
    (d - a) * (d - b) * dougallTerm a b c (d + 1) n - (c + d - a - b - 1) * dougallTerm a b c d n =
      dougallTerm a b (c - 1) d (n + 1) - dougallTerm a b (c - 1) d n := by
  have hA := integerComplement_add_ne_zero (x := a)
    (by simpa [mem_integerComplement_iff, eq_comm] using ha) n
  have hB := integerComplement_add_ne_zero (x := b)
    (by simpa [mem_integerComplement_iff, eq_comm] using hb) n
  -- Normalize the integer successor casts explicitly so `Gamma_add_one` matches.
  have e1 : Gamma (a + ((n + 1 : ℤ) : ℂ)) = (a + n) * Gamma (a + n) := by
    rw [Int.cast_add, Int.cast_one, ← add_assoc, Gamma_add_one _ hA]
  have e2 : Gamma (b + ((n + 1 : ℤ) : ℂ)) = (b + n) * Gamma (b + n) := by
    rw [Int.cast_add, Int.cast_one, ← add_assoc, Gamma_add_one _ hB]
  have e3 : (Gamma (c - 1 + n))⁻¹ = (c - 1 + n) * (Gamma (c + n))⁻¹ := by
    rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c - 1 + n)]
    ring_nf
  have e4 : (Gamma (d + n))⁻¹ = (d + n) * (Gamma (d + n + 1))⁻¹ :=
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (d + n)
  have e5 : c - 1 + ((n + 1 : ℤ) : ℂ) = c + n := by push_cast; ring
  have e6 : d + 1 + (n : ℂ) = d + n + 1 := by ring
  have e7 : d + ((n + 1 : ℤ) : ℂ) = d + n + 1 := by push_cast; ring
  simp only [dougallTerm_def]
  rw [e1, e2, e3, e5, e6, e7, e4]
  ring

private theorem mem_dougall_halfPlane_iff (d : ℂ) :
    1 + (a + b - c).re < d.re ↔ 1 < (c + d - a - b).re := by
  simp only [sub_re, add_re]
  constructor <;> intro h <;> linarith

/-- **The recurrence of Dougall's sum in `d`**: for `a, b ∉ ℤ` and `Re(c + d - a - b) > 1`,
`(d - a)(d - b) ∑ₙ T(d + 1)ₙ = (c + d - a - b - 1) ∑ₙ T(d)ₙ`. -/
theorem mul_tsum_dougallTerm_add_one (ha : ∀ n : ℤ, a ≠ n) (hb : ∀ n : ℤ, b ≠ n) {d : ℂ}
    (h : 1 < (c + d - a - b).re) :
    (d - a) * (d - b) * ∑' n : ℤ, dougallTerm a b c (d + 1) n =
      (c + d - a - b - 1) * ∑' n : ℤ, dougallTerm a b c d n := by
  set F : ℂ → ℂ := fun d ↦ (d - a) * (d - b) * ∑' n : ℤ, dougallTerm a b c (d + 1) n -
    (c + d - a - b - 1) * ∑' n : ℤ, dougallTerm a b c d n
  -- the telescoping sum for `Re(c + d - a - b) > 2`, where all three series converge
  have hfar : ∀ d : ℂ, 2 < (c + d - a - b).re → F d = 0 := fun d h ↦ by
    simp only [sub_re, add_re] at h
    have h1 : Summable (dougallTerm a b c (d + 1)) :=
      summable_dougallTerm (by simp only [sub_re, add_re, one_re]; linarith)
    have h2 : Summable (dougallTerm a b c d) :=
      summable_dougallTerm (by simp only [sub_re, add_re]; linarith)
    have h3 : Summable (dougallTerm a b (c - 1) d) :=
      summable_dougallTerm (by simp only [sub_re, add_re, one_re]; linarith)
    have h4 : Summable fun n : ℤ => dougallTerm a b (c - 1) d (n + 1) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.2 h3
    simp only [F]
    rw [← tsum_mul_left, ← tsum_mul_left, ← (h1.mul_left _).tsum_sub (h2.mul_left _)]
    simp_rw [mul_dougallTerm_add_one_sub_mul_dougallTerm (c := c) ha hb d]
    have hshift :
        ∑' n : ℤ, dougallTerm a b (c - 1) d (n + 1) = ∑' n : ℤ, dougallTerm a b (c - 1) d n :=
      (Equiv.addRight (1 : ℤ)).tsum_eq (dougallTerm a b (c - 1) d)
    rw [h4.tsum_sub h3, hshift, sub_self]
  -- the identity theorem on the half-plane of convergence
  set U : Set ℂ := {d : ℂ | 1 + (a + b - c).re < d.re}
  have hmem : ∀ d : ℂ, d ∈ U ↔ 1 < (c + d - a - b).re := mem_dougall_halfPlane_iff
  have hS : DifferentiableOn ℂ (fun d => ∑' n : ℤ, dougallTerm a b c d n) U :=
    differentiableOn_tsum_dougallTerm
  have hF : DifferentiableOn ℂ F U := by
    refine (((by fun_prop : Differentiable ℂ fun d : ℂ ↦ (d - a) * (d - b)).differentiableOn).mul
      (hS.comp (differentiableOn_id.add_const 1) fun d hd ↦ ?_)).sub
      ((by fun_prop : Differentiable ℂ fun d : ℂ ↦ c + d - a - b - 1).differentiableOn.mul hS)
    simp only [U, mem_ofPred_eq, add_re, one_re, id] at hd ⊢
    linarith
  have heq := hF.eqOn_of_eqOn_re_gt (g := 0) (differentiableOn_const 0)
    (b := 2 + (a + b - c).re) (fun z hz => hfar z (by
      simp only [mem_ofPred_eq, sub_re, add_re] at hz ⊢; linarith))
  exact sub_eq_zero.1 (heq ((hmem d).2 h))

/-- At an integer `d = m`, Dougall's terms with `n + m ≤ 0` vanish. -/
theorem dougallTerm_intCast_eq_zero (a b c : ℂ) {m n : ℤ} (h : n + m ≤ 0) :
    dougallTerm a b c m n = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (m : ℂ) + n = -j :=
    ⟨(-(n + m)).toNat, by
      have hj : m + n = -((-(n + m)).toNat : ℤ) := by omega
      exact_mod_cast hj⟩
  simp [dougallTerm_def, hj, Gamma_neg_nat_eq_zero]

/-- **Dougall's sum at an integer `d = m`**, from Gauss's summation: the terms with `m + n ≤ 0`
vanish, and the others form a regularized Gauss series at `1`. -/
theorem hasSum_dougallTerm_intCast (ha : ∀ n : ℤ, a ≠ n) (hb : ∀ n : ℤ, b ≠ n) (m : ℤ)
    (h : 1 < (c + m - a - b).re) :
    HasSum (dougallTerm a b c m)
      ((π : ℂ) ^ 2 / (sin (π * a) * sin (π * b)) * Gamma (c + m - a - b - 1) *
        ((Gamma (c - a))⁻¹ * (Gamma (m - a))⁻¹ * (Gamma (c - b))⁻¹ * (Gamma (m - b))⁻¹)) := by
  set α := a + 1 - m
  set β := b + 1 - m
  set γ := c + 1 - m
  have hα : α ∈ integerComplement := by
    simpa [α, Int.cast_sub, sub_eq_add_neg, add_assoc] using
      (add_intCast_mem_integerComplement (x := a) (1 - m)).2
        (by simpa [mem_integerComplement_iff, eq_comm] using ha)
  have hβ : β ∈ integerComplement := by
    simpa [β, Int.cast_sub, sub_eq_add_neg, add_assoc] using
      (add_intCast_mem_integerComplement (x := b) (1 - m)).2
        (by simpa [mem_integerComplement_iff, eq_comm] using hb)
  have hαn (k : ℕ) : α ≠ -k := by simpa using integerComplement_add_ne_intCast hα 0 (-(k : ℤ))
  have hβn (k : ℕ) : β ≠ -k := by simpa using integerComplement_add_ne_intCast hβ 0 (-(k : ℤ))
  -- only the terms with `n + m > 0`, `n = k + 1 - m`, survive
  set g : ℕ → ℤ := fun k => k + 1 - m
  have hginj : Function.Injective g := fun i j h => by simpa [g] using h
  rw [← hginj.hasSum_iff fun n hn => dougallTerm_intCast_eq_zero a b c (by
    by_contra hlt
    exact hn ⟨(n + m - 1).toNat, by simp only [g]; rw [Int.toNat_of_nonneg (by omega)]; ring⟩)]
  -- each surviving term is a coefficient of the regularized Gauss series
  have hterm : ∀ k : ℕ, dougallTerm a b c m (g k) =
      Gamma α * Gamma β * (regularizedGaussHGFunSeries α β γ).coeff k := by
    intro k
    have e1 : a + ((g k : ℤ) : ℂ) = α + k := by simp only [g, α]; push_cast; ring
    have e2 : b + ((g k : ℤ) : ℂ) = β + k := by simp only [g, β]; push_cast; ring
    have e3 : c + ((g k : ℤ) : ℂ) = γ + k := by simp only [g, γ]; push_cast; ring
    have e4 : (m : ℂ) + ((g k : ℤ) : ℂ) = k + 1 := by simp only [g]; push_cast; ring
    simp only [dougallTerm_def, e1, e2, e3, e4]
    rw [Gamma_nat_eq_factorial, Gamma_add_natCast_eq_ascPochhammer_eval_mul hαn,
      Gamma_add_natCast_eq_ascPochhammer_eval_mul hβn, coeff_regularizedGaussHGFunSeries]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  simp only [Function.comp_def, hterm]
  have hre : 0 < (γ - α - β).re := by
    simp only [α, β, γ, sub_re, add_re, one_re, intCast_re] at h ⊢
    linarith
  convert (hasSum_coeff_regularizedGaussHGFunSeries_one hre).mul_left (Gamma α * Gamma β) using 1
  -- reflection: `Γ(α) = π / sin (π α) / Γ(m - a)`, and likewise for `β`
  have rα := (eq_mul_inv_iff_mul_eq₀ (Gamma_ne_zero (s := 1 - α) fun k => by
    simpa [sub_eq_iff_eq_add, eq_neg_add_iff_add_eq, add_comm] using
      Ne.symm (integerComplement_add_ne_intCast hα 0 (1 + (k : ℤ))))).2 (Gamma_mul_Gamma_one_sub α)
  have rβ := (eq_mul_inv_iff_mul_eq₀ (Gamma_ne_zero (s := 1 - β) fun k => by
    simpa [sub_eq_iff_eq_add, eq_neg_add_iff_add_eq, add_comm] using
      Ne.symm (integerComplement_add_ne_intCast hβ 0 (1 + (k : ℤ))))).2 (Gamma_mul_Gamma_one_sub β)
  have hsin : sin (π * α) * sin (π * β) = sin (π * a) * sin (π * b) := by
    simpa [α, β, add_sub_assoc] using sin_pi_mul_add_intCast_mul_sin_pi_mul_add_intCast a b (1 - m)
  -- These typed polynomial identities rewrite the arguments of Gamma before the
  -- reflection formulas are substituted; `ring` alone treats Gamma applications as atoms.
  rw [show γ - α - β = c + m - a - b - 1 by simp only [α, β, γ]; ring,
    show γ - α = c - a by simp only [α, γ]; ring, show γ - β = c - b by simp only [β, γ]; ring,
    rα, rβ, show 1 - α = (m : ℂ) - a by simp only [α]; ring,
    show 1 - β = (m : ℂ) - b by simp only [β]; ring, ← hsin]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The normalizing factor `Γ(d - a) Γ(d - b) / Γ(c + d - a - b - 1)` decays like
`(1 + |Im d|)^K e^{-π |Im d| / 2}` on the strip `1 ≤ Re (d - e) ≤ 2`. -/
private theorem exists_norm_dougall_normalizer_le (e : ℂ) :
    ∃ C K T : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re ∈ Icc 1 2 → T ≤ |w.im| →
      ‖Gamma (e + w - a)‖ * ‖Gamma (e + w - b)‖ * ‖(Gamma (c + (e + w) - a - b - 1))⁻¹‖ ≤
        C * (1 + |w.im|) ^ K * (Real.exp (π / 2 * |w.im|))⁻¹ := by
  obtain ⟨C₁, hC₁, K₁, T₁, h₁⟩ := TauCeti.exists_norm_Gamma_add_vertical_strip_le (e - a) 1 2
  obtain ⟨C₂, hC₂, K₂, T₂, h₂⟩ := TauCeti.exists_norm_Gamma_add_vertical_strip_le (e - b) 1 2
  obtain ⟨C₃, hC₃, K₃, h₃⟩ :=
    TauCeti.exists_norm_inv_Gamma_add_vertical_strip_le (c + e - a - b - 1) 1 2
  refine ⟨C₁ * C₂ * C₃, K₁ + K₂ + K₃, max T₁ T₂, by positivity, fun w hw hT => ?_⟩
  have hw' : (w.re : ℂ) + w.im * I = w := re_add_im w
  have hP : 0 < 1 + |w.im| := by positivity
  have hA := h₁ w.re hw w.im (le_trans (le_max_left _ _) hT)
  have hB := h₂ w.re hw w.im (le_trans (le_max_right _ _) hT)
  have hC := h₃ w.re hw w.im
  -- Reassociate the shifted arguments to match the normalizer. These are polynomial
  -- rewrites inside Gamma, not definitional conversions that `ring` could perform outside it.
  rw [hw', show e - a + w = e + w - a by ring, neg_mul, Real.exp_neg] at hA
  rw [hw', show e - b + w = e + w - b by ring, neg_mul, Real.exp_neg] at hB
  rw [hw', show c + e - a - b - 1 + w = c + (e + w) - a - b - 1 by ring] at hC
  calc _ ≤ (C₁ * (1 + |w.im|) ^ K₁ * (Real.exp (π / 2 * |w.im|))⁻¹) *
        (C₂ * (1 + |w.im|) ^ K₂ * (Real.exp (π / 2 * |w.im|))⁻¹) *
        (C₃ * (1 + |w.im|) ^ K₃ * Real.exp (π / 2 * |w.im|)) := by gcongr
    _ = _ := by
      rw [Real.rpow_add hP, Real.rpow_add hP]
      field_simp

/-- The normalized Dougall sum `∑ₙ T(d)ₙ · Γ(d - a) Γ(d - b) / Γ(c + d - a - b - 1)`, minus a
constant, grows at most like `(1 + |Im d|)^K e^{π |Im d| / 2}` on the strip
`m₀ + 1 ≤ Re d ≤ m₀ + 2`. -/
private theorem exists_norm_tsum_dougallTerm_mul_sub_le {m₀ : ℕ} (hm₀ : (a + b - c).re < m₀)
    (K₀ : ℂ) :
    ∃ C K T : ℝ, ∀ w : ℂ, w.re ∈ Icc 1 2 → T ≤ |w.im| →
      ‖(∑' n : ℤ, dougallTerm a b c (m₀ + w) n) * (Gamma (m₀ + w - a) * Gamma (m₀ + w - b) *
        (Gamma (c + (m₀ + w) - a - b - 1))⁻¹) - K₀‖ ≤
        C * (1 + |w.im|) ^ K * Real.exp (π / 2 * |w.im|) := by
  obtain ⟨C, K, u, hC, -, hu, hu0, hbd⟩ := exists_norm_dougallTerm_le (a := a) (b := b)
    (c := c) (x₁ := m₀ + 1) (by linarith)
  obtain ⟨C', K', T, hC', hG⟩ := exists_norm_dougall_normalizer_le (a := a) (b := b)
    (c := c) (m₀ : ℂ)
  have hS : 0 ≤ ∑' n, u n := tsum_nonneg hu0
  refine ⟨C * (∑' n, u n) * C' + ‖K₀‖, max (K + K') 0, T, fun w hw hT => ?_⟩
  set P : ℝ := 1 + |w.im|
  set E : ℝ := Real.exp (π / 2 * |w.im|)
  have hP : 1 ≤ P := le_add_of_nonneg_right (abs_nonneg _)
  have hE : 0 < E := Real.exp_pos _
  have hE2 : Real.exp (π * |w.im|) = E ^ 2 := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have hL : ‖∑' n : ℤ, dougallTerm a b c (m₀ + w) n‖ ≤ C * P ^ K * E ^ 2 * ∑' n, u n := by
    refine tsum_of_norm_bounded (hu.hasSum.mul_left (C * P ^ K * E ^ 2)) fun n => ?_
    have h := hbd (m₀ + w) (by
      simp only [add_re, natCast_re]; constructor <;> linarith [hw.1, hw.2]) n
    rwa [add_im, natCast_im, zero_add, hE2] at h
  have hPK : P ^ K * P ^ K' ≤ P ^ max (K + K') 0 := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hP (le_max_left _ _)
  have h1 : 1 ≤ P ^ max (K + K') 0 * E :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hP (le_max_right _ _))
      (Real.one_le_exp (by positivity))
  calc _ ≤ ‖∑' n : ℤ, dougallTerm a b c (m₀ + w) n‖ * (‖Gamma (m₀ + w - a)‖ *
          ‖Gamma (m₀ + w - b)‖ * ‖(Gamma (c + (m₀ + w) - a - b - 1))⁻¹‖) + ‖K₀‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul]
    _ ≤ (C * P ^ K * E ^ 2 * ∑' n, u n) * (C' * P ^ K' * E⁻¹) +
          ‖K₀‖ * (P ^ max (K + K') 0 * E) := by
        exact add_le_add (mul_le_mul hL (hG w hw hT) (by positivity) (by positivity))
          (le_mul_of_one_le_right (norm_nonneg _) h1)
    _ = C * (∑' n, u n) * C' * (P ^ K * P ^ K') * E + ‖K₀‖ * (P ^ max (K + K') 0 * E) := by
        field_simp
    _ ≤ C * (∑' n, u n) * C' * P ^ max (K + K') 0 * E + ‖K₀‖ * (P ^ max (K + K') 0 * E) := by
        gcongr
    _ = _ := by ring

/-- **Periodicity of the normalized Dougall sum**: by the recurrence in `d`, the sum
`∑ₙ T(d)ₙ` times `Γ(d - a) Γ(d - b) / Γ(c + d - a - b - 1)` is unchanged under `d ↦ d + 1`. -/
theorem tsum_dougallTerm_add_one_mul (ha : ∀ n : ℤ, a ≠ n) (hb : ∀ n : ℤ, b ≠ n) {d : ℂ}
    (hda : d - a ≠ 0) (hdb : d - b ≠ 0) (h : 1 < (c + d - a - b).re) :
    (∑' n : ℤ, dougallTerm a b c (d + 1) n) *
        (Gamma (d + 1 - a) * Gamma (d + 1 - b) * (Gamma (c + (d + 1) - a - b - 1))⁻¹) =
      (∑' n : ℤ, dougallTerm a b c d n) *
        (Gamma (d - a) * Gamma (d - b) * (Gamma (c + d - a - b - 1))⁻¹) := by
  have hrec := mul_tsum_dougallTerm_add_one (c := c) ha hb h
  have he : c + d - a - b - 1 ≠ 0 := fun h0 => by
    have := congrArg re h0
    simp only [sub_re, one_re, zero_re, add_re] at this h
    linarith
  -- Move the successor outside each Gamma argument to match `Gamma_add_one`;
  -- the typed equalities supply the algebraic rewrites before applying the recurrence.
  rw [show d + 1 - a = (d - a) + 1 by ring, Gamma_add_one _ hda,
    show d + 1 - b = (d - b) + 1 by ring, Gamma_add_one _ hdb,
    show c + (d + 1) - a - b - 1 = (c + d - a - b - 1) + 1 by ring, Gamma_add_one _ he, mul_inv]
  set G := (Gamma (c + d - a - b - 1))⁻¹
  linear_combination (Gamma (d - a) * Gamma (d - b) * G * (c + d - a - b - 1)⁻¹) * hrec +
    (Gamma (d - a) * Gamma (d - b) * G * ∑' n : ℤ, dougallTerm a b c d n) * mul_inv_cancel₀ he

/-- Holomorphy of the normalized Dougall sum where `Re (d - a)`, `Re (d - b) > 0` and
`Re (c + d - a - b) > 1`. -/
private theorem differentiableAt_tsum_dougallTerm_mul {d : ℂ} (h1 : 0 < (d - a).re)
    (h2 : 0 < (d - b).re) (h3 : 1 < (c + d - a - b).re) :
    DifferentiableAt ℂ (fun d => (∑' n : ℤ, dougallTerm a b c d n) *
      (Gamma (d - a) * Gamma (d - b) * (Gamma (c + d - a - b - 1))⁻¹)) d := by
  refine ((differentiableOn_tsum_dougallTerm).differentiableAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds
      ((mem_dougall_halfPlane_iff d).2 h3))).mul ?_
  exact (((differentiableAt_Gamma _ (ne_neg_natCast_of_re_pos h1)).comp d
    (by fun_prop)).mul ((differentiableAt_Gamma _ (ne_neg_natCast_of_re_pos h2)).comp d
    (by fun_prop))).mul ((differentiable_one_div_Gamma _).comp d (by fun_prop))

/-- The right side of Dougall's sum times the normalizing factor is the constant
`π² / (sin (π a) sin (π b) Γ(c - a) Γ(c - b))`, where the normalizing factor is nonzero. -/
private theorem dougall_rhs_mul_eq {d : ℂ} (h1 : 0 < (d - a).re) (h2 : 0 < (d - b).re)
    (h3 : 2 < (c + d - a - b).re) :
    Gamma (d - a) * Gamma (d - b) * (Gamma (c + d - a - b - 1))⁻¹ ≠ 0 ∧
      (π : ℂ) ^ 2 / (sin (π * a) * sin (π * b)) * Gamma (c + d - a - b - 1) *
          ((Gamma (c - a))⁻¹ * (Gamma (d - a))⁻¹ * (Gamma (c - b))⁻¹ * (Gamma (d - b))⁻¹) *
        (Gamma (d - a) * Gamma (d - b) * (Gamma (c + d - a - b - 1))⁻¹) =
      (π : ℂ) ^ 2 / (sin (π * a) * sin (π * b)) * ((Gamma (c - a))⁻¹ * (Gamma (c - b))⁻¹) := by
  have g1 := Gamma_ne_zero_of_re_pos h1
  have g2 := Gamma_ne_zero_of_re_pos h2
  have hre : 0 < (c + d - a - b - 1).re := by
    simp only [sub_re, one_re] at h3 ⊢; linarith
  have g3 := Gamma_ne_zero_of_re_pos hre
  exact ⟨mul_ne_zero (mul_ne_zero g1 g2) (inv_ne_zero g3), by field_simp⟩

/-- Dougall's sum on a far right half-plane, by the periodic form of Carlson's theorem. -/
private theorem exists_tsum_dougallTerm_eq (ha : ∀ n : ℤ, a ≠ n) (hb : ∀ n : ℤ, b ≠ n) :
    ∃ m₀ : ℝ, ∀ d : ℂ, m₀ < d.re → ∑' n : ℤ, dougallTerm a b c d n =
      (π : ℂ) ^ 2 / (sin (π * a) * sin (π * b)) * Gamma (c + d - a - b - 1) *
        ((Gamma (c - a))⁻¹ * (Gamma (d - a))⁻¹ * (Gamma (c - b))⁻¹ * (Gamma (d - b))⁻¹) := by
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, |a.re| + |b.re| + |c.re| + 3 ≤ m₀ :=
    ⟨⌈|a.re| + |b.re| + |c.re|⌉₊ + 3, by
      push_cast; linarith [Nat.le_ceil (|a.re| + |b.re| + |c.re|)]⟩
  have hgood : ∀ d : ℂ, (m₀ : ℝ) < d.re →
      0 < (d - a).re ∧ 0 < (d - b).re ∧ 2 < (c + d - a - b).re := fun d hd => by
    simp only [sub_re, add_re]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [le_abs_self a.re, le_abs_self b.re, neg_abs_le c.re,
      abs_nonneg a.re, abs_nonneg b.re, abs_nonneg c.re]
  set K₀ : ℂ :=
    (π : ℂ) ^ 2 / (sin (π * a) * sin (π * b)) * ((Gamma (c - a))⁻¹ * (Gamma (c - b))⁻¹)
  set L : ℂ → ℂ := fun d => ∑' n : ℤ, dougallTerm a b c d n
  set N : ℂ → ℂ := fun d => Gamma (d - a) * Gamma (d - b) * (Gamma (c + d - a - b - 1))⁻¹
  have hm : (a + b - c).re < (m₀ : ℝ) := by
    simp only [sub_re, add_re]
    linarith [le_abs_self a.re, le_abs_self b.re, neg_abs_le c.re,
      abs_nonneg a.re, abs_nonneg b.re, abs_nonneg c.re]
  obtain ⟨C, K, T, hbound⟩ := exists_norm_tsum_dougallTerm_mul_sub_le hm K₀
  set F : ℂ → ℂ := fun w => L (m₀ + w) * N (m₀ + w) - K₀
  have hgood' : ∀ w : ℂ, w ∈ {w : ℂ | 0 < w.re} → 0 < (m₀ + w - a).re ∧ 0 < (m₀ + w - b).re ∧
      2 < (c + (m₀ + w) - a - b).re := fun w hw =>
    hgood _ (by simp only [Set.mem_ofPred_eq] at hw; simp only [add_re, natCast_re]; linarith)
  have hF : EqOn F 0 {w : ℂ | 0 < w.re} := by
    refine TauCeti.Periodic.eqOn_zero_of_periodic_of_norm_le (fun w hw => ?_) (fun w hw => ?_)
      ?_ (by linarith [Real.pi_pos] : π / 2 < 2 * π) hbound
    · -- holomorphy
      obtain ⟨h1, h2, h3⟩ := hgood' w hw
      exact ((differentiableAt_tsum_dougallTerm_mul h1 h2 (by linarith)).comp w
        (differentiableAt_id.const_add _)).sub_const _ |>.differentiableWithinAt
    · -- periodicity, from the recurrence
      obtain ⟨h1, h2, h3⟩ := hgood' w hw
      have h := tsum_dougallTerm_add_one_mul (c := c) ha hb (fun h => by
        rw [h, zero_re] at h1; exact lt_irrefl 0 h1) (fun h => by
        rw [h, zero_re] at h2; exact lt_irrefl 0 h2) (by linarith)
      have hw1 : (m₀ : ℂ) + (w + 1) = (m₀ + w) + 1 := by ring
      simp only [F, L, N, hw1]
      rw [h]
    · -- the value at `1`, from Gauss's summation at the integer `m₀ + 1`
      have hd : (m₀ : ℝ) < ((m₀ : ℂ) + 1).re := by simp
      have h := (hasSum_dougallTerm_intCast (c := c) ha hb ((m₀ + 1 : ℕ) : ℤ) (by
        have := (hgood _ hd).2.2; push_cast; linarith)).tsum_eq
      push_cast at h
      simp only [F, L]
      rw [h]
      exact sub_eq_zero.2 (dougall_rhs_mul_eq (hgood _ hd).1 (hgood _ hd).2.1 (hgood _ hd).2.2).2
  refine ⟨m₀, fun d hd => ?_⟩
  have hF' := hF (by simpa only [Set.mem_ofPred_eq, sub_re, natCast_re] using sub_pos.mpr hd :
    d - m₀ ∈ {w : ℂ | 0 < w.re})
  simp only [F, Pi.zero_apply, sub_eq_zero, add_sub_cancel] at hF'
  obtain ⟨hN0, hRN'⟩ := dougall_rhs_mul_eq (hgood d hd).1 (hgood d hd).2.1 (hgood d hd).2.2
  exact mul_right_cancel₀ hN0 (hF'.trans hRN'.symm)

/-- **Dougall's bilateral sum** (DLMF 15.4.25; Andrews–Askey–Roy, Theorem 2.8.2). For `a, b ∉ ℤ`
and `Re(c + d - a - b) > 1`,
`∑_{n ∈ ℤ} Γ(a + n) Γ(b + n) / (Γ(c + n) Γ(d + n))
  = π² / (sin (π a) sin (π b)) · Γ(c + d - a - b - 1) / (Γ(c - a) Γ(d - a) Γ(c - b) Γ(d - b))`,
the reciprocal Gamma factors being read as entire functions, so that `c` and `d` are arbitrary. -/
theorem hasSum_dougall {a b c d : ℂ} (ha : ∀ n : ℤ, a ≠ n) (hb : ∀ n : ℤ, b ≠ n)
    (h : 1 < (c + d - a - b).re) :
    HasSum (fun n : ℤ => Gamma (a + n) * Gamma (b + n) * (Gamma (c + n))⁻¹ * (Gamma (d + n))⁻¹)
      ((π : ℂ) ^ 2 / (Complex.sin (π * a) * Complex.sin (π * b)) * Gamma (c + d - a - b - 1) *
        ((Gamma (c - a))⁻¹ * (Gamma (d - a))⁻¹ * (Gamma (c - b))⁻¹ * (Gamma (d - b))⁻¹)) := by
  obtain ⟨m₀, hm₀⟩ := exists_tsum_dougallTerm_eq (c := c) ha hb
  set U : Set ℂ := {d : ℂ | 1 + (a + b - c).re < d.re}
  have hmem : ∀ d : ℂ, d ∈ U ↔ 1 < (c + d - a - b).re := mem_dougall_halfPlane_iff
  have hL : DifferentiableOn ℂ (fun d => ∑' n : ℤ, dougallTerm a b c d n) U :=
    differentiableOn_tsum_dougallTerm
  set R : ℂ → ℂ := fun d => (π : ℂ) ^ 2 / (sin (π * a) * sin (π * b)) *
    Gamma (c + d - a - b - 1) *
      ((Gamma (c - a))⁻¹ * (Gamma (d - a))⁻¹ * (Gamma (c - b))⁻¹ * (Gamma (d - b))⁻¹)
  have hR : DifferentiableOn ℂ R U := by
    intro z hz
    have hre : 0 < (c + z - a - b - 1).re := by
      have := (hmem z).1 hz; simp only [sub_re, one_re] at this ⊢; linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    have hG := (differentiableAt_Gamma _ (ne_neg_natCast_of_re_pos hre)).comp z
      (by fun_prop : DifferentiableAt ℂ (fun z => c + z - a - b - 1) z)
    have hi1 := (differentiable_one_div_Gamma _).comp z
      (by fun_prop : DifferentiableAt ℂ (fun z => z - a) z)
    have hi2 := (differentiable_one_div_Gamma _).comp z
      (by fun_prop : DifferentiableAt ℂ (fun z => z - b) z)
    exact (hG.const_mul _).mul ((hi1.const_mul _).mul_const _ |>.mul hi2)
  have heq := hL.eqOn_of_eqOn_re_gt hR (b := m₀) (fun z hz => hm₀ z hz)
    ((hmem d).2 h)
  -- `heq` is stated for the beta-redex `(fun d => ...) d`; `show` reads it at `d`
  have hS := (summable_dougallTerm h).hasSum
  rw [show ∑' n : ℤ, dougallTerm a b c d n = R d from heq] at hS
  simpa only [← dougallTerm_def] using hS

end Complex
