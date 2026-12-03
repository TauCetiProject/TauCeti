/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Gamma function along integer translates

Growth of `Γ(k + p)` and `1 / Γ(k + p)` along the integers `k`, for complex `p`:

* `Complex.isEquivalent_natCast_add_const`: `k + q ~ k` as `k → ∞`;
* `Complex.isEquivalent_Gamma_natCast_add`: `Γ(k + p) ~ Γ(k) k^p` as `k → ∞`, for every complex `p`
  (Euler's limit formula off the poles, and `Γ(z + 1) = z Γ(z)` to cross them);
* `Complex.isBigO_Gamma_quotient_natCast_add`,
  `Complex.summable_norm_Gamma_quotient_natCast_add`: hence
  `Γ(k + p) Γ(k + q) / (Γ(k + r) Γ(k + s)) = O(k^{Re(p + q - r - s)})`, which is summable when
  `Re(p + q - r - s) < -1`;
* `Complex.norm_inv_Gamma_add_natCast_mul_Gamma_le`: `‖1 / Γ(s + k)‖ Γ(x + k) ≤ ‖1 / Γ(s)‖ Γ(x)`
  for `0 < x ≤ Re s`;
* `Complex.norm_inv_Gamma_add_intCast_le`: its form for integer translates;
* `Complex.Gamma_eq_pi_div_sin_mul_inv_Gamma_one_sub`: the reflection formula solved for `Γ(z)`;
* `Complex.norm_inv_Gamma_le_of_re_lt_one`: `‖1 / Γ(z)‖ ≤ Γ(1 - Re z) e^{π |Im z|} / π` for
  `Re z < 1`, by the reflection formula;
* `Complex.norm_sin_pi_mul_add_intCast`,
  `Complex.sin_pi_mul_add_intCast_mul_sin_pi_mul_add_intCast`: integer translates of `sin (π z)`;
* `Complex.norm_Gamma_sub_natCast_mul_norm_sin`, `Complex.pi_mul_norm_inv_Gamma_sub_natCast`: the
  reflection formula along `z - k` in norm form.

The asymptotic and the reflection bounds are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Hypergeometric/Identities/CarlsonTools.lean`
(`CarlsonTheorem.isBigO_Gamma_ratio`, `CarlsonTheorem.norm_recip_Gamma_le_of_lt_half`,
`CarlsonTheorem.norm_Gamma_eq_reflect`).
-/

public section

open Asymptotics Filter
open scoped Real Topology Nat

namespace Complex

/-- `k + q ~ k` as `k → ∞` along the natural numbers. -/
theorem isEquivalent_natCast_add_const (q : ℂ) :
    (fun k : ℕ => (k : ℂ) + q) ~[atTop] fun k => (k : ℂ) := by
  refine isEquivalent_of_tendsto_one ?_
  have h1 := (tendsto_const_div_atTop_nhds_zero_nat q).const_add 1
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [Pi.div_apply]
  field_simp

/-- `Γ(k + p) ~ Γ(k) k^p` as `k → ∞` along the natural numbers, for every complex `p`. -/
theorem isEquivalent_Gamma_natCast_add (p : ℂ) :
    (fun k : ℕ => Gamma (k + p)) ~[atTop] fun k => Gamma k * (k : ℂ) ^ p := by
  -- off the poles, from Euler's limit formula
  have hpos : ∀ q : ℂ, (∀ m : ℕ, q ≠ -m) →
      (fun k : ℕ => Gamma (k + q)) ~[atTop] fun k => Gamma k * (k : ℂ) ^ q := by
    intro q hq
    refine isEquivalent_of_tendsto_one ?_
    have h := (tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial q).const_mul (Gamma q)
    rw [mul_inv_cancel₀ (Gamma_ne_zero hq)] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have hΓk : Gamma k ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using Nat.pos_of_ne_zero hk)
    have hfac : Gamma k * k = k ! := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [Nat.cast_succ, Gamma_nat_eq_factorial, Nat.factorial_succ]
      push_cast
      ring
    have hkq : (k : ℂ) ^ q ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hk')
    rw [Pi.div_apply, add_comm, Gamma_add_natCast_eq_ascPochhammer_eval_mul hq, cpow_sub _ _ hk',
      cpow_one, ← hfac]
    field_simp
  -- crossing a pole: `Γ(k + q) = Γ(k + q + 1) / (k + q)` and `k^{q + 1} = k k^q`
  have hstep : ∀ q : ℂ,
      ((fun k : ℕ => Gamma (k + (q + 1))) ~[atTop] fun k => Gamma k * (k : ℂ) ^ (q + 1)) →
      (fun k : ℕ => Gamma (k + q)) ~[atTop] fun k => Gamma k * (k : ℂ) ^ q := by
    intro q h
    refine ((h.div (isEquivalent_natCast_add_const q)).congr_left ?_).congr_right ?_
    · filter_upwards [tendsto_natCast_atTop_cobounded.eventually_ne_cobounded (-q)] with k hk
      have hkq : (k : ℂ) + q ≠ 0 := fun h0 => hk (by linear_combination h0)
      rw [Pi.div_apply, ← add_assoc, Gamma_add_one _ hkq, mul_div_cancel_left₀ _ hkq]
    · filter_upwards [eventually_ne_atTop 0] with k hk
      have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
      rw [Pi.div_apply, cpow_add _ _ hk', cpow_one, ← mul_assoc, mul_div_cancel_right₀ _ hk']
  -- descend from a parameter with positive real part
  have hind : ∀ (j : ℕ) (q : ℂ), (∀ m : ℕ, q + j ≠ -m) →
      (fun k : ℕ => Gamma (k + q)) ~[atTop] fun k => Gamma k * (k : ℂ) ^ q := by
    intro j
    induction j with
    | zero => intro q hq; exact hpos q (by simpa using hq)
    | succ j ih =>
      intro q hq
      exact hstep q (ih (q + 1) fun m => by rw [add_assoc, add_comm 1]; exact_mod_cast hq m)
  refine hind (⌈|p.re|⌉₊ + 1) p (ne_neg_natCast_of_re_pos ?_)
  simp only [add_re, natCast_re, Nat.cast_add, Nat.cast_one, one_re]
  linarith [Nat.le_ceil |p.re|, neg_abs_le p.re]

/-- `Γ(k + p) Γ(k + q) / (Γ(k + r) Γ(k + s)) = O(k^{Re(p + q - r - s)})` as `k → ∞` along the
natural numbers, for all complex `p`, `q`, `r`, `s`. -/
theorem isBigO_Gamma_quotient_natCast_add (p q r s : ℂ) :
    (fun k : ℕ => Gamma (k + p) * Gamma (k + q) * (Gamma (k + r))⁻¹ * (Gamma (k + s))⁻¹)
      =O[atTop] fun k : ℕ => (k : ℝ) ^ (p + q - r - s).re := by
  have h := (((isEquivalent_Gamma_natCast_add p).mul (isEquivalent_Gamma_natCast_add q)).mul
    (isEquivalent_Gamma_natCast_add r).inv).mul (isEquivalent_Gamma_natCast_add s).inv
  refine h.isBigO.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hΓk : Gamma k ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using Nat.pos_of_ne_zero hk)
  have hr : (k : ℂ) ^ r ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hk')
  have hs : (k : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hk')
  have heq : Gamma k * (k : ℂ) ^ p * (Gamma k * (k : ℂ) ^ q) * (Gamma k * (k : ℂ) ^ r)⁻¹ *
      (Gamma k * (k : ℂ) ^ s)⁻¹ = (k : ℂ) ^ (p + q - r - s) := by
    rw [cpow_sub _ _ hk', cpow_sub _ _ hk', cpow_add _ _ hk']
    field_simp
  simp only [Pi.mul_apply, Pi.inv_apply, heq, one_mul,
    norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _), le_refl]

/-- If `Re(p + q - r - s) < -1`, the norms of `Γ(k + p) Γ(k + q) / (Γ(k + r) Γ(k + s))` are summable
over the natural numbers `k`. -/
theorem summable_norm_Gamma_quotient_natCast_add {p q r s : ℂ} (h : (p + q - r - s).re < -1) :
    Summable fun k : ℕ =>
      ‖Gamma (k + p) * Gamma (k + q) * (Gamma (k + r))⁻¹ * (Gamma (k + s))⁻¹‖ :=
  summable_of_isBigO_nat (Real.summable_nat_rpow.2 h)
    (isBigO_Gamma_quotient_natCast_add p q r s).norm_left

/-- The reciprocal Gamma function along `s + k`, compared with the real Gamma function: for
`0 < x ≤ Re s`, `‖1 / Γ(s + k)‖ Γ(x + k) ≤ ‖1 / Γ(s)‖ Γ(x)`. -/
theorem norm_inv_Gamma_add_natCast_mul_Gamma_le {s : ℂ} {x : ℝ} (hx : 0 < x) (hxs : x ≤ s.re)
    (k : ℕ) : ‖(Gamma (s + k))⁻¹‖ * Real.Gamma (x + k) ≤ ‖(Gamma s)⁻¹‖ * Real.Gamma x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : 0 < x + k := by positivity
    have hnorm : x + k ≤ ‖s + k‖ := by
      refine le_trans ?_ (re_le_norm _)
      simp only [add_re, natCast_re]
      linarith
    have hrec : ‖(Gamma (s + k))⁻¹‖ = ‖s + k‖ * ‖(Gamma (s + (k + 1 : ℕ)))⁻¹‖ := by
      rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + k), norm_mul, Nat.cast_succ,
        add_assoc]
    calc ‖(Gamma (s + (k + 1 : ℕ)))⁻¹‖ * Real.Gamma (x + (k + 1 : ℕ))
        = ‖(Gamma (s + (k + 1 : ℕ)))⁻¹‖ * (x + k) * Real.Gamma (x + k) := by
          rw [show x + ((k + 1 : ℕ) : ℝ) = (x + k) + 1 by push_cast; ring,
            Real.Gamma_add_one hxk.ne']
          ring
      _ ≤ ‖(Gamma (s + (k + 1 : ℕ)))⁻¹‖ * ‖s + k‖ * Real.Gamma (x + k) := by
          gcongr
      _ = ‖(Gamma (s + k))⁻¹‖ * Real.Gamma (x + k) := by rw [hrec]; ring
      _ ≤ ‖(Gamma s)⁻¹‖ * Real.Gamma x := ih

/-- The integer form of `Complex.norm_inv_Gamma_add_natCast_mul_Gamma_le`: for integers `N ≤ n`,
`0 < x + N` and `x ≤ Re s`, `‖1 / Γ(s + n)‖ ≤ ‖1 / Γ(s + N)‖ Γ(x + N) / Γ(x + n)`. -/
theorem norm_inv_Gamma_add_intCast_le {s : ℂ} {x : ℝ} {N n : ℤ} (hx : 0 < x + N)
    (hxs : x ≤ s.re) (hn : N ≤ n) :
    ‖(Gamma (s + n))⁻¹‖ ≤ ‖(Gamma (s + N))⁻¹‖ * (Real.Gamma (x + N) / Real.Gamma (x + n)) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hn)
  have hnk : n = N + k := by omega
  have hG := norm_inv_Gamma_add_natCast_mul_Gamma_le (s := s + N) hx
    (by rw [add_re, intCast_re]; linarith) k
  rw [show s + (N : ℂ) + k = s + n by rw [hnk]; push_cast; ring,
    show x + (N : ℝ) + k = x + n by rw [hnk]; push_cast; ring] at hG
  have hpos := Real.Gamma_pos_of_pos (show 0 < x + n by
    rw [hnk]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [← le_div_iff₀ hpos] at hG
  rwa [mul_div_assoc] at hG

/-- Euler's reflection formula solved for `Γ(z)`: `Γ(z) = π / sin (π z) · 1 / Γ(1 - z)`, for `z`
not a positive integer. -/
theorem Gamma_eq_pi_div_sin_mul_inv_Gamma_one_sub {z : ℂ} (hz : ∀ n : ℕ, 1 - z ≠ -n) :
    Gamma z = π / sin (π * z) * (Gamma (1 - z))⁻¹ := by
  rw [← Gamma_mul_Gamma_one_sub z]
  have : Gamma (1 - z) ≠ 0 := Gamma_ne_zero hz
  field_simp

/-- The reciprocal Gamma function on the half-plane `Re z < 1`, by the reflection formula:
`‖1 / Γ(z)‖ ≤ Γ(1 - Re z) e^{π |Im z|} / π`. -/
theorem norm_inv_Gamma_le_of_re_lt_one {z : ℂ} (hz : z.re < 1) :
    ‖(Gamma z)⁻¹‖ ≤ Real.Gamma (1 - z.re) * Real.exp (π * |z.im|) / π := by
  have hre : 0 < (1 - z).re := by rw [sub_re, one_re]; linarith
  have hrefl := Gamma_mul_sin_pi_mul (s := 1 - z) (ne_neg_natCast_of_re_pos hre)
  rw [mul_sub, mul_one, sin_pi_sub] at hrefl
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hinv : (Gamma z)⁻¹ = Gamma (1 - z) * sin (π * z) / π := by
    rw [hrefl, div_div_cancel_left₀ hπ, sub_sub_cancel]
  rw [hinv, norm_div, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
  · simpa using norm_Gamma_le_Gamma_re hre
  · refine (norm_sin_le_exp_abs_im _).trans_eq ?_
    simp [abs_mul, abs_of_pos Real.pi_pos]

/-- `‖sin (π (z + n))‖ = ‖sin (π z)‖` for every integer `n`. -/
theorem norm_sin_pi_mul_add_intCast (z : ℂ) (n : ℤ) :
    ‖sin (π * (z + n))‖ = ‖sin (π * z)‖ := by
  rw [mul_add, mul_comm (π : ℂ) n, sin_antiperiodic.add_int_mul_eq n]
  rcases Int.isUnit_iff.1 (Int.negOnePow n).isUnit with h | h <;> simp [h]

/-- `sin (π (a + j)) sin (π (b + j)) = sin (π a) sin (π b)` for every integer `j`. -/
theorem sin_pi_mul_add_intCast_mul_sin_pi_mul_add_intCast (a b : ℂ) (j : ℤ) :
    sin (π * (a + j)) * sin (π * (b + j)) = sin (π * a) * sin (π * b) := by
  rw [mul_add, mul_add, mul_comm (π : ℂ) j, sin_antiperiodic.add_int_mul_eq j,
    sin_antiperiodic.add_int_mul_eq j]
  have h : ((j.negOnePow : ℤ) : ℂ) * ((j.negOnePow : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  linear_combination (sin (π * a) * sin (π * b)) * h

/-- The reflection formula along `a - k` in norm form:
`‖Γ(a - k)‖ ‖sin (π a)‖ = π ‖1 / Γ(k + 1 - a)‖` when `a - k` is not a pole of `Γ`. -/
theorem norm_Gamma_sub_natCast_mul_norm_sin {a : ℂ} {k : ℕ} (ha : ∀ m : ℕ, a - k ≠ -m) :
    ‖Gamma (a - k)‖ * ‖sin (π * a)‖ = π * ‖(Gamma (k + (1 - a)))⁻¹‖ := by
  have hrefl := Gamma_mul_sin_pi_mul ha
  rw [show 1 - (a - k) = (k : ℂ) + (1 - a) by ring] at hrefl
  have hsin := norm_sin_pi_mul_add_intCast a (-k)
  push_cast at hsin
  rw [← sub_eq_add_neg] at hsin
  rw [← hsin, ← norm_mul, hrefl, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    norm_inv, div_eq_mul_inv]

/-- The reflection formula along `c - k` for the reciprocal Gamma function, in norm form:
`π ‖1 / Γ(c - k)‖ = ‖Γ(k + 1 - c)‖ ‖sin (π c)‖` when `Re c ≤ k`. -/
theorem pi_mul_norm_inv_Gamma_sub_natCast {c : ℂ} {k : ℕ} (hc : c.re ≤ k) :
    π * ‖(Gamma (c - k))⁻¹‖ = ‖Gamma (k + (1 - c))‖ * ‖sin (π * c)‖ := by
  have hre : 0 < ((k : ℂ) + (1 - c)).re := by
    rw [add_re, natCast_re, sub_re, one_re]; linarith
  have hrefl := Gamma_mul_sin_pi_mul (ne_neg_natCast_of_re_pos hre)
  rw [show 1 - ((k : ℂ) + (1 - c)) = c - k by ring] at hrefl
  have hsin := norm_sin_pi_mul_add_intCast (1 - c) k
  rw [mul_sub, mul_one, sin_pi_sub] at hsin
  push_cast at hsin
  rw [show (1 - c + k : ℂ) = k + (1 - c) by ring] at hsin
  rw [← hsin, ← norm_mul, hrefl, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    norm_inv, div_eq_mul_inv]

end Complex
