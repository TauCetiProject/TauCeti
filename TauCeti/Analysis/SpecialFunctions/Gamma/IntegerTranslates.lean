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

/-!
# The Gamma function along integer translates

Growth of `Γ(k + p)` and `1 / Γ(k + p)` along the integers `k`, for complex `p`:

* `Complex.isEquivalent_Gamma_natCast_add`: `Γ(k + p) ~ Γ(k) k^p` as `k → ∞`, for every complex `p`
  (Euler's limit formula off the poles, and `Γ(z + 1) = z Γ(z)` to cross them);
* `Complex.isBigO_Gamma_quotient_natCast_add`,
  `Complex.summable_norm_Gamma_quotient_natCast_add`: hence
  `Γ(k + p) Γ(k + q) / (Γ(k + r) Γ(k + s)) = O(k^{Re(p + q - r - s)})`, which is summable when
  `Re(p + q - r - s) < -1`;
* `Complex.norm_inv_Gamma_add_intCast_le`: comparison of the reciprocal Gamma function along
  integer translates, using `Complex.norm_inv_Gamma_add_natCast_mul_Gamma_le`;
* `Complex.eventually_Gamma_add_neg_natCast_eq_zero`: sufficiently far negative translates of an
  integer have vanishing Gamma value.

The asymptotic argument is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Hypergeometric/Identities/CarlsonTools.lean`
(`CarlsonTheorem.isBigO_Gamma_ratio`).
-/

public section

open Asymptotics Filter
open scoped Real Topology Nat

namespace Complex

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
    refine ((h.div (IsEquivalent.refl.add_const_of_norm_tendsto_atTop (c := q)
      (tendsto_norm_cobounded_atTop.comp tendsto_natCast_atTop_cobounded))).congr_left
      ?_).congr_right ?_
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

/-- The integer form of `Complex.norm_inv_Gamma_add_natCast_mul_Gamma_le`: for integers `N ≤ n`,
`0 < x + N` and `x ≤ Re s`, `‖1 / Γ(s + n)‖ ≤ ‖1 / Γ(s + N)‖ Γ(x + N) / Γ(x + n)`. -/
theorem norm_inv_Gamma_add_intCast_le {s : ℂ} {x : ℝ} {N n : ℤ} (hx : 0 < x + N)
    (hxs : x ≤ s.re) (hn : N ≤ n) :
    ‖(Gamma (s + n))⁻¹‖ ≤ ‖(Gamma (s + N))⁻¹‖ * (Real.Gamma (x + N) / Real.Gamma (x + n)) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hn)
  have hnk : n = N + k := by omega
  have hG := norm_inv_Gamma_add_natCast_mul_Gamma_le (s := s + N) hx
    (by rw [add_re, intCast_re]; linarith) k
  have hs : s + (N : ℂ) + k = s + n := by rw [hnk]; push_cast; ring
  have hx' : x + (N : ℝ) + k = x + n := by rw [hnk]; push_cast; ring
  rw [hs, hx'] at hG
  have hxn : 0 < x + n := by
    rw [← hx']; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos := Real.Gamma_pos_of_pos hxn
  rw [← le_div_iff₀ hpos] at hG
  rwa [mul_div_assoc] at hG

/-- If `z` is an integer, then `Γ(z - (k + N))` vanishes for all sufficiently large `k`. -/
theorem eventually_Gamma_add_neg_natCast_eq_zero {N : ℕ} {z : ℂ}
    (hz : ∃ j : ℤ, z = j) :
    ∀ᶠ k : ℕ in atTop, Gamma (z + (-((k + N : ℕ) : ℤ) : ℤ)) = 0 := by
  obtain ⟨j, rfl⟩ := hz
  filter_upwards [eventually_ge_atTop j.toNat] with k hk
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j + -((k + N : ℕ) : ℤ) = -(m : ℤ) :=
    ⟨(k + N - j).toNat, by omega⟩
  exact (Gamma_eq_zero_iff _).2 ⟨m, by exact_mod_cast hm⟩

end Complex
