/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Lemmas
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Ridout
import TauCeti.NumberTheory.Padics.PrimeProducts

/-!
# Mahler's theorem on the powers of a rational number

A nonintegral rational number greater than one cannot have infinitely many powers
exponentially close to integers. If `z` is close to `(p/q)^k`, apply Ridout's
theorem at `1` to `x = z q^k / p^k`. The denominator may shrink on reduction,
but it stays supported on the primes of `p` and the numerator retains `q^k`.
Thus the product of finite-place norms pays for the loss in the denominator.
For a fixed real algebraic coefficient `α` the same argument works at `α`.
The finite set of approximants then forces exact equality for every sufficiently
close approximation. At `α = 1` and `q ≥ 2`, coprimality rules out equality.

## References

* K. Mahler, *On the fractional parts of the powers of a rational number II*,
  Mathematika 4 (1957), 122–124.
-/

public section

open Finset Filter Real
open scoped Topology

namespace TauCeti

namespace MahlerPowers

variable {p q k : ℕ} {z : ℤ} {x : ℚ}

/-- Reduction can cancel factors of `z` against `p^k`, but leaves `q^k` intact. -/
private theorem divisibility (hp : 0 < p) (hc : p.Coprime q)
    (hx : x = Rat.divInt (z * ↑(q ^ k : ℕ)) ↑(p ^ k : ℕ)) :
    (q ^ k : ℕ) ∣ x.num.natAbs ∧ x.den ∣ p ^ k := by
  have hcross : x.num * ↑(p ^ k : ℕ) = z * ↑(q ^ k : ℕ) * x.den := by
    apply (Rat.divInt_eq_divInt_iff (Int.natCast_ne_zero.mpr x.den_nz) (by positivity)).mp
    rwa [Rat.num_divInt_den]
  have h := congrArg Int.natAbs hcross
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
  constructor
  · apply (hc.symm.pow k k).dvd_of_dvd_mul_right
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · rw [hx, ← Int.natCast_dvd_natCast]
    exact Rat.den_dvd _ _

/-- The two products use opposite sides of the reduced fraction. -/
private theorem finite_factors (hp : 0 < p) (hq : 0 < q)
    (hnum : q ^ k ∣ x.num.natAbs) (hden : x.den ∣ p ^ k) :
    (∏ l ∈ q.primeFactors, (padicNorm l x.num : ℝ)) ≤ ((q : ℝ) ^ k)⁻¹ ∧
      (∏ l ∈ p.primeFactors, (padicNorm l x.den : ℝ)) = (x.den : ℝ)⁻¹ := by
  have hsub (n : ℕ) : (n ^ k).primeFactors ⊆ n.primeFactors := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    exact (Nat.primeFactors_pow n hk.ne').subset
  have hq' := padicNorm.prod_le_inv_of_dvd (pow_ne_zero k hq.ne')
    (hsub q) (Int.natCast_dvd.mpr hnum)
  have hp' := padicNorm.prod_eq_inv_of_primeFactors_subset x.den_nz
    (fun _ hl ↦ Nat.prime_of_mem_primeFactors (n := p) hl)
    ((Nat.primeFactors_mono hden (pow_ne_zero _ hp.ne')).trans (hsub p))
  constructor
  · simpa using (Rat.cast_le (K := ℝ)).mpr hq'
  · simpa using congrArg (fun y : ℚ ↦ (y : ℝ)) hp'

/-- Normalize the integer approximation so that the real target no longer varies
with the exponent. -/
private theorem normalized_error (α : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hx : x = Rat.divInt (z * ↑(q ^ k : ℕ)) ↑(p ^ k : ℕ)) :
    |α - (x : ℝ)| = |α * ((p : ℝ) / q) ^ k - z| * ((q : ℝ) ^ k / (p : ℝ) ^ k) := by
  have h : α - (x : ℝ) = (α * ((p : ℝ) / q) ^ k - z) * ((q : ℝ) ^ k / (p : ℝ) ^ k) := by
    rw [hx, Rat.divInt_eq_div, div_pow]
    push_cast
    field_simp
  rw [h, abs_mul, abs_of_pos (by positivity : 0 < (q : ℝ) ^ k / (p : ℝ) ^ k)]

/-- On a fixed neighbourhood of the target the height is controlled by the denominator. -/
private theorem height_le {α : ℝ} (hx : |α - (x : ℝ)| ≤ 1) :
    max |(x.num : ℝ)| x.den ≤ (|α| + 1) * (x.den : ℝ) := by
  have hd : 0 < (x.den : ℝ) := by exact_mod_cast x.den_pos
  have hn : (x : ℝ) * x.den = x.num := by exact_mod_cast Rat.mul_den_eq_num x
  refine max_le ?_ (le_mul_of_one_le_left hd.le (by linarith [abs_nonneg α]))
  rw [← hn, abs_mul, abs_of_pos hd]
  apply mul_le_mul_of_nonneg_right _ hd.le
  rw [abs_sub_comm] at hx
  have h := abs_add_le ((x : ℝ) - α) α
  rw [sub_add_cancel] at h
  linarith only [h, hx]

/-- A fixed positive power of the height absorbs the exponential saving and
the cost of replacing the height by a fixed multiple of the denominator. -/
private theorem eventually_budget {ε b c : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
      c ^ 2 * exp (-ε * k) ≤ (c * b ^ k) ^ (-δ) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε (log b)
  refine ⟨δ, hδ, ?_⟩
  have ht : Tendsto (fun k : ℕ ↦ (ε - log b * δ) * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr h)
  filter_upwards [ht.eventually (eventually_ge_atTop (log (c ^ 2) + δ * log c))] with k hk
  rw [rpow_def_of_pos (by positivity), log_mul hc.ne' (by positivity), log_pow,
    ← exp_log (by positivity : (0 : ℝ) < c ^ 2), ← exp_add, exp_le_exp]
  linarith only [hk]

/-- After multiplying the three local factors, it suffices to pay for `D²`,
where `D` is the reduced denominator and `D ≤ P = p^k`. -/
private theorem compare_height {P Q D H E A B C c δ : ℝ}
    (hQ : 0 < Q) (hD : 0 < D) (hDP : D ≤ P) (hH : 0 < H)
    (hc : 0 < c) (hHD : H ≤ c * D)
    (hE : 0 ≤ E) (hδ : 0 < δ) (hbudget : c ^ 2 * E ≤ (c * P) ^ (-δ))
    (hA : A ≤ E * (Q / P)) (hB₀ : 0 ≤ B) (hB : B ≤ Q⁻¹) (hC : C = D⁻¹) :
    A * B * C ≤ H ^ (-2 - δ) := by
  have hP := hD.trans_le hDP
  rw [hC]
  calc
    _ ≤ E * (Q / P) * Q⁻¹ * D⁻¹ := by
      gcongr
    _ ≤ E * (Q / D) * Q⁻¹ * D⁻¹ := by gcongr
    _ = (c * D) ^ (-2 : ℝ) * (c ^ 2 * E) := by
      rw [rpow_neg (by positivity), rpow_two]
      field_simp
    _ ≤ (c * D) ^ (-2 : ℝ) * (c * D) ^ (-δ) := by
      refine mul_le_mul_of_nonneg_left (hbudget.trans ?_) (by positivity)
      exact rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
    _ = (c * D) ^ (-2 - δ) := by rw [sub_eq_add_neg, rpow_add (by positivity)]
    _ ≤ H ^ (-2 - δ) := rpow_le_rpow_of_nonpos hH hHD (by linarith)

/-- The normalized approximation belongs to Ridout's finite exceptional set.
The two finite products compensate for the change of scale in the real distance. -/
private theorem ridout_bound (hpq : q ≤ p) (hq : 0 < q) (hc : p.Coprime q)
    {α E δ : ℝ} (hδ : 0 < δ) (hE : E ≤ 1)
    (hbudget : (|α| + 1) ^ 2 * E ≤ ((|α| + 1) * (p : ℝ) ^ k) ^ (-δ))
    (hA : |α - (x : ℝ)| ≤ E * ((q : ℝ) ^ k / (p : ℝ) ^ k))
    (hx : x = Rat.divInt (z * ↑(q ^ k : ℕ)) ↑(p ^ k : ℕ)) :
    |α - (x : ℝ)| * (∏ l ∈ q.primeFactors, (padicNorm l x.num : ℝ)) *
        (∏ l ∈ p.primeFactors, (padicNorm l x.den : ℝ)) ≤
          (max |(x.num : ℝ)| x.den) ^ (-2 - δ) := by
  have hp := hq.trans_le hpq
  have hQ : 0 < (q : ℝ) ^ k := by positivity
  have hP : 0 < (p : ℝ) ^ k := by positivity
  have he : 0 ≤ E := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans hA) (div_pos hQ hP)
  have hsmall := hA.trans ((mul_le_of_le_one_right he
    ((div_le_one hP).mpr (by gcongr))).trans hE)
  obtain ⟨hnum, hden⟩ := divisibility hp hc hx
  obtain ⟨hB, hC⟩ := finite_factors hp hq hnum hden
  have hd : 0 < (x.den : ℝ) := by exact_mod_cast x.den_pos
  exact compare_height hQ hd (by exact_mod_cast Nat.le_of_dvd (pow_pos hp k) hden)
    (hd.trans_le (le_max_right _ _)) (by positivity) (height_le hsmall) he hδ hbudget hA
    (prod_nonneg fun _ _ ↦ Rat.cast_nonneg.mpr (padicNorm.nonneg _)) hB hC

/-- In a finite set only the target itself can stay arbitrarily close. -/
private theorem eventually_exact {α ε : ℝ} (hε : 0 < ε) {S : Set ℚ} (hS : S.Finite) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ S, |α - (x : ℝ)| ≤ exp (-ε * k) → α = x := by
  have ht : Tendsto (fun k : ℕ ↦ exp (-ε * k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hε)
  refine (eventually_all_finite hS).mpr fun x _ ↦ ?_
  by_cases h : α = (x : ℝ)
  · exact Eventually.of_forall fun _ _ ↦ h
  filter_upwards [ht.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr h)))] with k hk
  exact fun he ↦ (hk.not_ge he).elim

end MahlerPowers

/-- For a fixed algebraic coefficient, an exponentially close approximation to
`α r^k` by an integer must eventually be exact. This also covers integer bases. -/
theorem eventually_eq_or_exp_neg_lt_abs_sub_int {r : ℚ} (hr : 1 ≤ r) {α : ℝ}
    (hα : IsAlgebraic ℚ α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℤ, α * (r : ℝ) ^ k = z ∨
      exp (-ε * k) < |α * (r : ℝ) ^ k - z| := by
  let p := r.num.natAbs
  let q := r.den
  have hq : 0 < q := r.den_pos
  have hc : p.Coprime q := r.reduced
  have hrat : (r : ℝ) = (p : ℝ) / q := by
    have h₀ : (0 : ℝ) < q := by exact_mod_cast hq
    calc
      _ = |(r : ℝ)| := (abs_of_nonneg (by exact_mod_cast zero_le_one.trans hr)).symm
      _ = _ := by
        dsimp only [p, q] at *
        rw [Rat.cast_def, abs_div, abs_of_pos h₀, Nat.cast_natAbs, Int.cast_abs]
  have hpq : q ≤ p := by
    have h : (1 : ℝ) ≤ (p : ℝ) / q := hrat ▸ (by exact_mod_cast hr : (1 : ℝ) ≤ r)
    exact_mod_cast (one_le_div (by positivity : 0 < (q : ℝ))).mp h
  rw [hrat]
  have hp := hq.trans_le hpq
  obtain ⟨δ, hδ, hbudget⟩ := MahlerPowers.eventually_budget hε
    (Nat.cast_pos.mpr hp) (show 0 < |α| + 1 by positivity)
  have hfin := hα.finite_setOf_ridout q.primeFactors p.primeFactors
    (fun _ ↦ Nat.prime_of_mem_primeFactors) (fun _ ↦ Nat.prime_of_mem_primeFactors) hδ
  filter_upwards [hbudget, MahlerPowers.eventually_exact (α := α) hε hfin]
    with k hk hclose z
  refine or_iff_not_imp_left.mpr fun hne ↦ ?_
  by_contra! hz
  let x := Rat.divInt (z * ↑(q ^ k : ℕ)) ↑(p ^ k : ℕ)
  have hid := MahlerPowers.normalized_error (k := k) (x := x) (z := z) α hp hq rfl
  have hA := hid.trans_le (mul_le_mul_of_nonneg_right hz (by positivity))
  have he : exp (-ε * k) ≤ 1 := exp_le_one_iff.mpr (by
    rw [neg_mul]
    exact neg_nonpos.mpr (by positivity))
  have hmem := MahlerPowers.ridout_bound (z := z) hpq hq hc hδ he hk hA rfl
  have heq := hclose x hmem (hA.trans (mul_le_of_le_one_right (exp_pos _).le
    ((div_le_one (by positivity)).mpr (by gcongr))))
  rw [← heq, sub_self, abs_zero] at hid
  exact (ne_of_gt (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity))) hid.symm

/-- **Mahler's theorem on powers of a rational number** for arbitrary integer
approximants. Coprimality and `q ≥ 2` rule out exact equality at a positive exponent. -/
theorem eventually_exp_neg_lt_abs_sub_int {p q : ℕ} (hpq : q < p) (hq : 2 ≤ q)
    (hc : p.Coprime q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℤ, exp (-ε * k) < |((p : ℝ) / q) ^ k - z| := by
  have hq₀ : 0 < q := by omega
  have hr : (1 : ℚ) ≤ (p : ℚ) / q :=
    (one_le_div (Nat.cast_pos.mpr hq₀)).mpr (by exact_mod_cast hpq.le)
  have h := eventually_eq_or_exp_neg_lt_abs_sub_int hr
    (isAlgebraic_one : IsAlgebraic ℚ (1 : ℝ)) hε
  simp only [one_mul, Rat.cast_div, Rat.cast_natCast] at h
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with k hk hk₀ z
  refine (hk z).resolve_left fun he ↦ ?_
  rw [div_pow, div_eq_iff (by positivity), mul_comm] at he
  have hd : q ^ k ∣ p ^ k := by
    rw [← Int.natCast_dvd_natCast]
    exact ⟨z, by exact_mod_cast he⟩
  have hq' := (hc.symm.pow k k).eq_one_of_dvd hd
  exact (one_lt_pow₀ (show 1 < q by omega) hk₀.ne').ne hq'.symm

/-- **Mahler's theorem** for the distance to the nearest integer. -/
theorem eventually_exp_neg_lt_abs_sub_round {p q : ℕ} (hpq : q < p) (hq : 2 ≤ q)
    (hc : p.Coprime q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      exp (-ε * k) < |((p : ℝ) / q) ^ k - round (((p : ℝ) / q) ^ k)| :=
  (eventually_exp_neg_lt_abs_sub_int hpq hq hc hε).mono fun _ h ↦ h _

end TauCeti
