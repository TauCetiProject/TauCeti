/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Polynomial.Eval.Degree

import TauCeti.Analysis.Normed.Group.Ultra

/-!
# Ultrametric normed fields from algebra maps

A normed field is ultrametric as soon as the image of some algebra's scalars lies in its
closed unit ball, since the natural numbers then lie there too. This is the algebra-map form
of Mathlib's `IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one`.

In an ultrametric normed field, relative closeness passes to quotients: if `a'` and `b'` are
relatively `ε`-close to `a` and `b ≠ 0`, and `‖b'‖ = ‖b‖`, then `a' / b'` is relatively `ε`-close
to `a / b` (`IsUltrametricDist.norm_div_sub_div_le`).

Let `‖x‖ ^ e = q` with `0 < q < 1`, and let the nonzero coefficients of a polynomial `D` of degree
less than `e` have norms that are powers of `q`. Then the terms `D_i x ^ i` have pairwise distinct
norms, so each of them is at most `‖D (x)‖` (`IsUltrametricDist.norm_coeff_mul_pow_le_norm_eval`).

A zero sum of iterates of a nonexpanding additive map yields a bound on the norm of an
element by its displacement
(`AddMonoidHom.norm_le_inv_norm_natCast_mul_norm_apply_sub_of_sum_iterate_eq_zero`).
The corresponding power displacement of an algebra automorphism is bounded by its first-step
displacement (`AlgEquiv.norm_pow_apply_sub_le`).
-/

public section

namespace IsUltrametricDist

/-- A normed field is ultrametric if an algebra's scalars lie in its closed unit ball. -/
theorem isUltrametricDist_of_forall_norm_algebraMap_le_one {R C : Type*}
    [CommSemiring R] [NormedField C] [Algebra R C]
    (hR : ∀ r : R, ‖algebraMap R C r‖ ≤ 1) : IsUltrametricDist C :=
  isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦ by
    simpa using hR (n : R)

/-- In an ultrametric normed field, if `a'` and `b'` are relatively `ε`-close to `a` and `b ≠ 0`,
and `‖b'‖ = ‖b‖`, then `a' / b'` is relatively `ε`-close to `a / b`. -/
theorem norm_div_sub_div_le {M : Type*} [NormedField M] [IsUltrametricDist M] {a b a' b' : M}
    {ε : ℝ} (hb : b ≠ 0) (ha : ‖a' - a‖ ≤ ε * ‖a‖) (hb' : ‖b' - b‖ ≤ ε * ‖b‖)
    (hbb : ‖b'‖ = ‖b‖) : ‖a' / b' - a / b‖ ≤ ε * ‖a / b‖ := by
  have hb'0 : b' ≠ 0 := norm_ne_zero_iff.mp (hbb ▸ norm_ne_zero_iff.mpr hb)
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hsplit : a' / b' - a / b = ((a' - a) * b + a * (b - b')) / (b' * b) := by
    field_simp
    ring
  have hnum : ‖(a' - a) * b + a * (b - b')‖ ≤ ε * ‖a‖ * ‖b‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ha hnb.le
    · rw [norm_mul, norm_sub_rev]
      calc ‖a‖ * ‖b' - b‖ ≤ ‖a‖ * (ε * ‖b‖) := mul_le_mul_of_nonneg_left hb' (norm_nonneg _)
        _ = ε * ‖a‖ * ‖b‖ := by ring
  rw [hsplit, norm_div, norm_mul, hbb, norm_div, div_le_iff₀ (mul_pos hnb hnb)]
  calc ‖(a' - a) * b + a * (b - b')‖ ≤ ε * ‖a‖ * ‖b‖ := hnum
    _ = ε * (‖a‖ / ‖b‖) * (‖b‖ * ‖b‖) := by field_simp

open Polynomial in
/-- In an ultrametric normed field, let `‖x‖ ^ e = q` with `0 < q < 1`, and let every coefficient
of `D` be `0` or of norm a power of `q`. If `deg D < e`, then the terms `D_i x ^ i`, `i < e`, have
pairwise distinct norms, so `‖D (x)‖` is at least the norm of each of them. -/
theorem norm_coeff_mul_pow_le_norm_eval {K : Type*} [NormedField K] [IsUltrametricDist K]
    {e : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : K} (hx : ‖x‖ ^ e = q) {D : K[X]}
    (hD : D.natDegree < e) (hc : ∀ i, D.coeff i = 0 ∨ ∃ m : ℕ, ‖D.coeff i‖ = q ^ m) {i : ℕ}
    (hi : i < e) : ‖D.coeff i‖ * ‖x‖ ^ i ≤ ‖D.eval x‖ := by
  classical
  let t : ℕ → K := fun l ↦ D.coeff l * x ^ l
  have ht (l : ℕ) : ‖t l‖ = ‖D.coeff l‖ * ‖x‖ ^ l := by simp only [t, norm_mul, norm_pow]
  rw [← ht]
  by_cases hti : t i = 0
  · rw [hti, norm_zero]
    exact norm_nonneg _
  let s := (Finset.range e).filter (fun l ↦ t l ≠ 0)
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hti⟩
  have hsum : D.eval x = ∑ l ∈ s, t l := by
    rw [eval_eq_sum_range' hD, Finset.sum_filter_ne_zero]
  -- `‖t l‖ ^ e = q ^ (l + m e)`: the exponent of `q` recovers `l` modulo `e`
  have hpow (l : ℕ) (hl : t l ≠ 0) : ∃ m : ℕ, ‖t l‖ ^ e = q ^ (l + m * e) := by
    obtain h | ⟨m, hm⟩ := hc l
    · exact absurd (by simp only [t, h, zero_mul]) hl
    have hxl : (‖x‖ ^ l) ^ e = q ^ l := by rw [pow_right_comm, hx]
    exact ⟨m, by rw [ht, mul_pow, hm, hxl, ← pow_mul, ← pow_add, add_comm]⟩
  have hne : Set.Pairwise (s : Set ℕ) (fun a b ↦ ‖t a‖ ≠ ‖t b‖) := by
    intro a ha b hb hab h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    obtain ⟨ma, hma⟩ := hpow a ha.2
    obtain ⟨mb, hmb⟩ := hpow b hb.2
    have h' := pow_right_injective₀ hq0 hq1.ne (hma.symm.trans ((congrArg (· ^ e) h).trans hmb))
    have hmod := congrArg (· % e) h'
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hmod
    exact hab hmod
  rw [hsum, norm_sum_eq_sup'_of_pairwise_ne ⟨i, his⟩ hne]
  exact Finset.le_sup' (fun l ↦ ‖t l‖) his

end IsUltrametricDist

namespace AddMonoidHom

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

/-- If the sum of the first d iterates of a nonexpanding additive map applied to x vanishes,
then the norm of x is bounded by the inverse norm of d times the norm of its displacement. -/
theorem norm_le_inv_norm_natCast_mul_norm_apply_sub_of_sum_iterate_eq_zero
    (f : L →+ L) (hf : ∀ y, ‖f y‖ ≤ ‖y‖) {d : ℕ} (hd : (d : L) ≠ 0) {x : L}
    (hsum : ∑ i ∈ Finset.range d, f^[i] x = 0) :
    ‖x‖ ≤ ‖(d : L)‖⁻¹ * ‖f x - x‖ := by
  have h : (d : L) * x = -∑ i ∈ Finset.range d, (f^[i] x - x) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hle : ‖(d : L) * x‖ ≤ ‖f x - x‖ := by
    rw [h, norm_neg]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ ↦
      IsUltrametricDist.norm_iterate_sub_le f hf i x
  rw [norm_mul] at hle
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hd)).mpr hle

end AddMonoidHom

namespace AlgEquiv

variable {K L : Type*} [CommSemiring K] [NormedField L] [Algebra K L] [IsUltrametricDist L]

/-- A power of a nonexpanding algebra automorphism moves a point by at most as much as the
original automorphism. -/
theorem norm_pow_apply_sub_le (σ : L ≃ₐ[K] L) (hσ : ∀ y, ‖σ y‖ ≤ ‖y‖) (N : ℕ) (x : L) :
    ‖(σ ^ N) x - x‖ ≤ ‖σ x - x‖ := by
  rw [AlgEquiv.coe_pow]
  exact IsUltrametricDist.norm_iterate_sub_le σ.toAddEquiv.toAddMonoidHom hσ N x

end AlgEquiv
