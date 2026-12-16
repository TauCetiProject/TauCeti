/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Signature
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Hurwitz bound and large automorphism groups

A group of order `n` acting with signature `σ` on a surface of genus `g` satisfies the
Riemann–Hurwitz equation `2g - 2 = n μ(σ)`, whose solution is the rational genus
`TauCeti.Signature.genusOfOrder σ n = 1 + n μ(σ)/2`. This file reads two classical bounds on the
order of the group off the size of `μ(σ)`.

**Hurwitz's bound.** Since a hyperbolic signature has `μ(σ) ≥ 1/42`
(`TauCeti.Signature.one_div_forty_two_le_mu`), every such action has `n ≤ 84 (g - 1)`, and for
`n > 0` equality holds exactly for the signature `(0; 2, 3, 7)`. The groups attaining the bound are
the *Hurwitz groups*, the finite quotients of the `(2, 3, 7)` triangle group; the first is
`PSL₂(𝔽₇)`, acting on Klein's quartic in genus `3`.

**Large automorphism groups.** An action is *large* when `n > 4 (g - 1)`, which for `n > 0`
happens exactly when `μ(σ) < 1/2`. A hyperbolic signature with `μ(σ) < 1/2` has quotient genus `0`
and three or four branch points, and with four branch points it is `(0; 2, 2, 2, m)` for some
`m ≥ 3` or one of `(0; 2, 2, 3, 3)`, `(0; 2, 2, 3, 4)`, `(0; 2, 2, 3, 5)`. The family
`(0; 2, 2, 2, m)` alone shows that there are infinitely many such signatures.

These are statements about signatures and the rational genus; together with the Riemann existence
theorem they bound the order of the automorphism group of a compact Riemann surface.

## Main results

* `TauCeti.Signature.natCast_le_eighty_four_mul_genusOfOrder_sub_one`: **Hurwitz's bound**
  `n ≤ 84 (g - 1)` for a hyperbolic signature.
* `TauCeti.Signature.natCast_eq_eighty_four_mul_genusOfOrder_sub_one_iff`: for `n > 0`, equality
  holds exactly for the signature `(0; 2, 3, 7)`.
* `TauCeti.Signature.four_mul_genusOfOrder_sub_one_lt_iff`: for `n > 0`, the action is large,
  `4 (g - 1) < n`, exactly when `μ(σ) < 1/2`.
* `TauCeti.Signature.mu_lt_one_half_iff`: the hyperbolic signatures with `μ(σ) < 1/2`.
* `TauCeti.Signature.infinite_setOf_isHyperbolic_and_mu_lt_one_half`: there are infinitely many
  of them.

## References

* A. Hurwitz, *Über algebraische Gebilde mit eindeutigen Transformationen in sich*, Math. Ann. 41
  (1893), 403–442.
* H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd ed., Graduate Texts in Mathematics 71,
  Springer, 1992, Chapter V.1.
* T. Breuer, *Characters and Automorphism Groups of Compact Riemann Surfaces*, LMS Lecture Note
  Series 280, Cambridge University Press, 2000, §3.
-/

public section

namespace TauCeti

namespace Signature

variable {σ : Signature}

/-! ### Hurwitz's bound -/

/-- `84 (g - 1)` is `42 n μ(σ)` for the rational genus `g` of an action of a group of order `n`. -/
private theorem eighty_four_mul_genusOfOrder_sub_one (n : ℕ) :
    84 * (σ.genusOfOrder n - 1) = 42 * (n * σ.mu) := by
  rw [genusOfOrder_def]
  ring

/-- **Hurwitz's bound.** A group of order `n` acting with hyperbolic signature `σ` on a surface of
genus `g = 1 + n μ(σ)/2` has `n ≤ 84 (g - 1)`, because `μ(σ) ≥ 1/42`. -/
theorem natCast_le_eighty_four_mul_genusOfOrder_sub_one (hσ : σ.IsHyperbolic) (n : ℕ) :
    (n : ℚ) ≤ 84 * (σ.genusOfOrder n - 1) := by
  rw [eighty_four_mul_genusOfOrder_sub_one]
  have := mul_le_mul_of_nonneg_left (one_div_forty_two_le_mu hσ) (Nat.cast_nonneg (α := ℚ) n)
  linarith

/-- **Hurwitz groups.** A positive group order `n` attains Hurwitz's bound `n = 84 (g - 1)`
exactly for the signature `(0; 2, 3, 7)`. No hyperbolicity hypothesis is needed: equality forces
`μ(σ) = 1/42`. -/
theorem natCast_eq_eighty_four_mul_genusOfOrder_sub_one_iff {n : ℕ} (hn : 0 < n) :
    (n : ℚ) = 84 * (σ.genusOfOrder n - 1) ↔ σ.h = 0 ∧ σ.periods = [2, 3, 7] := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eighty_four_mul_genusOfOrder_sub_one, ← mu_eq_one_div_forty_two_iff]
  constructor
  · intro h
    apply mul_left_cancel₀ hn
    linarith
  · intro h
    rw [h]
    ring

/-! ### Large automorphism groups -/

/-- An action of a group of order `n > 0` with signature `σ` is **large**, `4 (g - 1) < n` for the
genus `g = 1 + n μ(σ)/2`, exactly when `μ(σ) < 1/2`. -/
theorem four_mul_genusOfOrder_sub_one_lt_iff {n : ℕ} (hn : 0 < n) :
    4 * (σ.genusOfOrder n - 1) < n ↔ σ.mu < 1 / 2 := by
  have hn : (0 : ℚ) < n := by exact_mod_cast hn
  have h : 4 * (σ.genusOfOrder n - 1) = 2 * (n * σ.mu) := by
    rw [genusOfOrder_def]
    ring
  rw [h]
  constructor
  · intro hlt
    by_contra hge
    have := mul_le_mul_of_nonneg_left (not_lt.1 hge) hn.le
    linarith
  · intro hlt
    have := mul_lt_mul_of_pos_left hlt hn
    linarith

/-- A hyperbolic signature with `μ(σ) < 1/2` has quotient genus `0`: quotient genus at least `2`
gives `μ(σ) ≥ 2`, and quotient genus `1` with a branch point gives `μ(σ) ≥ 1/2`. -/
theorem h_eq_zero_of_mu_lt_one_half (hσ : σ.IsHyperbolic) (hμ : σ.mu < 1 / 2) : σ.h = 0 := by
  by_contra hh
  have hle := σ.le_mu
  have h1 : (1 : ℚ) ≤ σ.h := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hh
  rcases (by omega : σ.h = 1 ∨ 2 ≤ σ.h) with hh1 | hh2
  · have hr : (1 : ℚ) ≤ σ.r := by exact_mod_cast (isHyperbolic_iff_r_pos hh1).1 hσ
    linarith
  · have : (2 : ℚ) ≤ σ.h := by exact_mod_cast hh2
    have : (0 : ℚ) ≤ σ.r := by positivity
    linarith

/-- A hyperbolic signature with `μ(σ) < 1/2` has three or four branch points: its quotient genus
is `0`, where a signature with at most two branch points is not hyperbolic, and five or more
branch points give `μ(σ) ≥ 1/2`. -/
theorem r_eq_three_or_four_of_mu_lt_one_half (hσ : σ.IsHyperbolic) (hμ : σ.mu < 1 / 2) :
    σ.r = 3 ∨ σ.r = 4 := by
  have hh := h_eq_zero_of_mu_lt_one_half hσ hμ
  have h3 : 3 ≤ σ.r := by
    by_contra hr
    exact not_isHyperbolic_of_r_le_two hh (by omega) hσ
  have h5 : σ.r < 5 := by
    by_contra hr
    have hle := σ.le_mu
    have : (5 : ℚ) ≤ σ.r := by exact_mod_cast not_lt.1 hr
    rw [hh, Nat.cast_zero] at hle
    linarith
  omega

/-- The four-point case of `TauCeti.Signature.mu_lt_one_half_iff`: for sorted periods
`2 ≤ a ≤ b ≤ c ≤ d` of a hyperbolic signature, `∑ (1 - 1/mⱼ) < 5/2` forces `a = b = 2` and
`1/c + 1/d > 1/2`, leaving `(2, 2, 2, d)` with `d ≥ 3` and `(2, 2, 3, d)` with `3 ≤ d ≤ 5`. -/
private theorem periods_eq_of_four {a b c d : ℕ} (hs : 2 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d)
    (hd : 3 ≤ d) (hμ : 3 / 2 < (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹) :
    (a = 2 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 3 ∧ d ≤ 5) := by
  obtain ⟨h2a, hab, hbc, hcd⟩ := hs
  have natCast_inv_le_inv {x k : ℕ} (hk : 0 < k) (hx : k ≤ x) : (x : ℚ)⁻¹ ≤ (k : ℚ)⁻¹ :=
    inv_anti₀ (by exact_mod_cast hk) (by exact_mod_cast hx)
  have ha := natCast_inv_le_inv two_pos h2a
  have hb := natCast_inv_le_inv two_pos (h2a.trans hab)
  have hc := natCast_inv_le_inv two_pos (h2a.trans (hab.trans hbc))
  have hd3 := natCast_inv_le_inv three_pos hd
  -- Three periods at least `3` give `∑ 1/mⱼ ≤ 1/2 + 3 · 1/3 = 3/2`.
  have hb2 : b = 2 := by
    by_contra hb2
    have hb3 := natCast_inv_le_inv three_pos (by omega : 3 ≤ b)
    have hc3 := natCast_inv_le_inv three_pos (by omega : 3 ≤ c)
    norm_num at ha hb3 hc3 hd3
    linarith
  have ha2 : a = 2 := by omega
  subst ha2 hb2
  -- Now `1/c + 1/d > 1/2`, which fails once `c ≥ 4` and, for `c = 3`, once `d ≥ 6`.
  rcases (by omega : c = 2 ∨ c = 3 ∨ 4 ≤ c) with hc2 | hc3 | hc4
  · exact Or.inl ⟨rfl, rfl, hc2⟩
  · refine Or.inr ⟨rfl, rfl, hc3, ?_⟩
    by_contra hd6
    have hd6 := natCast_inv_le_inv (by norm_num : 0 < 6) (by omega : 6 ≤ d)
    subst hc3
    norm_num at hμ hd6
    linarith
  · have hc4' := natCast_inv_le_inv four_pos hc4
    have hd4 := natCast_inv_le_inv four_pos (hc4.trans hcd)
    norm_num at hμ hc4' hd4
    linarith

/-- **The signatures of large actions.** A hyperbolic signature has `μ(σ) < 1/2` exactly when it
has quotient genus `0` and either three periods `(a, b, c)` with `1/a + 1/b + 1/c > 1/2`, or four
periods forming one of `(2, 2, 2, m)` with `m ≥ 3`, `(2, 2, 3, 3)`, `(2, 2, 3, 4)` and
`(2, 2, 3, 5)`. By `TauCeti.Signature.four_mul_genusOfOrder_sub_one_lt_iff`, these are the
signatures of the actions with `n > 4 (g - 1)`. -/
theorem mu_lt_one_half_iff (hσ : σ.IsHyperbolic) :
    σ.mu < 1 / 2 ↔ σ.h = 0 ∧
      ((∃ a b c : ℕ, σ.periods = [a, b, c] ∧ 2⁻¹ < (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹) ∨
        (∃ m, 3 ≤ m ∧ σ.periods = [2, 2, 2, m]) ∨ σ.periods = [2, 2, 3, 3] ∨
        σ.periods = [2, 2, 3, 4] ∨ σ.periods = [2, 2, 3, 5]) := by
  constructor
  · intro hμ
    have hh := h_eq_zero_of_mu_lt_one_half hσ hμ
    refine ⟨hh, ?_⟩
    have hr := r_eq_three_or_four_of_mu_lt_one_half hσ hμ
    have hs := σ.isChain_two_cons_periods
    rcases hp : σ.periods with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;>
      have hlen := congrArg List.length hp <;>
      simp only [length_periods, List.length_cons, List.length_nil] at hlen <;>
      try omega
    · refine Or.inl ⟨a, b, c, rfl, ?_⟩
      rw [mu_eq_of_periods_eq hp, hh] at hμ
      norm_num at hμ
      linarith
    · rw [hp] at hs
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hs
      have hd := (isHyperbolic_iff_three_le hh hp).1 hσ
      rw [mu_eq_of_periods_eq hp, hh] at hμ
      norm_num at hμ
      rcases periods_eq_of_four hs hd (by linarith) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hd5⟩
      · exact Or.inr (Or.inl ⟨d, hd, rfl⟩)
      · interval_cases d <;> simp
  · rintro ⟨hh, ⟨a, b, c, hp, hlt⟩ | ⟨m, hm, hp⟩ | hp | hp | hp⟩ <;>
      rw [mu_eq_of_periods_eq hp, hh] <;> norm_num
    · linarith
    · have : (0 : ℚ) < (m : ℚ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < m))
      linarith

/-- The signatures `(0; 2, 2, 2, m + 3)` show that there are infinitely many hyperbolic signatures
with `μ(σ) < 1/2`. -/
theorem infinite_setOf_isHyperbolic_and_mu_lt_one_half :
    {σ : Signature | σ.IsHyperbolic ∧ σ.mu < 1 / 2}.Infinite := by
  have hl (k : ℕ) : ∀ x ∈ [2, 2, 2, k + 3], 2 ≤ x := by simp
  have hp (k : ℕ) : (ofList 0 [2, 2, 2, k + 3] (hl k)).periods = [2, 2, 2, k + 3] :=
    periods_ofList_of_sortedLE (by simp [List.sortedLE_cons, List.sortedLE_nil])
  refine Set.infinite_of_injective_forall_mem (f := fun k => ofList 0 [2, 2, 2, k + 3] (hl k))
    (fun k k' hkk' => ?_) (fun k => ?_)
  · have := congrArg periods hkk'
    simp only [hp, List.cons.injEq, and_true, true_and] at this
    omega
  · have hσ : (ofList 0 [2, 2, 2, k + 3] (hl k)).IsHyperbolic :=
      (isHyperbolic_iff_three_le h_ofList (hp k)).2 (by omega)
    exact ⟨hσ, (mu_lt_one_half_iff hσ).2 ⟨h_ofList, Or.inr (Or.inl ⟨k + 3, by omega, hp k⟩)⟩⟩

/-! ### Examples -/

/-- Klein's quartic: `PSL₂(𝔽₇)`, of order `168`, acts in genus `3` with signature `(0; 2, 3, 7)`
and attains Hurwitz's bound, `168 = 84 (3 - 1)`. -/
example : (ofList 0 [2, 3, 7] (by simp)).genusOfOrder 168 = 3 ∧
    ((168 : ℕ) : ℚ) = 84 * ((ofList 0 [2, 3, 7] (by simp)).genusOfOrder 168 - 1) := by
  refine ⟨by simp only [genusOfOrder_def, mu_ofList]; norm_num,
    (natCast_eq_eighty_four_mul_genusOfOrder_sub_one_iff (by norm_num)).2 ⟨h_ofList, ?_⟩⟩
  exact periods_ofList_of_sortedLE (by decide)

/-- `C₁₀` acting in genus `2` with signature `(0; 2, 5, 10)`, where `μ = 1/5`: the order `10` is
below Hurwitz's bound `84`, but the action is large, `4 (2 - 1) < 10`. -/
example : (ofList 0 [2, 5, 10] (by simp)).mu = 1 / 5 ∧
    (ofList 0 [2, 5, 10] (by simp)).genusOfOrder 10 = 2 ∧
    4 * ((ofList 0 [2, 5, 10] (by simp)).genusOfOrder 10 - 1) < (10 : ℕ) := by
  simp only [genusOfOrder_def, mu_ofList]
  norm_num

/-- The trivial group acting on a surface of genus `2`, with signature `(2; ∅)` and `μ = 2`, is
within Hurwitz's bound, `1 ≤ 84`, and is not large, since `1 ≤ 4 (2 - 1)`. -/
example : (ofList 2 [] (by simp)).genusOfOrder 1 = 2 ∧
    ¬4 * ((ofList 2 [] (by simp)).genusOfOrder 1 - 1) < (1 : ℕ) := by
  simp only [genusOfOrder_def, mu_ofList]
  norm_num

end Signature

end TauCeti
