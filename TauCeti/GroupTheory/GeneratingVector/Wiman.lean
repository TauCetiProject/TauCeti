/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Cyclic
public import TauCeti.GroupTheory.GeneratingVector.Hurwitz
public import TauCeti.GroupTheory.GeneratingVector.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.GCD
import TauCeti.Data.Nat.GCD
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# The Wiman bound

A cyclic group of order `n` acting on a compact Riemann surface of genus `g ≥ 2` has
`n ≤ 4g + 2` (Wiman 1895, Harvey 1966). Combinatorially: if a finite cyclic group of order `n`
has a generating vector of hyperbolic signature `σ`, then the rational genus
`g = TauCeti.Signature.genusOfOrder σ n = 1 + n μ(σ)/2` satisfies `n ≤ 4g + 2`, with equality
exactly for the signatures `(0; 2, 2g + 1, 4g + 2)`. The bound is attained in every genus: the
cyclic group of order `4g + 2` has a generating vector of signature `(0; 2, 2g + 1, 4g + 2)`,
namely `(2g + 1, 2g, 1)` in additive notation; geometrically this is the automorphism
`(x, y) ↦ (ζ x, -y)` of `y² = x^(2g+1) - 1` for a primitive `(2g + 1)`-th root of unity `ζ`.

By the Riemann–Hurwitz relation `2g - 2 = n μ(σ)`, the bound is the inequality
`μ(σ) ≥ 1/2 - 3/n`, which is read off Harvey's criterion
(`TauCeti.GenVector.nonempty_iff_of_isCyclic`). If `μ(σ) ≥ 1/2` there is nothing to prove, and by
`TauCeti.Signature.mu_lt_one_half_iff` a hyperbolic signature with `μ(σ) < 1/2` has quotient genus
`0` and three or four periods. In genus `0` the periods have `lcm` equal to `n`, and leaving out any
one period does not lower the `lcm`.

* With four periods, this excludes `(2, 2, 2, m)` for `m ≥ 3`, `(2, 2, 3, 4)` and `(2, 2, 3, 5)`,
  and leaves `(2, 2, 3, 3)` with `n = 6`, where `μ = 1/3 > 0 = 1/2 - 3/6`.
* With three periods `a ≤ b ≤ c`, any two of them have `lcm` equal to `n`, so the cofactors
  `u = n/a ≥ v = n/b ≥ w = n/c` are pairwise coprime and `u v w ≤ n`, while `2u ≤ n`. The bound
  `1/a + 1/b + 1/c ≤ 1/2 + 3/n` is `2(u + v + w) ≤ n + 6`, which is strict unless `w = 1`, `v = 2`
  and `n = 2u` with `u` odd, that is `(a, b, c) = (2, 2g + 1, 4g + 2)`.

## Main statements

* `TauCeti.wiman`: **Wiman's bound** `n ≤ 4g + 2`.
* `TauCeti.wiman_eq_iff`: equality holds exactly for the signatures `(0; 2, 2g + 1, 4g + 2)`.
* `TauCeti.Signature.genusOfOrder_four_mul_add_two`: a group of order `4g + 2` acting with signature
  `(0; 2, 2g + 1, 4g + 2)` acts in genus `g`.
* `TauCeti.GenVector.nonempty_of_natCard_eq_four_mul_add_two`: every cyclic group of order
  `4g + 2` has a generating vector of signature `(0; 2, 2g + 1, 4g + 2)`, so the bound is attained.

## References

* A. Wiman, *Über die hyperelliptischen Curven und diejenigen vom Geschlechte p = 3, welche
  eindeutige Transformationen in sich zulassen*, Bihang Kongl. Svenska Vetenskaps-Akademiens
  Handlingar 21 (1895), 1–23.
* W. J. Harvey, *Cyclic groups of automorphisms of a compact Riemann surface*, Quart. J. Math.
  Oxford (2) 17 (1966), 86–97.
-/

public section

open Finset

namespace TauCeti

namespace Signature

variable {σ : Signature} {n : ℕ}

/-! ### Three periods any two of which have the same `lcm` -/

/-- The integer inequality behind the three-period case: positive integers `w ≤ v ≤ u` with
`u v w ≤ n` and `2u ≤ n` satisfy `2(u + v + w) < n + 6`, except when `w = 1`, `v = 2` and
`n = 2u`. -/
private theorem two_mul_add_add_lt_or {u v w : ℕ} (hw : 1 ≤ w) (hwv : w ≤ v) (hvu : v ≤ u)
    (huvw : u * v * w ≤ n) (hu : 2 * u ≤ n) :
    2 * (u + v + w) < n + 6 ∨ w = 1 ∧ v = 2 ∧ n = 2 * u := by
  rcases (by omega : w = 1 ∨ 2 ≤ w) with rfl | hw2
  · rcases (by omega : v = 1 ∨ v = 2 ∨ 3 ≤ v) with rfl | rfl | hv3
    · omega
    · omega
    -- `(u - 2)(v - 2) ≥ 1` gives `u v ≥ 2u + 2v - 3`.
    · left
      nlinarith
  -- All three are at least `2`: put `u = z + 2`, `v = y + 2`, `w = x + 2`.
  · left
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' hw2
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' (hw2.trans hwv)
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' ((hw2.trans hwv).trans hvu)
    nlinarith [Nat.zero_le (x * y * z), Nat.zero_le (x * y), Nat.zero_le (y * z),
      Nat.zero_le (x * z)]

/-- **Three periods.** If `2 ≤ a ≤ b ≤ c` and any two of `a, b, c` have `lcm` equal to `n > 0`,
then `1/a + 1/b + 1/c < 1/2 + 3/n` unless `(a, b, c) = (2, 2g + 1, 4g + 2)` for some `g`. -/
private theorem inv_add_inv_add_inv_lt_or {a b c : ℕ} (hn : 0 < n) (ha : 2 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hlbc : Nat.lcm b c = n) (hlac : Nat.lcm a c = n) (hlab : Nat.lcm a b = n) :
    (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ < 1 / 2 + 3 / n ∨
      ∃ g, a = 2 ∧ b = 2 * g + 1 ∧ c = 4 * g + 2 := by
  have had : a ∣ n := hlab ▸ Nat.dvd_lcm_left a b
  have hbd : b ∣ n := hlab ▸ Nat.dvd_lcm_right a b
  have hcd : c ∣ n := hlac ▸ Nat.dvd_lcm_right a c
  have huv := Nat.coprime_div_div_of_lcm_eq hlab hn.ne'
  have huw := Nat.coprime_div_div_of_lcm_eq hlac hn.ne'
  have hvw := Nat.coprime_div_div_of_lcm_eq hlbc hn.ne'
  have hu := (Nat.mul_div_cancel' had).symm
  have hv := (Nat.mul_div_cancel' hbd).symm
  have hw := (Nat.mul_div_cancel' hcd).symm
  -- The cofactors `u = n / a`, `v = n / b` and `w = n / c`.
  generalize n / a = u at huv huw hu
  generalize n / b = v at huv hvw hv
  generalize n / c = w at huw hvw hw
  have huvw : u * v * w ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left huw hvw)
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd huv (Dvd.intro_left a hu.symm) (Dvd.intro_left b hv.symm))
    (Dvd.intro_left c hw.symm)
  have hc0 : 0 < c := by omega
  have hb0 : 0 < b := by omega
  have hwv : w ≤ v := Nat.le_of_mul_le_mul_left
    (hw.symm.trans hv |>.trans_le (Nat.mul_le_mul_right v hbc)) hc0
  have hvu : v ≤ u := Nat.le_of_mul_le_mul_left
    (hv.symm.trans hu |>.trans_le (Nat.mul_le_mul_right u hab)) hb0
  have hw1 : 1 ≤ w := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have h2u : 2 * u ≤ n := hu ▸ Nat.mul_le_mul_right u ha
  rcases two_mul_add_add_lt_or hw1 hwv hvu (Nat.le_of_dvd hn huvw) h2u with hlt | ⟨rfl, rfl, hn2⟩
  · left
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    have hlt : (2 * (u + v + w) : ℚ) < n + 6 := by exact_mod_cast hlt
    have hinv {x y : ℕ} (hxy : n = x * y) : (x : ℚ)⁻¹ = y / n := by
      obtain ⟨hx, hy⟩ := Nat.mul_ne_zero_iff.1 (hxy ▸ hn.ne')
      rw [hxy, Nat.cast_mul]
      field_simp
    rw [hinv hu, hinv hv, hinv hw]
    field_simp
    linarith
  · right
    obtain ⟨g, rfl⟩ := Nat.coprime_two_right.1 huv
    refine ⟨g, ?_, ?_, ?_⟩ <;> nlinarith

/-- For a signature with periods `[a, b, c]` whose `lcm` with any one period left out is `n`, any
two of the periods have `lcm` equal to `n`. -/
private theorem lcm_eq_of_periods_eq_three {a b c : ℕ} (hp : σ.periods = [a, b, c])
    (h2 : ∀ j, (univ.erase j).lcm σ.m = n) :
    Nat.lcm b c = n ∧ Nat.lcm a c = n ∧ Nat.lcm a b = n := by
  cases σ with | mk h r m _ _ =>
  obtain rfl : r = 3 := by simpa [periods_def] using congrArg List.length hp
  simp only [periods_def, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · simpa [lcm_eq_nat_lcm, show univ.erase (0 : Fin 3) = {1, 2} by decide] using h2 0
  · simpa [lcm_eq_nat_lcm, show univ.erase (1 : Fin 3) = {0, 2} by decide] using h2 1
  · simpa [lcm_eq_nat_lcm, show univ.erase (2 : Fin 3) = {0, 1} by decide] using h2 2

/-- For a signature with periods `[a, b, c, d]` whose `lcm` with any one period left out is `n`,
the `lcm` of `a, b, c` and the `lcm` of `b, c, d` are both `n`. -/
private theorem lcm_eq_of_periods_eq_four {a b c d : ℕ} (hp : σ.periods = [a, b, c, d])
    (h2 : ∀ j, (univ.erase j).lcm σ.m = n) :
    Nat.lcm a (Nat.lcm b c) = n ∧ Nat.lcm b (Nat.lcm c d) = n := by
  cases σ with | mk h r m _ _ =>
  obtain rfl : r = 4 := by simpa [periods_def] using congrArg List.length hp
  simp only [periods_def, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at hp
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
  refine ⟨?_, ?_⟩
  · simpa [lcm_eq_nat_lcm, show univ.erase (3 : Fin 4) = {0, 1, 2} by decide] using h2 3
  · simpa [lcm_eq_nat_lcm, show univ.erase (0 : Fin 4) = {1, 2, 3} by decide] using h2 0

/-- **Wiman's inequality from Harvey's conditions.** Let `σ` be a hyperbolic signature whose
periods have `lcm` equal to `n > 0` when the quotient genus is `0`, and whose `lcm` does not drop
when any one period is left out. Then `μ(σ) > 1/2 - 3/n`, unless `σ = (0; 2, 2g + 1, 4g + 2)`. -/
private theorem one_half_sub_three_div_lt_mu_or (hn : 0 < n) (hσ : σ.IsHyperbolic)
    (h0 : σ.h = 0 → univ.lcm σ.m = n) (h2 : ∀ j, (univ.erase j).lcm σ.m = univ.lcm σ.m) :
    1 / 2 - 3 / (n : ℚ) < σ.mu ∨ σ.h = 0 ∧ ∃ g, σ.periods = [2, 2 * g + 1, 4 * g + 2] := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  by_cases hμ : 1 / 2 ≤ σ.mu
  · left
    have : (0 : ℚ) < 3 / n := by positivity
    linarith
  push Not at hμ
  have hh := h_eq_zero_of_mu_lt_one_half hσ hμ
  have h2' : ∀ j, (univ.erase j).lcm σ.m = n := fun j => (h2 j).trans (h0 hh)
  obtain ⟨-, ⟨a, b, c, hp, -⟩ | ⟨m, hm, hp⟩ | hp | hp | hp⟩ := (mu_lt_one_half_iff hσ).1 hμ
  · obtain ⟨hbc, hac, hab⟩ := lcm_eq_of_periods_eq_three hp h2'
    have hs := σ.isChain_two_cons_periods
    rw [hp] at hs
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hs
    rcases inv_add_inv_add_inv_lt_or hn hs.1 hs.2.1 hs.2.2 hbc hac hab with hlt |
      ⟨g, rfl, rfl, rfl⟩
    · left
      rw [mu_eq_of_periods_eq hp, hh]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_zero]
      linarith
    · exact Or.inr ⟨hh, g, hp⟩
  -- `(0; 2, 2, 2, m)` would need `m ∣ lcm (2, 2, 2) = 2`.
  · obtain ⟨h3, h0'⟩ := lcm_eq_of_periods_eq_four hp h2'
    have hn2 : n = 2 := by rw [← h3]; norm_num
    have hmn : m ∣ n := h0' ▸ (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)
    have := Nat.le_of_dvd hn hmn
    omega
  -- `(0; 2, 2, 3, 3)` forces `n = 6`, where `μ = 1/3 > 0 = 1/2 - 3/6`.
  · obtain ⟨h3, -⟩ := lcm_eq_of_periods_eq_four hp h2'
    obtain rfl : n = 6 := by rw [← h3]; norm_num
    left
    rw [mu_eq_of_periods_eq hp, hh]
    norm_num
  -- `(0; 2, 2, 3, 4)` and `(0; 2, 2, 3, 5)` would need `lcm (2, 3, 4) = lcm (2, 2, 3)`,
  -- respectively `lcm (2, 3, 5) = lcm (2, 2, 3)`.
  · obtain ⟨h3, h0'⟩ := lcm_eq_of_periods_eq_four hp h2'
    rw [← h3] at h0'
    norm_num at h0'
  · obtain ⟨h3, h0'⟩ := lcm_eq_of_periods_eq_four hp h2'
    rw [← h3] at h0'
    norm_num at h0'

/-- A group of order `4g + 2` acting with signature `(0; 2, 2g + 1, 4g + 2)` acts in genus `g`:
the rational genus `1 + n μ(σ)/2` at `n = 4g + 2` is `g`. -/
theorem genusOfOrder_four_mul_add_two {g : ℕ} (hh : σ.h = 0)
    (hp : σ.periods = [2, 2 * g + 1, 4 * g + 2]) : σ.genusOfOrder (4 * g + 2) = g := by
  rw [genusOfOrder_def, mu_eq_of_periods_eq hp, hh]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  have : (2 * g + 1 : ℚ) ≠ 0 := by positivity
  have : (4 * g + 2 : ℚ) = 2 * (2 * g + 1) := by ring
  rw [this]
  field_simp
  ring

end Signature

namespace GenVector

/-- **Wiman's bound is attained.** Every cyclic group of order `4g + 2` has a generating vector of
signature `(0; 2, 2g + 1, 4g + 2)`, so it acts in genus `g`
(`TauCeti.Signature.genusOfOrder_four_mul_add_two`). For `ZMod (4g + 2)` the vector is
`(2g + 1, 2g, 1)` in additive notation, whose entries have orders `2`, `2g + 1` and `4g + 2` and
sum to `4g + 2 = 0`. -/
theorem nonempty_of_natCard_eq_four_mul_add_two {G : Type*} [Group G] [IsCyclic G] {σ : Signature}
    {g : ℕ} (hG : Nat.card G = 4 * g + 2) (hh : σ.h = 0)
    (hp : σ.periods = [2, 2 * g + 1, 4 * g + 2]) : Nonempty (GenVector G σ) := by
  have hg : 1 ≤ g := by
    have := σ.two_le_of_mem_periods (x := 2 * g + 1) (by simp [hp])
    omega
  have hn : 4 * g + 2 ≠ 0 := by omega
  have h2 : 4 * g + 2 = 2 * (2 * g + 1) := by ring
  obtain ⟨e⟩ : Nonempty (Multiplicative (ZMod (4 * g + 2)) ≃* G) :=
    hG ▸ ⟨zmodCyclicMulEquiv ‹IsCyclic G›⟩
  refine ⟨((triangleEquiv hh hp).symm ⟨(.ofAdd ((2 * g + 1 : ℕ) : ZMod (4 * g + 2)),
    .ofAdd ((2 * g : ℕ) : ZMod (4 * g + 2)), .ofAdd 1), ?_, ?_, ?_, ?_, ?_⟩).map e⟩
  · rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ hn, h2, Nat.gcd_mul_left_left,
      Nat.mul_div_cancel _ (by omega)]
  · rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ hn, h2, Nat.gcd_mul_left]
    simp
  · rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  · rw [← ofAdd_add, ← ofAdd_add, ofAdd_eq_one, ← ZMod.natCast_self (4 * g + 2)]
    push_cast
    ring
  · refine Subgroup.eq_top_of_natCard_dvd_lcm_orderOf _ (s := {()})
      (g := fun _ => .ofAdd (1 : ZMod (4 * g + 2)))
      (fun _ _ => Subgroup.subset_closure (by simp)) ?_
    simp [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

variable {G : Type*} [Group G] [Finite G] [IsCyclic G] {σ : Signature}

/-- A finite cyclic group with a generating vector of signature `(0; 2, 2g + 1, 4g + 2)` has
order `lcm (2, 2g + 1) = 4g + 2`, so it attains Wiman's bound. -/
private theorem natCard_eq_four_mul_genusOfOrder_add_two (v : GenVector G σ) {g : ℕ}
    (hh : σ.h = 0) (hp : σ.periods = [2, 2 * g + 1, 4 * g + 2]) :
    (Nat.card G : ℚ) = 4 * σ.genusOfOrder (Nat.card G) + 2 := by
  obtain ⟨-, h0, h2, -⟩ := nonempty_iff_of_isCyclic.1 ⟨v⟩
  obtain ⟨-, -, hab⟩ := Signature.lcm_eq_of_periods_eq_three hp fun j => (h2 j).trans (h0 hh)
  have hn : Nat.card G = 4 * g + 2 := by
    rw [← hab, Nat.Coprime.lcm_eq_mul (by simp)]
    ring
  rw [hn, Signature.genusOfOrder_four_mul_add_two hh hp]
  push_cast
  ring

/-- A finite cyclic group of order `n` with a generating vector of hyperbolic signature `σ`, for
the genus `g = 1 + n μ(σ)/2`, has `n < 4g + 2` unless `σ = (0; 2, 2k + 1, 4k + 2)` for some `k`. -/
private theorem natCard_lt_or (v : GenVector G σ) (hσ : σ.IsHyperbolic) :
    (Nat.card G : ℚ) < 4 * σ.genusOfOrder (Nat.card G) + 2 ∨
      σ.h = 0 ∧ ∃ g, σ.periods = [2, 2 * g + 1, 4 * g + 2] := by
  obtain ⟨-, h0, h2, -⟩ := nonempty_iff_of_isCyclic.1 ⟨v⟩
  refine (Signature.one_half_sub_three_div_lt_mu_or Nat.card_pos hσ h0 h2).imp_left fun hlt => ?_
  have hnq : (0 : ℚ) < Nat.card G := by exact_mod_cast Nat.card_pos
  field_simp at hlt
  rw [Signature.genusOfOrder_def]
  linarith

end GenVector

open GenVector in
/-- **Wiman's bound.** A cyclic group of order `n` with a generating vector of hyperbolic
signature `σ` has `n ≤ 4g + 2` for the genus `g = 1 + n μ(σ)/2` of the corresponding action. For
an infinite group, `n = 0` and the statement is trivial. -/
theorem wiman {G : Type*} [Group G] [IsCyclic G] {σ : Signature} (v : GenVector G σ)
    (hσ : σ.IsHyperbolic) : (Nat.card G : ℚ) ≤ 4 * σ.genusOfOrder (Nat.card G) + 2 := by
  cases finite_or_infinite G
  · obtain hlt | ⟨hh, g, hp⟩ := natCard_lt_or v hσ
    · exact hlt.le
    · exact (natCard_eq_four_mul_genusOfOrder_add_two v hh hp).le
  · rw [Nat.card_eq_zero_of_infinite, Signature.genusOfOrder_zero]
    norm_num

open GenVector in
/-- **Equality in Wiman's bound.** A cyclic group of order `n` with a generating vector of
hyperbolic signature `σ` attains `n = 4g + 2`, for the genus `g = 1 + n μ(σ)/2`, exactly when
`σ = (0; 2, 2k + 1, 4k + 2)` for some `k`. -/
theorem wiman_eq_iff {G : Type*} [Group G] [IsCyclic G] {σ : Signature}
    (v : GenVector G σ) (hσ : σ.IsHyperbolic) :
    (Nat.card G : ℚ) = 4 * σ.genusOfOrder (Nat.card G) + 2 ↔
      σ.h = 0 ∧ ∃ g, σ.periods = [2, 2 * g + 1, 4 * g + 2] := by
  cases finite_or_infinite G
  · exact ⟨fun heq => (natCard_lt_or v hσ).resolve_left heq.not_lt,
      fun ⟨hh, _, hp⟩ => natCard_eq_four_mul_genusOfOrder_add_two v hh hp⟩
  -- An infinite cyclic group has no element of order `2`, so it has no such generating vector.
  · rw [Nat.card_eq_zero_of_infinite, Signature.genusOfOrder_zero]
    refine ⟨fun h => by norm_num at h, fun ⟨_, _, hp⟩ => ?_⟩
    obtain ⟨x, hx⟩ : ∃ x : G, orderOf x = 2 :=
      ⟨v.c (Fin.cast (σ.r_eq_three_of_periods_eq hp).symm 0), by
        rw [v.orderOf_c, σ.m_cast_eq_of_periods_eq hp]
        rfl⟩
    have hx1 : x ≠ 1 := by
      rintro rfl
      simp at hx
    rw [orderOf_eq_zero (not_isOfFinOrder_of_isMulTorsionFree hx1)] at hx
    omega

/-- **The `μ`-form of Wiman's bound.** A finite cyclic group `G` with a generating vector of
hyperbolic signature `σ` satisfies `μ(σ) ≥ 1/2 - 3/|G|`. This is `TauCeti.wiman` read through the
Riemann–Hurwitz relation `2g - 2 = |G| μ(σ)`. -/
theorem wiman_mu_ge {G : Type*} [Group G] [Finite G] [IsCyclic G] {σ : Signature}
    (v : GenVector G σ) (hσ : σ.IsHyperbolic) :
    (1 / 2 : ℚ) - 3 / (Nat.card G : ℚ) ≤ σ.mu := by
  have hw := wiman v hσ
  have hRH := σ.two_mul_genusOfOrder_sub_two (Nat.card G)
  have hn : (0 : ℚ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have h1 : (Nat.card G : ℚ) / 2 - 3 ≤ (Nat.card G : ℚ) * σ.mu := by linarith
  have h2 : (Nat.card G : ℚ) * (1 / 2 - 3 / (Nat.card G : ℚ)) =
      (Nat.card G : ℚ) / 2 - 3 := by
    field_simp [ne_of_gt hn]
  have h3 : (Nat.card G : ℚ) * (1 / 2 - 3 / (Nat.card G : ℚ)) ≤
      (Nat.card G : ℚ) * σ.mu := by
    rw [h2]; exact h1
  exact (mul_le_mul_iff_of_pos_left hn).mp h3

/-! ### Examples -/

/-- Wiman's bound is attained in every genus `g ≥ 2`: the cyclic group of order `4g + 2` has a
generating vector of a hyperbolic signature whose genus is `g`. -/
example {g : ℕ} (hg : 2 ≤ g) : ∃ σ : Signature, σ.IsHyperbolic ∧
    σ.genusOfOrder (4 * g + 2) = g ∧
      Nonempty (GenVector (Multiplicative (ZMod (4 * g + 2))) σ) := by
  have hl : ∀ x ∈ [2, 2 * g + 1, 4 * g + 2], 2 ≤ x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hp : (Signature.ofList 0 _ hl).periods = [2, 2 * g + 1, 4 * g + 2] :=
    Signature.periods_ofList_of_sortedLE
      (by simpa [List.sortedLE_cons, List.sortedLE_nil] using by omega)
  have hgen := Signature.genusOfOrder_four_mul_add_two Signature.h_ofList hp
  refine ⟨_, ((Signature.ofList 0 _ hl).one_lt_genusOfOrder_iff (n := 4 * g + 2) (by omega)).1 ?_,
    hgen, GenVector.nonempty_of_natCard_eq_four_mul_add_two (by simp) Signature.h_ofList hp⟩
  rw [hgen]
  exact_mod_cast hg

/-- `C₆` acting with signature `(0; 2, 2, 3, 3)`, in genus `2`, stays strictly below Wiman's bound
`4 · 2 + 2 = 10`, although `μ = 1/3 < 1/2`. -/
example (v : GenVector (Multiplicative (ZMod 6)) (Signature.ofList 0 [2, 2, 3, 3] (by simp))) :
    (Nat.card (Multiplicative (ZMod 6)) : ℚ) <
      4 * (Signature.ofList 0 [2, 2, 3, 3] (by simp)).genusOfOrder
        (Nat.card (Multiplicative (ZMod 6))) + 2 := by
  have hσ : (Signature.ofList 0 [2, 2, 3, 3] (by simp)).IsHyperbolic := by
    rw [Signature.isHyperbolic_iff, Signature.mu_ofList]
    norm_num
  refine (wiman v hσ).lt_of_ne fun h => ?_
  obtain ⟨-, g, hp⟩ := (wiman_eq_iff v hσ).1 h
  simpa using congrArg List.length hp

end TauCeti
