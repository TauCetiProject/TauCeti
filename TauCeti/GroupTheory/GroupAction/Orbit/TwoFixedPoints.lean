/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Rat
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.NumberTheory.ADEInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.GroupAction.CardCommute

/-!
# Actions in which every nonidentity element fixes exactly two points

Let a finite group `G` act on a set `X` so that every nonidentity element of `G` fixes exactly two
points of `X`. Two actions of this kind are classical: a finite group of rotations of `ℝ³` acting
on its *poles*, the unit vectors on the axes of its nonidentity rotations; and a finite subgroup of
`PGL₂(K)`, for `K` algebraically closed of characteristic prime to the order of the subgroup,
acting on the points of the projective line fixed by its nonidentity elements. The counting
argument below is the one shared by Klein's classification of the finite rotation groups and by
Dickson's classification of the finite subgroups of `PGL₂(K)` of order prime to the
characteristic.

Counting the pairs `(g, x)` with `g • x = x` by Burnside's lemma gives the **double count**

`|X| + 2 (|G| - 1) = s |G|`,

where `s` is the number of orbits: the identity fixes all of `X`, and each of the other `|G| - 1`
elements exactly two points. If the orbits have stabilizers of orders `m₁, …, mₛ`, the class
formula `|X| = Σⱼ |G| / mⱼ` (`TauCeti.card_eq_finsum_card_group_div_cardStabilizerOnOrbit`) turns
this into the **pole-orbit equation**

`Σⱼ (1 - 1 / mⱼ) = 2 - 2 / |G|`.

When moreover every point of `X` is fixed by some nonidentity element, as is the case for the
poles, each `mⱼ ≥ 2`, so each summand lies in `[1/2, 1)`, while for nontrivial `G` the right side
lies in `[1, 2)`; hence `s = 2` or `s = 3`. When `s = 2` the equation forces `m₁ = m₂ = |G|`, so
`G` fixes every point. When `s = 3`, ordering the stabilizer orders as `m₁ ≤ m₂ ≤ m₃`, the equation
reads `1/m₁ + 1/m₂ + 1/m₃ = 1 + 2/|G| > 1`, whose solutions are classified in Mathlib
(`Rat.one_lt_one_div_add_one_div_add_one_div_iff`). Since every `mⱼ ≥ 2`, the triple is
`(2, 2, n)`, `(2, 3, 3)`, `(2, 3, 4)` or `(2, 3, 5)`, and the equation then fixes
`|G| = 2n, 12, 24, 60`: the orders of the dihedral, tetrahedral, octahedral and icosahedral groups.
In particular three orbits force `|G|` to be even, so a group of odd order fixes every point.

## Main results

All declarations are in the namespace `TauCeti`. The hypothesis that each nonidentity element
fixes exactly two points is `∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2`, and the hypothesis that
each point is fixed by a nonidentity element is `∀ x : X, ∃ g : G, g ≠ 1 ∧ g • x = x`.

* `finite_of_forall_natCard_fixedBy_eq_two`, `nonempty_of_forall_natCard_fixedBy_eq_two`: under
  these hypotheses `X` is finite when `G` is, and nonempty when `G` is nontrivial.
* `one_lt_cardStabilizerOnOrbit`: every orbit has a stabilizer of order at least `2`.
* `natCard_add_two_mul_eq_of_forall_natCard_fixedBy_eq_two`: the double count
  `|X| + 2 (|G| - 1) = s |G|`.
* `finsum_one_sub_inv_cardStabilizerOnOrbit_eq_two_sub_two_div_natCard`: the pole-orbit equation
  `Σ_ω (1 - 1 / m_ω) = 2 - 2 / |G|`, with the stabilizer orders read off as
  `TauCeti.cardStabilizerOnOrbit`.
* `natCard_orbitRel_quotient_eq_two_or_three`: there are two or three orbits.
* `stabilizer_eq_top_of_natCard_orbitRel_quotient_eq_two`: with two orbits, `G` fixes every point.
* `exists_equiv_cardStabilizerOnOrbit_of_natCard_orbitRel_quotient_eq_three`: with three orbits,
  the stabilizer orders and `|G|` are `(2, 2, n; 2n)`, `(2, 3, 3; 12)`, `(2, 3, 4; 24)` or
  `(2, 3, 5; 60)`.
* `even_natCard_of_natCard_orbitRel_quotient_eq_three`, `stabilizer_eq_top_of_odd_natCard`: three
  orbits force even order, so a group of odd order fixes every point.

## References

* M. Artin, *Algebra*, second edition, Pearson, 2011, Section 6.12 (the finite subgroups of the
  rotation group, counted through their poles).
* L. E. Dickson, *Linear Groups with an Exposition of the Galois Field Theory*, Teubner, 1901,
  §256 (the finite subgroups of the projective linear group of order prime to the
  characteristic).
-/

public section

open MulAction

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X]

/-- **The points are finite in number.** If a finite group `G` acts on `X` so that every
nonidentity element fixes exactly two points and every point is fixed by a nonidentity element,
then `X` is finite: it is the union of the fixed-point sets of the nonidentity elements. -/
theorem finite_of_forall_natCard_fixedBy_eq_two [Finite G]
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (hpole : ∀ x : X, ∃ g : G, g ≠ 1 ∧ g • x = x) : Finite X := by
  refine Set.finite_univ_iff.mp ((Set.finite_iUnion
    (f := fun g : {g : G // g ≠ 1} ↦ fixedBy X (g : G)) fun g ↦ ?_).subset ?_)
  · exact Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero (by rw [hfix g g.property]; norm_num))
  · rintro x -
    obtain ⟨g, hg, hgx⟩ := hpole x
    exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, hgx⟩

/-- If every nonidentity element of a nontrivial group fixes exactly two points of `X`, then `X` is
nonempty. -/
theorem nonempty_of_forall_natCard_fixedBy_eq_two [Nontrivial G]
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2) : Nonempty X := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨⟨x, -⟩⟩ := (Nat.card_pos_iff.mp (by rw [hfix g hg]; norm_num)).1
  exact ⟨x⟩

/-- **Every orbit has a stabilizer of order at least `2`** when every point is fixed by a
nonidentity element of the finite group `G`. -/
theorem one_lt_cardStabilizerOnOrbit [Finite G] (hpole : ∀ x : X, ∃ g : G, g ≠ 1 ∧ g • x = x)
    (ω : orbitRel.Quotient G X) : 1 < cardStabilizerOnOrbit ω := by
  induction ω using Quotient.inductionOn with | h x => ?_
  rw [cardStabilizerOnOrbit_mk]
  obtain ⟨g, hg, hgx⟩ := hpole x
  have : Nontrivial (stabilizer G x) :=
    ⟨⟨g, mem_stabilizer_iff.mpr hgx⟩, 1, fun h ↦ hg (congrArg Subtype.val h)⟩
  exact Finite.one_lt_card

variable (G X) in
/-- **The double count of fixed points.** If every nonidentity element of a finite group `G` fixes
exactly two points of a finite `G`-set `X`, and `X` has `s` orbits, then
`|X| + 2 (|G| - 1) = s |G|`. -/
theorem natCard_add_two_mul_eq_of_forall_natCard_fixedBy_eq_two [Finite G] [Finite X]
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2) :
    Nat.card X + 2 * (Nat.card G - 1) = Nat.card (orbitRel.Quotient G X) * Nat.card G := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  have := Fintype.ofFinite (orbitRel.Quotient G X)
  -- By Burnside's lemma both sides count the pairs `(g, x)` with `g x = x`: the identity fixes all
  -- points, and each of the `|G| - 1` other elements exactly two.
  have hB := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  simp only [Fintype.card_eq_nat_card] at hB
  have hfix' : ∑ g ∈ Finset.univ.erase (1 : G), Nat.card (fixedBy X g) =
      2 * (Nat.card G - 1) := by
    rw [Finset.sum_congr rfl fun g hg ↦ hfix g (Finset.ne_of_mem_erase hg)]
    simp [Finset.card_erase_of_mem, mul_comm]
  rw [← hB, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1), hfix']
  simp

variable (G X) in
/-- **The pole-orbit equation.** If every nonidentity element of a finite group `G` fixes exactly
two points of a finite `G`-set `X`, the orders `m_ω` of the stabilizers of its orbits `ω` satisfy
`Σ_ω (1 - 1 / m_ω) = 2 - 2 / |G|`. -/
theorem finsum_one_sub_inv_cardStabilizerOnOrbit_eq_two_sub_two_div_natCard [Finite G]
    [Finite X] (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2) :
    ∑ᶠ ω : orbitRel.Quotient G X, (1 - (cardStabilizerOnOrbit ω : ℚ)⁻¹) =
      2 - 2 / Nat.card G := by
  classical
  have := Fintype.ofFinite (orbitRel.Quotient G X)
  have hN : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  -- Divide the class formula by `|G|`, then use the double count.
  have hsum : ∑ ω : orbitRel.Quotient G X, (cardStabilizerOnOrbit ω : ℚ)⁻¹ =
      Nat.card X / Nat.card G := by
    rw [card_eq_finsum_card_group_div_cardStabilizerOnOrbit G X ℚ, finsum_eq_sum_of_fintype,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [div_div_cancel_left₀ hN.ne']
  have hcount : (Nat.card X : ℚ) + 2 * (Nat.card G - 1) =
      Nat.card (orbitRel.Quotient G X) * Nat.card G := by
    have h := congrArg (Nat.cast : ℕ → ℚ)
      (natCard_add_two_mul_eq_of_forall_natCard_fixedBy_eq_two G X hfix)
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne')] at h
    exact h
  rw [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
    Fintype.card_eq_nat_card, nsmul_eq_mul, mul_one]
  field_simp
  linear_combination -hcount

/-- For a finite group `G`, each term `1 - 1 / m_ω` of the pole-orbit equation is at most
`1 - 1 / |G|`. -/
private theorem one_sub_inv_cardStabilizerOnOrbit_le [Finite G] (ω : orbitRel.Quotient G X) :
    1 - (cardStabilizerOnOrbit ω : ℚ)⁻¹ ≤ 1 - (Nat.card G : ℚ)⁻¹ := by
  have hpos : (0 : ℚ) < cardStabilizerOnOrbit ω := by
    induction ω using Quotient.inductionOn with | h x =>
      rw [cardStabilizerOnOrbit_mk]; exact_mod_cast Nat.card_pos
  have hle : (cardStabilizerOnOrbit ω : ℚ) ≤ Nat.card G := by
    exact_mod_cast cardStabilizerOnOrbit_le_card ω
  linarith [inv_anti₀ hpos hle]

/-- When every point is fixed by a nonidentity element of the finite group `G`, each term
`1 - 1 / m_ω` of the pole-orbit equation is at least `1/2`. -/
private theorem one_half_le_one_sub_inv_cardStabilizerOnOrbit [Finite G]
    (hpole : ∀ x : X, ∃ g : G, g ≠ 1 ∧ g • x = x) (ω : orbitRel.Quotient G X) :
    (1 : ℚ) / 2 ≤ 1 - (cardStabilizerOnOrbit ω : ℚ)⁻¹ := by
  have h2 : (2 : ℚ) ≤ cardStabilizerOnOrbit ω := by
    exact_mod_cast one_lt_cardStabilizerOnOrbit hpole ω
  linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 2) h2]

variable (G X) in
/-- **There are two or three orbits.** If a nontrivial finite group `G` acts on `X` so that every
nonidentity element fixes exactly two points and every point is fixed by a nonidentity element,
then `X` has two or three orbits. -/
theorem natCard_orbitRel_quotient_eq_two_or_three [Finite G] [Nontrivial G]
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (hpole : ∀ x : X, ∃ g : G, g ≠ 1 ∧ g • x = x) :
    Nat.card (orbitRel.Quotient G X) = 2 ∨ Nat.card (orbitRel.Quotient G X) = 3 := by
  classical
  have := finite_of_forall_natCard_fixedBy_eq_two hfix hpole
  have := Fintype.ofFinite (orbitRel.Quotient G X)
  have heq := finsum_one_sub_inv_cardStabilizerOnOrbit_eq_two_sub_two_div_natCard G X hfix
  rw [finsum_eq_sum_of_fintype] at heq
  set s := Nat.card (orbitRel.Quotient G X)
  have hcard : (Finset.univ : Finset (orbitRel.Quotient G X)).card = s := by
    rw [Finset.card_univ, Fintype.card_eq_nat_card]
  -- Each term of the pole-orbit equation lies in `[1/2, 1 - 1/|G|]`, while its right side
  -- `2 - 2 / |G|` lies in `[1, 2)`.
  have hN : (2 : ℚ) ≤ Nat.card G := by exact_mod_cast Finite.one_lt_card
  have hlo : (s : ℚ) * (1 / 2) ≤ 2 - 2 / Nat.card G := by
    rw [← heq, ← hcard, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun ω _ ↦
      one_half_le_one_sub_inv_cardStabilizerOnOrbit hpole ω
  have hhi : 2 - 2 / (Nat.card G : ℚ) ≤ s * (1 - (Nat.card G : ℚ)⁻¹) := by
    rw [← heq, ← hcard, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun ω _ ↦ one_sub_inv_cardStabilizerOnOrbit_le ω
  have hs4 : (s : ℚ) < 4 := by
    have : (0 : ℚ) < 2 / Nat.card G := div_pos two_pos (by linarith)
    linarith
  -- `2 (1 - 1/|G|) ≤ s (1 - 1/|G|)` with `1 - 1/|G| > 0`.
  have hinv : (Nat.card G : ℚ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hN
  have hs2 : (2 : ℚ) ≤ s := by
    rw [div_eq_mul_inv, ← mul_one_sub] at hhi
    exact le_of_mul_le_mul_right hhi (by linarith)
  have hs4' : s < 4 := by exact_mod_cast hs4
  have hs2' : 2 ≤ s := by exact_mod_cast hs2
  omega

/-- **With two orbits, every point is fixed by all of `G`.** If every nonidentity element of a
finite group `G` fixes exactly two points of `X`, and `X` has exactly two orbits, then the
stabilizer of every point is `G`. -/
theorem stabilizer_eq_top_of_natCard_orbitRel_quotient_eq_two [Finite G]
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (h : Nat.card (orbitRel.Quotient G X) = 2) (x : X) : stabilizer G x = ⊤ := by
  classical
  -- Two orbits of a finite group make `X` finite.
  have : Finite (orbitRel.Quotient G X) := Nat.finite_of_card_ne_zero (by omega)
  have := Finite.of_finite_mulAction_orbitRel_quotient G X
  have := Fintype.ofFinite (orbitRel.Quotient G X)
  have heq := finsum_one_sub_inv_cardStabilizerOnOrbit_eq_two_sub_two_div_natCard G X hfix
  rw [finsum_eq_sum_of_fintype] at heq
  -- With two orbits of stabilizer orders `m₁, m₂ ≤ |G|`, the pole-orbit equation reads
  -- `1 / m₁ + 1 / m₂ = 2 / |G|`: the terms `1 / m_ω - 1 / |G|` are nonnegative and sum to zero, so
  -- they all vanish.
  have hzero : ∑ ω : orbitRel.Quotient G X,
      ((cardStabilizerOnOrbit ω : ℚ)⁻¹ - (Nat.card G : ℚ)⁻¹) = 0 := by
    have hcard : (Finset.univ : Finset (orbitRel.Quotient G X)).card = 2 := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, h]
    have hsplit : ∑ ω : orbitRel.Quotient G X,
        ((cardStabilizerOnOrbit ω : ℚ)⁻¹ - (Nat.card G : ℚ)⁻¹) =
          2 - ∑ ω : orbitRel.Quotient G X, (1 - (cardStabilizerOnOrbit ω : ℚ)⁻¹) -
            2 * (Nat.card G : ℚ)⁻¹ := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        hcard]
      ring
    rw [hsplit, heq, div_eq_mul_inv]
    ring
  have hnonneg (ω : orbitRel.Quotient G X) :
      0 ≤ (cardStabilizerOnOrbit ω : ℚ)⁻¹ - (Nat.card G : ℚ)⁻¹ := by
    linarith [one_sub_inv_cardStabilizerOnOrbit_le ω]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦ hnonneg ω).mp hzero
    (Quotient.mk'' x) (Finset.mem_univ _)
  rw [cardStabilizerOnOrbit_mk, sub_eq_zero, _root_.inv_inj, Nat.cast_inj] at hterm
  exact (Subgroup.card_eq_iff_eq_top _).mp hterm

/-- The solutions of the three-orbit pole equation. If `2 ≤ a ≤ b ≤ c` and
`1/a + 1/b + 1/c = 1 + 2/N` with `N > 0`, then `(a, b, c; N)` is `(2, 2, c; 2c)`, `(2, 3, 3; 12)`,
`(2, 3, 4; 24)` or `(2, 3, 5; 60)`. -/
private theorem eq_of_inv_add_inv_add_inv_eq_one_add_two_div {a b c N : ℕ} (ha : 2 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hN : 0 < N)
    (h : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ = 1 + 2 / N) :
    a = 2 ∧ b = 2 ∧ N = 2 * c ∨ a = 2 ∧ b = 3 ∧ c = 3 ∧ N = 12 ∨
      a = 2 ∧ b = 3 ∧ c = 4 ∧ N = 24 ∨ a = 2 ∧ b = 3 ∧ c = 5 ∧ N = 60 := by
  -- The equation says `1/a + 1/b + 1/c > 1`, and Mathlib's classification of the solutions of
  -- this inequality bounds `a`, then `b`, then `c`.
  have hbound : a < 3 ∧ (a = 2 → b < 4) ∧ (a = 2 → b = 3 → c < 6) := by
    have H : (1 : ℚ) < 1 / a + 1 / b + 1 / c := by
      rw [one_div, one_div, one_div, h, lt_add_iff_pos_right]
      positivity
    have := (Rat.one_lt_one_div_add_one_div_add_one_div_iff a b c (by omega) hab hbc).1 H
    omega
  obtain rfl : a = 2 := by omega
  have hN' : (N : ℚ) ≠ 0 := by positivity
  -- In each remaining case the equation is linear in `N`.
  obtain rfl | rfl : b = 2 ∨ b = 3 := by have := hbound.2.1 rfl; omega
  · have hc : (c : ℚ) ≠ 0 := by norm_cast; omega
    norm_num at h
    field_simp at h
    refine Or.inl ⟨rfl, rfl, ?_⟩
    rw [← Nat.cast_inj (R := ℚ)]
    push_cast
    linarith
  · have := hbound.2.2 rfl rfl
    obtain rfl | rfl | rfl : c = 3 ∨ c = 4 ∨ c = 5 := by omega
    all_goals
      norm_num at h ⊢
      field_simp at h
      rw [← Nat.cast_inj (R := ℚ)]
      push_cast
      linarith

variable (G X) in
/-- **The three-orbit case of the pole-orbit equation.** If a finite group `G` acts on `X` so
that every nonidentity element fixes exactly two points and every point is fixed by a nonidentity
element, and `X` has three orbits, they can be listed as `e 0`, `e 1`, `e 2` so that their
stabilizer orders and the order of `G` are `(2, 2, n; 2n)`, `(2, 3, 3; 12)`, `(2, 3, 4; 24)` or
`(2, 3, 5; 60)`: the dihedral, tetrahedral, octahedral and icosahedral cases. -/
theorem exists_equiv_cardStabilizerOnOrbit_of_natCard_orbitRel_quotient_eq_three [Finite G]
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (hpole : ∀ x : X, ∃ g : G, g ≠ 1 ∧ g • x = x)
    (h : Nat.card (orbitRel.Quotient G X) = 3) :
    ∃ e : Fin 3 ≃ orbitRel.Quotient G X,
      cardStabilizerOnOrbit (e 0) = 2 ∧ cardStabilizerOnOrbit (e 1) = 2 ∧
          Nat.card G = 2 * cardStabilizerOnOrbit (e 2) ∨
        cardStabilizerOnOrbit (e 0) = 2 ∧ cardStabilizerOnOrbit (e 1) = 3 ∧
          cardStabilizerOnOrbit (e 2) = 3 ∧ Nat.card G = 12 ∨
        cardStabilizerOnOrbit (e 0) = 2 ∧ cardStabilizerOnOrbit (e 1) = 3 ∧
          cardStabilizerOnOrbit (e 2) = 4 ∧ Nat.card G = 24 ∨
        cardStabilizerOnOrbit (e 0) = 2 ∧ cardStabilizerOnOrbit (e 1) = 3 ∧
          cardStabilizerOnOrbit (e 2) = 5 ∧ Nat.card G = 60 := by
  classical
  have := finite_of_forall_natCard_fixedBy_eq_two hfix hpole
  have := Fintype.ofFinite (orbitRel.Quotient G X)
  -- List the three orbits in increasing order of their stabilizer orders.
  let e₀ : Fin 3 ≃ orbitRel.Quotient G X := (finCongr h.symm).trans (Finite.equivFin _).symm
  let σ := Tuple.sort fun i ↦ cardStabilizerOnOrbit (e₀ i)
  have hmono := Tuple.monotone_sort fun i ↦ cardStabilizerOnOrbit (e₀ i)
  refine ⟨σ.trans e₀, eq_of_inv_add_inv_add_inv_eq_one_add_two_div
    (one_lt_cardStabilizerOnOrbit hpole _) (hmono (by decide : (0 : Fin 3) ≤ 1))
    (hmono (by decide : (1 : Fin 3) ≤ 2)) Nat.card_pos ?_⟩
  have heq := finsum_one_sub_inv_cardStabilizerOnOrbit_eq_two_sub_two_div_natCard G X hfix
  rw [finsum_eq_sum_of_fintype, ← (σ.trans e₀).sum_comp, Fin.sum_univ_three] at heq
  simp only [Equiv.trans_apply] at heq ⊢
  linarith

variable (G X) in
/-- **Three orbits force even order.** If a group `G` acts on `X` so that every nonidentity element
fixes exactly two points and every point is fixed by a nonidentity element, and `X` has three
orbits, then `|G|` is even. For an infinite group this holds because `Nat.card G = 0`. -/
theorem even_natCard_of_natCard_orbitRel_quotient_eq_three
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (hpole : ∀ x : X, ∃ g : G, g ≠ 1 ∧ g • x = x)
    (h : Nat.card (orbitRel.Quotient G X) = 3) : Even (Nat.card G) := by
  obtain hG | hG := finite_or_infinite G
  · obtain ⟨e, he | he | he | he⟩ :=
      exists_equiv_cardStabilizerOnOrbit_of_natCard_orbitRel_quotient_eq_three G X hfix hpole h
    · exact ⟨_, he.2.2.trans (two_mul _)⟩
    all_goals rw [he.2.2.2]; decide
  · simp [Nat.card_eq_zero_of_infinite]

/-- **A group of odd order fixes every point.** If a group `G` of odd order acts on `X` so that
every nonidentity element fixes exactly two points and every point is fixed by a nonidentity
element, then the stabilizer of every point is `G`: there are two orbits, since three orbits force
even order. -/
theorem stabilizer_eq_top_of_odd_natCard
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (hpole : ∀ x : X, ∃ g : G, g ≠ 1 ∧ g • x = x) (hG : Odd (Nat.card G)) (x : X) :
    stabilizer G x = ⊤ := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rintro h; simp [h] at hG)
  obtain ⟨g, hg, -⟩ := hpole x
  have : Nontrivial G := nontrivial_of_ne g 1 hg
  obtain h | h := natCard_orbitRel_quotient_eq_two_or_three G X hfix hpole
  · exact stabilizer_eq_top_of_natCard_orbitRel_quotient_eq_two hfix h x
  · exact absurd (even_natCard_of_natCard_orbitRel_quotient_eq_three G X hfix hpole h)
      (Nat.not_even_iff_odd.mpr hG)

end TauCeti
