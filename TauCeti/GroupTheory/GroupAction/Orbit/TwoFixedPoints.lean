/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Rat
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.DoubleCoset.Mass
import TauCeti.GroupTheory.GroupAction.FixedBy
import TauCeti.GroupTheory.GroupAction.FixedPoints
import TauCeti.GroupTheory.GroupAction.SubMulAction
import TauCeti.NumberTheory.ADEInequality
import TauCeti.Topology.Algebra.GroupAction.FreeLocus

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
formula `|X| = Σⱼ |G| / mⱼ`, in the form `|G| · Σⱼ 1 / mⱼ = |X|` (`TauCeti.natCard_mul_orbitMass`),
turns this into the **pole-orbit equation**

`Σⱼ (1 - 1 / mⱼ) = 2 - 2 / |G|`.

When moreover every point of `X` is fixed by some nonidentity element, as is the case for the
poles, each `mⱼ ≥ 2`, so each summand lies in `[1/2, 1)`, while for nontrivial `G` the right side
lies in `[1, 2)`; hence `s = 2` or `s = 3`. When `s = 2` the equation forces `m₁ = m₂ = |G|`, so
`G` fixes every point. When `s = 3`, ordering the stabilizer orders as `m₁ ≤ m₂ ≤ m₃`, the equation
reads `1/m₁ + 1/m₂ + 1/m₃ = 1 + 2/|G| > 1`, whose solutions are classified in Mathlib
(`Rat.one_lt_one_div_add_one_div_add_one_div_iff`). Since every `mⱼ ≥ 2`, the triple is
`(2, 2, n)`, `(2, 3, 3)`, `(2, 3, 4)` or `(2, 3, 5)`, and the equation then fixes
`|G| = 2n, 12, 24, 60` (`TauCeti.eq_of_inv_add_inv_add_inv_eq_one_add_two_div`): the orders of the
dihedral, tetrahedral, octahedral and icosahedral groups.
In particular three orbits force `|G|` to be even, so a group of odd order fixes every point.

The dichotomy between small and large groups follows. In the dihedral case `(2, 2, n; 2n)` the
stabilizer of a point `x` in the third orbit has index two, so it is normal, and the two fixed
points of any of its nonidentity elements are the two points of the orbit of `x`: this pair is
stable under `G`. In the other three cases a nonidentity element lies in a point stabilizer, which
bounds its order by `3`, `4` or `5`.

## Main results

All declarations are in the namespace `TauCeti`. The hypothesis that each nonidentity element
fixes exactly two points is `∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2`, and the hypothesis that
each point is fixed by a nonidentity element is `∀ x : X, ∃ g : G, g ≠ 1 ∧ g • x = x`.

* `stabilizer_eq_top_of_isCyclic`: a cyclic group, even an infinite one, fixes any point fixed
  by a nonidentity element.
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
* `fixedBy_eq_orbit_of_index_stabilizer_eq_two`: a stabilizer of index two fixes the orbit
  pointwise, so an element of it with two fixed points fixes exactly the orbit.
* `exists_forall_smul_fixedBy_eq_or_natCard_eq`: for nontrivial finite `G`, either the pair of
  fixed points of some nonidentity element is stable under `G`, or `|G|` is `12`, `24` or `60` and
  the orders of the elements of `G` are at most `3`, `4` or `5` respectively. This needs only the
  first of the two hypotheses.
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

open scoped Pointwise

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X]

/-- If every nonidentity element of a cyclic group fixes exactly two points, then any point
fixed by a nonidentity element is fixed by the whole group. -/
theorem stabilizer_eq_top_of_isCyclic [IsCyclic G]
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (x : X) (hpole : ∃ g : G, g ≠ 1 ∧ g • x = x) : stabilizer G x = ⊤ := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  obtain ⟨h, hh, hx⟩ := hpole
  have hg1 : g ≠ 1 := Subgroup.ne_one_of_mem_zpowers hh (by rw [hg]; exact Subgroup.mem_top _)
  have hcard : (fixedPoints G X).ncard = 2 := by
    rw [← fixedPoints_top, ← hg, fixedPoints_zpowers, ← Nat.card_coe_set_eq, hfix g hg1]
  have hhcard : (fixedBy X h).ncard = 2 := by rw [← Nat.card_coe_set_eq, hfix h hh]
  have heq : fixedPoints G X = fixedBy X h :=
    Set.eq_of_subset_of_ncard_le (fun _ hy ↦ mem_fixedBy.mpr (mem_fixedPoints.mp hy h))
      (hhcard.trans hcard.symm).le (Set.finite_of_ncard_ne_zero (by simp [hhcard]))
  have hfixed : x ∈ fixedPoints G X := heq.symm ▸ mem_fixedBy.mpr hx
  exact top_unique fun k _ ↦ mem_stabilizer_iff.mpr (mem_fixedPoints.mp hfixed k)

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
  have := (Subgroup.nontrivial_iff_exists_ne_one _).mpr ⟨g, mem_stabilizer_iff.mpr hgx, hg⟩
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
  -- Divide the orbit mass identity `|G| · Σ_ω 1 / m_ω = |X|` by `|G|`, then use the double count.
  have hsum : ∑ ω : orbitRel.Quotient G X, (cardStabilizerOnOrbit ω : ℚ)⁻¹ =
      Nat.card X / Nat.card G := by
    rw [← finsum_eq_sum_of_fintype, ← orbitMass_def, eq_div_iff hN.ne', mul_comm,
      natCard_mul_orbitMass]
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

/-- Each term `1 - 1 / m_ω` of the pole-orbit equation is at most `1 - 1 / |G|`. For an infinite
group this holds because `Nat.card G = 0`. -/
private theorem one_sub_inv_cardStabilizerOnOrbit_le (ω : orbitRel.Quotient G X) :
    1 - (cardStabilizerOnOrbit ω : ℚ)⁻¹ ≤ 1 - (Nat.card G : ℚ)⁻¹ := by
  obtain hG | hG := finite_or_infinite G
  swap
  · rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, inv_zero, sub_zero, sub_le_self_iff]
    positivity
  have hpos : (0 : ℚ) < cardStabilizerOnOrbit ω := by
    induction ω using Quotient.inductionOn with | h x =>
      rw [cardStabilizerOnOrbit_mk]; exact_mod_cast Nat.card_pos
  have hle : (cardStabilizerOnOrbit ω : ℚ) ≤ Nat.card G := by
    exact_mod_cast cardStabilizerOnOrbit_le_card ω
  linarith [inv_anti₀ hpos hle]

/-- When every point is fixed by a nonidentity element of `G`, each term `1 - 1 / m_ω` of the
pole-orbit equation is at least `1/2`. An infinite stabilizer has `m_ω = 0`, and its term is `1`. -/
private theorem one_half_le_one_sub_inv_cardStabilizerOnOrbit
    (hpole : ∀ x : X, ∃ g : G, g ≠ 1 ∧ g • x = x) (ω : orbitRel.Quotient G X) :
    (1 : ℚ) / 2 ≤ 1 - (cardStabilizerOnOrbit ω : ℚ)⁻¹ := by
  induction ω using Quotient.inductionOn with | h x => ?_
  rw [cardStabilizerOnOrbit_mk]
  obtain ⟨g, hg, hgx⟩ := hpole x
  have := (Subgroup.nontrivial_iff_exists_ne_one _).mpr ⟨g, mem_stabilizer_iff.mpr hgx, hg⟩
  obtain hS | hS := finite_or_infinite (stabilizer G x)
  · have h2 : (2 : ℚ) ≤ Nat.card (stabilizer G x) := by exact_mod_cast Finite.one_lt_card
    linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 2) h2]
  · rw [Nat.card_eq_zero_of_infinite]
    norm_num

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

/-- If the stabilizer of `x` has index two, an element of it with exactly two fixed points fixes
exactly the points of the orbit of `x`: the stabilizer is normal, so it fixes the whole orbit,
which has two points. -/
theorem fixedBy_eq_orbit_of_index_stabilizer_eq_two {x : X} (hx : (stabilizer G x).index = 2)
    {g : G} (hg : Nat.card (fixedBy X g) = 2) (hgx : g • x = x) :
    fixedBy X g = orbit G x := by
  have := Subgroup.normal_of_index_eq_two hx
  have hsub : orbit G x ⊆ fixedBy X g := by
    rintro _ ⟨h, rfl⟩
    have hmem : h⁻¹ * g * h ∈ stabilizer G x := by
      simpa using this.conj_mem g (mem_stabilizer_iff.mpr hgx) h⁻¹
    rw [mem_fixedBy, ← inv_smul_eq_iff]
    simpa [mul_smul] using hmem
  rw [Nat.card_coe_set_eq] at hg
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [← index_stabilizer, hx, hg])
    (Set.finite_of_ncard_ne_zero (by omega))).symm

variable (G X) in
/-- `TauCeti.exists_forall_smul_fixedBy_eq_or_natCard_eq` when every point is fixed by a nonidentity
element, so that the classification of the orbits applies. -/
private theorem exists_forall_smul_fixedBy_eq_or_natCard_eq_of_forall_exists [Finite G]
    [Nontrivial G]
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (hpole : ∀ x : X, ∃ g : G, g ≠ 1 ∧ g • x = x) :
    (∃ g : G, g ≠ 1 ∧ ∀ h : G, h • fixedBy X g = fixedBy X g) ∨
      (Nat.card G = 12 ∧ ∀ g : G, orderOf g ≤ 3) ∨
      (Nat.card G = 24 ∧ ∀ g : G, orderOf g ≤ 4) ∨
      (Nat.card G = 60 ∧ ∀ g : G, orderOf g ≤ 5) := by
  obtain h2 | h3 := natCard_orbitRel_quotient_eq_two_or_three G X hfix hpole
  · -- With two orbits every element fixes every point.
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have huniv : fixedBy X g = Set.univ := Set.eq_univ_of_forall fun x ↦
      mem_stabilizer_iff.mp
        (stabilizer_eq_top_of_natCard_orbitRel_quotient_eq_two hfix h2 x ▸ Subgroup.mem_top g)
    exact .inl ⟨g, hg, fun h ↦ by rw [huniv, Set.smul_set_univ]⟩
  obtain ⟨e, he⟩ :=
    exists_equiv_cardStabilizerOnOrbit_of_natCard_orbitRel_quotient_eq_three G X hfix hpole h3
  -- A nonidentity element lies in a stabilizer, so its order is at most the largest of theirs.
  have horder {n : ℕ} (hn : ∀ i, cardStabilizerOnOrbit (e i) ≤ n) (g : G) : orderOf g ≤ n := by
    obtain rfl | hg := eq_or_ne g 1
    · rw [orderOf_one]
      exact (one_lt_cardStabilizerOnOrbit hpole (e 0)).le.trans (hn 0)
    obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp (by rw [hfix g hg]; exact two_pos)).1
    have h := hn (e.symm (Quotient.mk'' x))
    rw [e.apply_symm_apply, cardStabilizerOnOrbit_mk] at h
    exact (Subgroup.orderOf_le_card _ (Set.toFinite _) (mem_stabilizer_iff.mpr hx)).trans h
  obtain ⟨-, -, hG⟩ | ⟨h₀, h₁, h₂, hG⟩ | ⟨h₀, h₁, h₂, hG⟩ | ⟨h₀, h₁, h₂, hG⟩ := he
  · -- The dihedral case: the third orbit has two points, fixed by any of its stabilizers.
    obtain ⟨x, hx⟩ := Quotient.mk''_surjective (e 2)
    have hindex : (stabilizer G x).index = 2 := by
      have hmul := (stabilizer G x).index_mul_card
      rw [hG, ← hx, cardStabilizerOnOrbit_mk] at hmul
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
    obtain ⟨g, hg, hgx⟩ := hpole x
    refine .inl ⟨g, hg, fun h ↦ ?_⟩
    rw [fixedBy_eq_orbit_of_index_stabilizer_eq_two hindex (hfix g hg) hgx, smul_orbit]
  · exact .inr <| .inl ⟨hG, horder fun i ↦ by fin_cases i <;> simp [*]⟩
  · exact .inr <| .inr <| .inl ⟨hG, horder fun i ↦ by fin_cases i <;> simp [*]⟩
  · exact .inr <| .inr <| .inr ⟨hG, horder fun i ↦ by fin_cases i <;> simp [*]⟩

variable (G X) in
/-- **A stable pair of points, or a small group.** If a nontrivial finite group `G` acts on `X` so
that every nonidentity element fixes exactly two points, then either the two points fixed by some
nonidentity element form a `G`-stable set, or `|G|` is `12`, `24` or `60` and every element of `G`
has order at most `3`, `4` or `5` respectively. Points fixed by no nonidentity element are
allowed. -/
theorem exists_forall_smul_fixedBy_eq_or_natCard_eq [Finite G] [Nontrivial G]
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2) :
    (∃ g : G, g ≠ 1 ∧ ∀ h : G, h • fixedBy X g = fixedBy X g) ∨
      (Nat.card G = 12 ∧ ∀ g : G, orderOf g ≤ 3) ∨
      (Nat.card G = 24 ∧ ∀ g : G, orderOf g ≤ 4) ∨
      (Nat.card G = 60 ∧ ∀ g : G, orderOf g ≤ 5) := by
  -- Restrict to the `G`-stable set `S` of the points fixed by some nonidentity element.
  let S : SubMulAction G X := (freeLocus G X)ᶜ
  have hS : (S : Set X) = ⋃ g : {g : G // g ≠ 1}, fixedBy X (g : G) := by
    rw [SubMulAction.coe_compl, compl_freeLocus_eq_iUnion_fixedBy]
  have hsub {g : G} (hg : g ≠ 1) : fixedBy X g ⊆ S :=
    hS ▸ Set.subset_iUnion_of_subset ⟨g, hg⟩ subset_rfl
  refine (exists_forall_smul_fixedBy_eq_or_natCard_eq_of_forall_exists G S
    (fun g hg ↦ (SubMulAction.natCard_fixedBy_of_subset (hsub hg)).trans (hfix g hg))
    fun x ↦ ?_).imp_left ?_
  · obtain ⟨⟨g, hg⟩, hgx⟩ := Set.mem_iUnion.mp (hS.le (SetLike.mem_coe.mpr x.property))
    exact ⟨g, hg, Subtype.ext ((SubMulAction.val_smul g x).trans (mem_fixedBy.mp hgx))⟩
  rintro ⟨g, hg, h⟩
  refine ⟨g, hg, fun k ↦ ?_⟩
  rw [← Set.inter_eq_left.mpr (hsub hg), ← SubMulAction.image_val_fixedBy,
    ← Set.image_smul_comm _ k _ (SubMulAction.val_smul k), h k]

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
