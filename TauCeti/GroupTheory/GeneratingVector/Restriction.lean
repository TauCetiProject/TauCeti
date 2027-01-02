/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Basic
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Restriction of a generating vector to a subgroup

Let `G` be a finite group acting on a compact Riemann surface `X` of genus
`g = σ.genusOfOrder (Nat.card G)` with signature `σ = (h; m₁, …, m_r)`, and let `K ≤ G` be a
subgroup. This file computes the branch periods and the quotient genus `h_K` of the action of `K`
on `X` obtained by restricting a generating vector `v : GenVector G σ`.

The points over the `j`-th branch point that lie on `X/K` are indexed by the double cosets
`K \ G / ⟨c_j⟩`, where `c_j = v.c j`; equivalently, by the orbits of `K` on the cosets
`G ⧸ ⟨c_j⟩`.  For a point `x ⟨c_j⟩`, the stabilizer of this coset for the left action of `K` is
the Mackey subgroup `K ∩ x ⟨c_j⟩ x⁻¹` read inside `K`, so its order is

`e_(j,x) = |K ∩ x ⟨c_j⟩ x⁻¹| = |mackeySubgroup x ⟨c_j⟩ K|`.

The order is constant on a `K`-`⟨c_j⟩` double coset, by `TauCeti.card_stabilizer_of_orbitRel`,
and entries equal to `1` are discarded.

## Main definitions

* `restrictionPeriods`: the multiset of branch periods `e > 1` of the action of `K`, obtained by
  mapping `TauCeti.nontrivialStabilizerOrders` over the orbit spaces `K \ (G ⧸ ⟨v.c j⟩)` for all
  `j`.
* `restrictionQuotientGenus`: the quotient genus `h_K` of the restricted action, defined as the
  solution of the Riemann–Hurwitz equation `2g - 2 = |K| (2h_K - 2 + ∑ (1 - 1/e))`.

## Main statements

* `restrictionPeriods_top`, `restrictionQuotientGenus_top`: for `K = ⊤`, the period multiset is
  `σ.periods` and the quotient genus is `σ.h`.
* `restrictionPeriods_bot`, `restrictionQuotientGenus_bot`: for `K = ⊥`, the period multiset is
  empty and the quotient genus is `g`.
* `two_mul_genusOfOrder_sub_two_eq_natCard_mul`: the Riemann–Hurwitz identity
  `2g - 2 = |K| (2h_K - 2 + ∑ (1 - 1/e))`.  This holds by the definition of
  `restrictionQuotientGenus`, which solves the equation for `h_K`; it is not a separate constraint
  on `restrictionPeriods`.
* `mem_restrictionPeriods`, `two_le_of_mem_restrictionPeriods`,
  `dvd_card_of_mem_restrictionPeriods`: membership, lower bound and divisibility for the periods.
* `restrictionQuotientGenus_eq_iff`: the quotient genus is characterized by the Riemann–Hurwitz
  equation.

## Scope

The definitions are purely group-theoretic; no compact Riemann surface, covering map or complex
structure is constructed, and the integrality of `restrictionQuotientGenus` is not asserted.
Compatibility of the period multisets for successive restrictions `L ≤ K ≤ G` is **not** proved in
this file.

## References

* E. Bujalance, F.-J. Cirre, M. D. E. Conder, *On extendability of group actions on compact
  Riemann surfaces*, Trans. Amer. Math. Soc. 355 (2003), 1537–1557, §2.
-/

public section

namespace TauCeti.GenVector

variable {G : Type*} [Group G]

/-! ### The restricted periods -/

variable {σ : Signature}

/-- The branch periods of the action restricted to a subgroup `K ≤ G`, as a multiset of orders
`e > 1`.

For each branch entry `c_j = v.c j`, the period at an orbit of `K` on `G ⧸ ⟨c_j⟩` is the order of
the stabilizer of a point in that orbit (`TauCeti.cardStabilizerOnOrbit`), which is the order of
the Mackey subgroup `K ∩ x ⟨c_j⟩ x⁻¹`; entries equal to `1` are discarded. -/
public noncomputable def restrictionPeriods [Finite G] (K : Subgroup G) (v : GenVector G σ) :
    Multiset ℕ :=
  (Finset.univ : Finset (Fin σ.r)).val.bind fun j =>
    nontrivialStabilizerOrders K (G ⧸ Subgroup.zpowers (v.c j))

/-- The body of `restrictionPeriods`: the union over the branch entries `j` of the nontrivial
stabilizer orders of the action of `K` on `G ⧸ ⟨c_j⟩`. -/
public theorem restrictionPeriods_def [Finite G] (K : Subgroup G) (v : GenVector G σ) :
    restrictionPeriods K v =
      (Finset.univ : Finset (Fin σ.r)).val.bind fun j =>
        nontrivialStabilizerOrders K (G ⧸ Subgroup.zpowers (v.c j)) :=
  (rfl)

/-- Membership in `restrictionPeriods`: `e` is a period of the restricted action exactly when
`e ≠ 1` and `e` is the order of a Mackey subgroup `K ∩ x ⟨c_j⟩ x⁻¹`. -/
public theorem mem_restrictionPeriods [Finite G] {K : Subgroup G} {v : GenVector G σ} {e : ℕ} :
    e ∈ restrictionPeriods K v ↔
      e ≠ 1 ∧ ∃ j : Fin σ.r, ∃ x : G,
        Nat.card (mackeySubgroup x (Subgroup.zpowers (v.c j)) K) = e := by
  rw [restrictionPeriods_def]
  simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and,
    mem_nontrivialStabilizerOrders]
  constructor
  · rintro ⟨j, hne, q, hq⟩
    let x : G := (Quotient.out q).out
    have hx : q = (Quotient.mk'' (x : G ⧸ Subgroup.zpowers (v.c j)) :
        MulAction.orbitRel.Quotient K (G ⧸ Subgroup.zpowers (v.c j))) := by
      rw [← Quotient.out_eq' q, QuotientGroup.out_eq' q.out]
    refine ⟨hne, j, x, ?_⟩
    rw [← hq, hx, cardStabilizerOnOrbit_coset]
  · rintro ⟨hne, j, x, hx⟩
    refine ⟨j, hne, (Quotient.mk'' (x : G ⧸ Subgroup.zpowers (v.c j)) :
      MulAction.orbitRel.Quotient K (G ⧸ Subgroup.zpowers (v.c j))), ?_⟩
    rw [cardStabilizerOnOrbit_coset, hx]

/-- Every period of the restricted action is at least `2`. -/
public theorem two_le_of_mem_restrictionPeriods [Finite G] {K : Subgroup G} {v : GenVector G σ}
    {e : ℕ} (he : e ∈ restrictionPeriods K v) : 2 ≤ e := by
  obtain ⟨hne, j, x, hx⟩ := mem_restrictionPeriods.mp he
  have hpos : 0 < Nat.card (mackeySubgroup x (Subgroup.zpowers (v.c j)) K) := Nat.card_pos
  omega

/-- Every period of the restricted action divides `|K|`. -/
public theorem dvd_card_of_mem_restrictionPeriods [Finite G] {K : Subgroup G}
    {v : GenVector G σ} {e : ℕ} (he : e ∈ restrictionPeriods K v) : e ∣ Nat.card K := by
  obtain ⟨_, j, x, hx⟩ := mem_restrictionPeriods.mp he
  rw [← hx, ← cardStabilizerOnOrbit_coset x (Subgroup.zpowers (v.c j)) K]
  exact cardStabilizerOnOrbit_dvd_card _

/-! ### The restricted quotient genus -/

/-- The quotient genus `h_K` of the action of `K` obtained by restricting a generating vector `v`
of `G`.  It is the rational number determined by Riemann–Hurwitz:
`2g - 2 = |K| (2h_K - 2 + ∑ (1 - 1/e))`, where `g = σ.genusOfOrder (Nat.card G)` and `e` runs
over `restrictionPeriods K v`. -/
public noncomputable def restrictionQuotientGenus [Finite G] (K : Subgroup G)
    (v : GenVector G σ) : ℚ :=
  1 + ((2 * σ.genusOfOrder (Nat.card G) - 2) / (Nat.card K : ℚ) -
    ((restrictionPeriods K v).map (fun e : ℕ => (1 : ℚ) - (e : ℚ)⁻¹)).sum) / 2

/-- The defining formula of `restrictionQuotientGenus`. -/
public theorem restrictionQuotientGenus_def [Finite G] (K : Subgroup G) (v : GenVector G σ) :
    restrictionQuotientGenus K v =
      1 + ((2 * σ.genusOfOrder (Nat.card G) - 2) / (Nat.card K : ℚ) -
        ((restrictionPeriods K v).map (fun e : ℕ => (1 : ℚ) - (e : ℚ)⁻¹)).sum) / 2 :=
  (rfl)

/-- **Riemann–Hurwitz for the restricted action.**  With `g = σ.genusOfOrder (Nat.card G)` and
`e` running over `restrictionPeriods K v`, we have
`2g - 2 = |K| (2h_K - 2 + ∑ (1 - 1/e))`.
This is the defining equation of `restrictionQuotientGenus`, not an independent constraint on
`restrictionPeriods`. -/
public theorem two_mul_genusOfOrder_sub_two_eq_natCard_mul [Finite G] (K : Subgroup G)
    (v : GenVector G σ) :
    2 * σ.genusOfOrder (Nat.card G) - 2 =
      (Nat.card K : ℚ) * (2 * restrictionQuotientGenus K v - 2 +
        ((restrictionPeriods K v).map (fun e : ℕ => (1 : ℚ) - (e : ℚ)⁻¹)).sum) := by
  have hKpos : 0 < Nat.card K := Nat.card_pos
  have hKq : (Nat.card K : ℚ) ≠ 0 := by exact_mod_cast hKpos.ne'
  rw [restrictionQuotientGenus]
  field_simp [hKq]
  ring

/-- The quotient genus is the unique rational solution of the Riemann–Hurwitz equation:
`restrictionQuotientGenus K v = h` exactly when
`2g - 2 = |K| (2h - 2 + ∑ (1 - 1/e))`, with `g = σ.genusOfOrder (Nat.card G)` and `e` running
over `restrictionPeriods K v`. -/
public theorem restrictionQuotientGenus_eq_iff [Finite G] (K : Subgroup G)
    (v : GenVector G σ) (h : ℚ) :
    restrictionQuotientGenus K v = h ↔
      2 * σ.genusOfOrder (Nat.card G) - 2 =
        (Nat.card K : ℚ) * (2 * h - 2 +
          ((restrictionPeriods K v).map (fun e : ℕ => (1 : ℚ) - (e : ℚ)⁻¹)).sum) := by
  have hKq : (Nat.card K : ℚ) ≠ 0 := by
    have hKpos : 0 < Nat.card K := Nat.card_pos
    exact_mod_cast hKpos.ne'
  constructor
  · rintro rfl
    exact two_mul_genusOfOrder_sub_two_eq_natCard_mul K v
  · intro hh
    have hx := two_mul_genusOfOrder_sub_two_eq_natCard_mul K v
    have hcancel : (Nat.card K : ℚ) * (2 * restrictionQuotientGenus K v - 2 +
        ((restrictionPeriods K v).map (fun e : ℕ => (1 : ℚ) - (e : ℚ)⁻¹)).sum) =
      (Nat.card K : ℚ) * (2 * h - 2 +
        ((restrictionPeriods K v).map (fun e : ℕ => (1 : ℚ) - (e : ℚ)⁻¹)).sum) := by
      rw [← hx, hh]
    have hlin := mul_left_cancel₀ hKq hcancel
    linarith

/-! ### The checks `K = ⊤` and `K = ⊥` -/

/-- For `K = ⊤`, the restricted period multiset is the period list of the signature. -/
@[simp]
public theorem restrictionPeriods_top [Finite G] (v : GenVector G σ) :
    restrictionPeriods (⊤ : Subgroup G) v = (σ.periods : Multiset ℕ) := by
  have hbranch : ∀ j : Fin σ.r,
      nontrivialStabilizerOrders (⊤ : Subgroup G) (G ⧸ Subgroup.zpowers (v.c j)) =
        ({σ.m j} : Multiset ℕ) := by
    intro j
    let C : Subgroup G := Subgroup.zpowers (v.c j)
    have hcard : Nat.card (MulAction.stabilizer (⊤ : Subgroup G) ((1 : G) : G ⧸ C)) = σ.m j := by
      rw [← cardStabilizerOnOrbit_mk (a := ((1 : G) : G ⧸ C)),
        cardStabilizerOnOrbit_coset (1 : G) C ⊤]
      have hm : mackeySubgroup (1 : G) C (⊤ : Subgroup G) = C := by
        rw [mackeySubgroup_one, top_inf_eq]
      rw [hm, Nat.card_zpowers, v.orderOf_c j]
    rw [nontrivialStabilizerOrders_of_isPretransitive (x := ((1 : G) : G ⧸ C)),
      hcard, Multiset.filter_singleton]
    exact ite_eq_left (by have := σ.two_le j; omega)
  rw [restrictionPeriods, Multiset.bind_congr (fun j _ => hbranch j), Multiset.bind_singleton]
  rw [TauCeti.Signature.periods_def, Finset.val_univ_fin, List.ofFn_eq_map, ← Multiset.map_coe]

/-- For `K = ⊤`, the restricted quotient genus is the quotient genus of the signature. -/
@[simp]
public theorem restrictionQuotientGenus_top [Finite G] (v : GenVector G σ) :
    restrictionQuotientGenus (⊤ : Subgroup G) v = σ.h := by
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hGq : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast hGpos.ne'
  rw [restrictionQuotientGenus, restrictionPeriods_top,
    TauCeti.Signature.two_mul_genusOfOrder_sub_two]
  have htop : Nat.card (⊤ : Subgroup G) = Nat.card G := by simp
  rw [htop, TauCeti.Signature.mu_eq_sum_periods]
  simp only [one_div]
  field_simp [hGq]
  ring

/-- For `K = ⊥`, the restricted period multiset is empty. -/
@[simp]
public theorem restrictionPeriods_bot [Finite G] (v : GenVector G σ) :
    restrictionPeriods (⊥ : Subgroup G) v = 0 := by
  have hbranch : ∀ j : Fin σ.r,
      nontrivialStabilizerOrders (⊥ : Subgroup G) (G ⧸ Subgroup.zpowers (v.c j)) = 0 :=
    fun _ => nontrivialStabilizerOrders_of_subsingleton
  rw [restrictionPeriods, Multiset.bind_congr (fun j _ => hbranch j), Multiset.bind_zero]

/-- For `K = ⊥`, the restricted quotient genus is the genus `σ.genusOfOrder (Nat.card G)` of the
surface on which `G` acts. -/
@[simp]
public theorem restrictionQuotientGenus_bot [Finite G] (v : GenVector G σ) :
    restrictionQuotientGenus (⊥ : Subgroup G) v = σ.genusOfOrder (Nat.card G) := by
  rw [restrictionQuotientGenus, restrictionPeriods_bot]
  simp
  ring

end TauCeti.GenVector
