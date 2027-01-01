/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Basic
public import TauCeti.GroupTheory.GeneratingVector.Hurwitz
import TauCeti.Data.List.Finite
import TauCeti.GroupTheory.FiniteGroupFamily
import Mathlib.Tactic.Linarith

/-!
# Finiteness of the actions in a given genus

A finite group `G` acting with hyperbolic signature `σ = (h; m₁, …, m_r)` on a compact Riemann
surface of genus `g` satisfies the Riemann–Hurwitz relation `2g - 2 = |G| μ(σ)`, so that
`g = TauCeti.Signature.genusOfOrder σ |G|`. This file shows that, for a fixed genus, the realized
data — finite groups `G`, hyperbolic signatures `σ` and generating vectors `v : GenVector G σ` of
genus `g` — are finite in number up to group isomorphism.

The argument bounds every number in sight in terms of `g`:

* `|G| ≤ 84 (g - 1)`, Hurwitz's bound
  `TauCeti.Signature.natCast_le_eighty_four_mul_genusOfOrder_sub_one`;
* `h ≤ g`, because `μ(σ) ≥ 2h - 2` and `|G| ≥ 1` (`TauCeti.Signature.h_le_genusOfOrder`);
* `r ≤ 4 (g - 1)/|G| - 4h + 4`, because each period contributes at least `1/2` to `μ(σ)`
  (`TauCeti.Signature.r_le_four_mul_genusOfOrder_sub_one_div_sub_add`);
* `m_j ≤ |G|`, because `m_j` is the order of the entry `c_j` of `G`
  (`TauCeti.GenVector.m_le_natCard`).

There are finitely many signatures within such bounds, finitely many isomorphism classes of groups
of bounded order (`TauCeti.BoundedGroupIsoClass`), and finitely many generating vectors of a given
finite group (`TauCeti.GenVector` is a finite type when the group is finite).

## Main results

* `TauCeti.Signature.finite_setOf_h_le_r_le_m_le`: finitely many signatures have bounded quotient
  genus, number of branch points and periods.
* `TauCeti.Signature.finite_setOf_genusOfOrder_eq`: for a fixed rational genus there are finitely
  many pairs of a hyperbolic signature and a positive group order bounding its periods.
* `TauCeti.GenVector.finite_setOf_genusOfOrder_natCard_eq`: the signatures realized by generating
  vectors of finite groups in a given genus form a finite set.
* `TauCeti.GenVector.exists_finite_family_mulEquiv`: **finiteness in a given genus**; there is
  a finite family of finite groups and a finite set of signatures containing every realized datum
  of that genus, up to group isomorphism.

## References

* S. A. Broughton, *Classifying finite group actions on surfaces of low genus*, J. Pure Appl.
  Algebra 69 (1991), §§1–2.
* T. Breuer, *Characters and Automorphism Groups of Compact Riemann Surfaces*, LMS Lecture Note
  Series 280, Cambridge University Press, 2000, §3.
-/

public section

universe u

namespace TauCeti

namespace Signature

/-! ### Finitely many signatures in a given genus -/

/-- There are finitely many signatures with quotient genus at most `H`, at most `R` branch points
and every period at most `M`. -/
theorem finite_setOf_h_le_r_le_m_le (H R M : ℕ) :
    {σ : Signature | σ.h ≤ H ∧ σ.r ≤ R ∧ ∀ j, σ.m j ≤ M}.Finite := by
  have hL := (Set.finite_Iic M).finite_setOf_length_le_and_forall_mem R
  have hinj : Function.Injective fun σ : Signature => (σ.h, σ.periods) := fun σ τ h => by
    simp only [Prod.mk.injEq] at h
    exact Signature.ext h.1 h.2
  refine (((Set.finite_Iic H).prod hL).preimage hinj.injOn).subset ?_
  rintro σ ⟨hh, hr, hm⟩
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_ofPred_eq, length_periods,
    mem_periods, forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨hh, hr, hm⟩

/-- For a fixed rational genus `g` there are finitely many pairs `(σ, n)` of a hyperbolic signature
and a positive group order `n`, at least every period of `σ`, with `genusOfOrder σ n = g`. Indeed
`n ≤ 84 (g - 1)` by Hurwitz's bound, `h ≤ g`, `r ≤ 4 (g - 1)/n - 4h + 4 ≤ 4g` and every period is
at most `n`. -/
theorem finite_setOf_genusOfOrder_eq (g : ℚ) :
    {p : Signature × ℕ | p.1.IsHyperbolic ∧ 0 < p.2 ∧ (∀ j, p.1.m j ≤ p.2) ∧
      p.1.genusOfOrder p.2 = g}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge (84 * g)
  refine ((finite_setOf_h_le_r_le_m_le N N N).prod (Set.finite_Iic N)).subset ?_
  rintro ⟨σ, n⟩ ⟨hσ, hn, hm, rfl⟩
  dsimp only at hσ hn hm hN ⊢
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hg := (σ.one_lt_genusOfOrder_iff hn).2 hσ
  have hcard := natCast_le_eighty_four_mul_genusOfOrder_sub_one hσ n
  have hh := h_le_genusOfOrder (σ.isHyperbolic_iff.1 hσ).le hn
  have hr := r_le_four_mul_genusOfOrder_sub_one_div_sub_add (σ := σ) hn
  have hdiv : 4 * (σ.genusOfOrder n - 1) / n ≤ 4 * (σ.genusOfOrder n - 1) :=
    div_le_self (by linarith) hn1
  have hnN : n ≤ N := by exact_mod_cast (by linarith : (n : ℚ) ≤ N)
  simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Iic]
  refine ⟨⟨?_, ?_, fun j => (hm j).trans hnN⟩, hnN⟩
  · exact_mod_cast (by linarith : (σ.h : ℚ) ≤ N)
  · exact_mod_cast (by linarith : (σ.r : ℚ) ≤ N)

end Signature

namespace GenVector

/-! ### Finitely many generating vectors in a given genus -/

/-- The hyperbolic signatures realized in genus `g`, by a generating vector of some finite group
`G` with `genusOfOrder σ |G| = g`, form a finite set. -/
theorem finite_setOf_genusOfOrder_natCard_eq (g : ℚ) :
    {σ : Signature | σ.IsHyperbolic ∧ ∃ (G : Type u) (_ : Group G) (_ : Finite G),
      σ.genusOfOrder (Nat.card G) = g ∧ Nonempty (GenVector G σ)}.Finite := by
  refine ((Signature.finite_setOf_genusOfOrder_eq g).image Prod.fst).subset ?_
  rintro σ ⟨hσ, G, _, _, hg, ⟨v⟩⟩
  exact ⟨(σ, Nat.card G), ⟨hσ, Nat.card_pos, v.m_le_natCard, hg⟩, rfl⟩

/-- **Finiteness in a given genus.** For a fixed rational genus `g` there are a finite family of
finite groups `G i` and a finite set `S` of signatures such that every finite group `H` with a
generating vector of a hyperbolic signature `σ` and `genusOfOrder σ |H| = g` has `σ ∈ S` and is
isomorphic to exactly one `G i`. The family is `TauCeti.BoundedGroupIsoClass N`, the isomorphism
classes of groups of order at most a natural number `N ≥ 84 (g - 1)`.

Since each `GenVector (G i) σ` is finite, transport along these isomorphisms
(`TauCeti.GenVector.mapEquiv`) places every realized datum `(H, σ, v)` of genus `g`, up to group
isomorphism, among the finitely many elements of `Σ i, Σ σ : S, GenVector (G i) σ`. -/
theorem exists_finite_family_mulEquiv (g : ℚ) :
    ∃ (ι : Type 1) (_ : Finite ι) (G : ι → Type) (_ : ∀ i, Group (G i)) (_ : ∀ i, Finite (G i))
      (S : Set Signature), S.Finite ∧
      ∀ (H : Type u) [Group H] [Finite H] (σ : Signature), σ.IsHyperbolic →
        σ.genusOfOrder (Nat.card H) = g → Nonempty (GenVector H σ) →
          σ ∈ S ∧ ∃! i, Nonempty (H ≃* G i) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (84 * (g - 1))
  refine ⟨BoundedGroupIsoClass N, inferInstance, BoundedGroupIsoClass.Carrier,
    fun _ => inferInstance, fun _ => inferInstance, _,
    finite_setOf_genusOfOrder_natCard_eq.{u} g, ?_⟩
  intro H _ _ σ hσ hg hv
  refine ⟨⟨hσ, H, inferInstance, inferInstance, hg, hv⟩, ?_⟩
  have hcard : Nat.card H ≤ N := by
    have := Signature.natCast_le_eighty_four_mul_genusOfOrder_sub_one hσ (Nat.card H)
    rw [hg] at this
    exact_mod_cast this.trans hN
  exact existsUnique_boundedGroupIsoClass_mulEquiv N H hcard

end GenVector

/-! ### Examples -/

/-- `(0; 2, 3, 30)` solves the Riemann–Hurwitz equation in genus `2` for a group of order `15`,
but no group of order `15` has a generating vector of this signature: the period `30` exceeds the
order of the group. -/
example {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 15) :
    (Signature.ofList 0 [2, 3, 30] (by simp)).genusOfOrder 15 = 2 ∧
      IsEmpty (GenVector G (Signature.ofList 0 [2, 3, 30] (by simp))) := by
  refine ⟨by simp only [Signature.genusOfOrder_def, Signature.mu_ofList]; norm_num,
    ⟨fun v => ?_⟩⟩
  obtain ⟨j, hj⟩ := (Signature.mem_periods _).1 (by
    rw [Signature.periods_ofList_of_sortedLE (by decide)]
    simp : 30 ∈ (Signature.ofList 0 [2, 3, 30] (by simp)).periods)
  have := v.m_le_natCard j
  omega

/-- The trivial action in genus `2`, of signature `(2; ∅)`, attains the bounds `h ≤ g` and
`r ≤ 4 (g - 1)/|G| - 4h + 4` with equality. -/
example : (Signature.ofList 2 [] (by simp)).genusOfOrder 1 = 2 ∧
    (((Signature.ofList 2 [] (by simp)).r : ℚ) =
      4 * ((Signature.ofList 2 [] (by simp)).genusOfOrder 1 - 1) / 1 -
        4 * (Signature.ofList 2 [] (by simp)).h + 4) := by
  simp only [Signature.genusOfOrder_def, Signature.mu_ofList, Signature.r_ofList,
    Signature.h_ofList]
  norm_num

end TauCeti
