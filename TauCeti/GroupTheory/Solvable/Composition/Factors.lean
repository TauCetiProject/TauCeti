/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.GroupTheory.CompositionSeries.JordanHolder

/-!
# Composition factors of finite solvable groups

The composition factors of a finite solvable group `G` are the cyclic groups `ZMod p` of prime
order, one for each prime factor `p` of `Nat.card G` counted with multiplicity; in particular the
composition length of `G` is the number `Ω(Nat.card G)` of these prime factors. For instance the
composition factors of `ZMod 12` are `ZMod 2`, `ZMod 2` and `ZMod 3`. Solvability is needed: the
alternating group `A₅` of order `60 = 2² · 3 · 5` is simple, so it is its own only composition
factor.

The proof is by induction on the order. A maximal normal subgroup `N` of a nontrivial finite
solvable group `G` has a simple solvable, hence cyclic of prime order `p`, quotient `G ⧸ N`, and
the composition factors of `G` are those of `N` together with `ZMod p`, while
`Nat.card G = p * Nat.card N`.

## Main results

* `TauCeti.compositionFactors_of_isSolvable`: the composition factors of a finite solvable group.
* `TauCeti.exists_prime_of_mem_compositionFactors_of_isSolvable`: every composition factor of a
  finite solvable group is cyclic of a prime order dividing the order of the group.
* `TauCeti.compositionLength_of_isSolvable`: the composition length of a finite solvable group is
  `Ω(Nat.card G)`.
-/

public section

universe u

namespace TauCeti

/-- The **composition factors of a finite solvable group** are the cyclic groups `ZMod p` of
prime order `p`, one for each prime factor `p` of the order of the group, counted with
multiplicity. -/
theorem compositionFactors_of_isSolvable (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] :
    compositionFactors G =
      ((Nat.card G).primeFactorsList.pmap
        (fun (p : ℕ) hp ↦ haveI : NeZero p := ⟨hp.ne_zero⟩; IsoClass.mk (Multiplicative (ZMod p)))
        fun _ ↦ Nat.prime_of_mem_primeFactorsList : Multiset IsoClass) := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hn
  rcases subsingleton_or_nontrivial G with hG | hG
  · rw [compositionFactors_eq_zero_iff.2 hG]
    simp [Nat.card_unique]
  -- A coatom `N` of the lattice of normal subgroups has a simple solvable quotient, which is
  -- therefore commutative of prime order `p`.
  obtain ⟨N, hN, -⟩ := (eq_top_or_exists_le_coatom (⊥ : NormalSubgroup G)).resolve_left
    fun h ↦ (bot_ne_top : (⊥ : Subgroup G) ≠ ⊤) congr(Subtype.val $h)
  have hsimple := NormalSubgroup.isCoatom_iff_isSimpleGroup.1 hN
  have : IsMulCommutative (G ⧸ (N : Subgroup G)) :=
    ⟨⟨IsSimpleGroup.comm_iff_isSolvable.2 inferInstance⟩⟩
  have hp := Group.is_simple_iff_prime_card.1 hsimple
  have := Fact.mk hp
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (N : Subgroup G)
  have hN0 : Nat.card (N : Subgroup G) ≠ 0 := Nat.card_pos.ne'
  have e : G ⧸ (N : Subgroup G) ≃* Multiplicative (ZMod (Nat.card (G ⧸ (N : Subgroup G)))) :=
    mulEquivOfPrimeCardEq rfl (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  have hlt : Nat.card (N : Subgroup G) < Nat.card G := by
    rw [hcard]
    exact lt_mul_left Nat.card_pos hp.one_lt
  have hperm : (Nat.card G).primeFactorsList.Perm
      (Nat.card (G ⧸ (N : Subgroup G)) :: (Nat.card (N : Subgroup G)).primeFactorsList) := by
    rw [hcard]
    simpa [Nat.primeFactorsList_prime hp] using Nat.perm_primeFactorsList_mul hp.ne_zero hN0
  -- Split off the factor `G ⧸ N ≅ ZMod p`, apply the induction hypothesis to `N`, and reorder the
  -- prime factors of `Nat.card G` as `p` followed by those of `Nat.card N`.
  rw [← compositionFactors_quotient_add (N : Subgroup G), compositionFactors_of_isSimpleGroup,
    IsoClass.mk_eq_mk_of_mulEquiv e, ih _ hlt _ rfl, Multiset.coe_eq_coe.2 (hperm.pmap _
      (H₂ := fun _ h ↦ hperm.symm.subset h |> Nat.prime_of_mem_primeFactorsList)),
    List.pmap_cons, ← Multiset.cons_coe, Multiset.singleton_add]

/-- Every **composition factor of a finite solvable group** `G` is the cyclic group `ZMod p` for a
prime `p` dividing `Nat.card G`. -/
theorem exists_prime_of_mem_compositionFactors_of_isSolvable {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] {c : IsoClass} (hc : c ∈ compositionFactors G) :
    ∃ (p : ℕ) (_ : Fact p.Prime), p ∣ Nat.card G ∧ c = IsoClass.mk (Multiplicative (ZMod p)) := by
  rw [compositionFactors_of_isSolvable] at hc
  obtain ⟨p, hp, rfl⟩ := List.mem_pmap.mp (Multiset.mem_coe.mp hc)
  exact ⟨p, ⟨Nat.prime_of_mem_primeFactorsList hp⟩, Nat.dvd_of_mem_primeFactorsList hp, rfl⟩

/-- The composition length of a finite solvable group `G` is the number `Ω(Nat.card G)` of prime
factors of its order, counted with multiplicity. -/
theorem compositionLength_of_isSolvable (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] :
    compositionLength G = ArithmeticFunction.cardFactors (Nat.card G) := by
  rw [← card_compositionFactors, compositionFactors_of_isSolvable, Multiset.coe_card,
    List.length_pmap, ArithmeticFunction.cardFactors_apply]

end TauCeti
