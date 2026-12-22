/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Factorization.Divisors
public import TauCeti.Order.SymmetricChainDecomposition.ProductOfChains

/-!
# Sperner's theorem for divisors

Among the divisors of a natural number `m`, an antichain for divisibility has at most as many
elements as the middle level, consisting of divisors `d` with `Ω d = Ω m / 2`. Here `Ω` counts
prime factors with multiplicity. The bound includes `m = 0`, whose divisor finset is empty.

For nonzero `m`, the prime-exponent relation isomorphism
`Nat.divisorsFactorizationRelIso` identifies divisibility with the pointwise order on a product
of finite chains and identifies `Ω` with the coordinate sum. Thus the bound is the
de Bruijn–Tengbergen–Kruyswijk theorem for products of chains transported to divisors.

## References

* N. G. de Bruijn, C. van Ebbenhorst Tengbergen, D. Kruyswijk, *On the set of divisors of a
  number*, Nieuw Arch. Wiskunde (2) 23 (1951), 191–193.
-/

public section

open Finset
open scoped ArithmeticFunction.Omega

namespace IsAntichain

/-- **Sperner's theorem for divisors.** A family of divisors of `m`, no two distinct members of
which divide each other, has at most as many elements as the middle `Ω`-level of the divisors.
No nonzero hypothesis on `m` is needed: `Nat.divisors 0 = ∅`. -/
theorem sperner_divisors {m : ℕ} {s : Finset ℕ}
    (hs : IsAntichain (· ∣ ·) (s : Set ℕ)) (hsm : s ⊆ m.divisors) :
    #s ≤ #{d ∈ m.divisors | Ω d = Ω m / 2} := by
  classical
  obtain rfl | hm := eq_or_ne m 0
  · simpa using card_le_card hsm
  let e := Nat.divisorsFactorizationRelIso m hm
  let t := s.subtype (· ∈ m.divisors)
  have ht : IsAntichain (fun d f : m.divisors ↦ d.val ∣ f.val) (t : Set m.divisors) := by
    exact (hs.preimage (f := fun d : m.divisors ↦ d.val) Subtype.val_injective
      (fun {_ _} h ↦ h)).subset (fun _ h ↦ mem_subtype.mp h)
  have hbound := TauCeti.card_le_of_isAntichain_piFin
    (s := t.map e.toEquiv.toEmbedding) (by
      simpa only [coe_map, RelIso.coe_toEmbedding] using ht.image_relIso e)
  have htotal : ∑ p : m.primeFactors, m.factorization p = Ω m := by
    simpa only [Nat.divisorsFactorizationRelIso_apply] using
      (Nat.cardFactors_eq_sum_divisorsFactorizationRelIso m hm
        ⟨m, Nat.mem_divisors_self m hm⟩).symm
  have hlevel : #{f : (p : m.primeFactors) → Fin (m.factorization p + 1) |
      ∑ p, (f p : ℕ) = Ω m / 2} = #{d ∈ m.divisors | Ω d = Ω m / 2} := by
    refine card_bij (fun f _ ↦ (e.symm f).val) (fun f hf ↦ ?_)
      (fun f _ g _ h ↦ e.symm.injective (Subtype.ext h)) (fun d hd ↦ ?_)
    · refine mem_filter.mpr ⟨(e.symm f).property, ?_⟩
      rw [Nat.cardFactors_eq_sum_divisorsFactorizationRelIso m hm]
      simpa only [e, RelIso.apply_symm_apply] using (mem_filter.mp hf).2
    · obtain ⟨hd, hgrade⟩ := mem_filter.mp hd
      refine ⟨e ⟨d, hd⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · exact (Nat.cardFactors_eq_sum_divisorsFactorizationRelIso m hm ⟨d, hd⟩).symm.trans
          hgrade
      · exact congrArg Subtype.val (e.symm_apply_apply ⟨d, hd⟩)
  rw [card_map, card_subtype, filter_true_of_mem hsm, htotal, hlevel] at hbound
  exact hbound

end IsAntichain
