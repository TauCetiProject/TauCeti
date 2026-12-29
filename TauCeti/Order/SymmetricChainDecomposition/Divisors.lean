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
prime factors with multiplicity. The bound includes `m = 0`, whose divisor finset is empty. More
precisely, the middle level can be replaced by any level that is at least as central as all the
elements of the antichain (`IsAntichain.card_le_of_forall_mem_uIcc_divisors`).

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

/-- An antichain of divisors of `m` has at most as many elements as any `Ω`-level that is at least
as central as each of its elements: it suffices that `k` lies between `Ω d` and `Ω m - Ω d` for
every `d ∈ s`. No nonzero hypothesis on `m` is needed: `Nat.divisors 0 = ∅`. -/
theorem card_le_of_forall_mem_uIcc_divisors {m k : ℕ} {s : Finset ℕ}
    (hs : IsAntichain (· ∣ ·) (s : Set ℕ)) (hsm : s ⊆ m.divisors)
    (hk : ∀ d ∈ s, k ∈ uIcc (Ω d) (Ω m - Ω d)) :
    #s ≤ #{d ∈ m.divisors | Ω d = k} := by
  classical
  obtain rfl | hm := eq_or_ne m 0
  · simpa using card_le_card hsm
  let e := Nat.divisorsFactorizationRelIso m hm
  let t := s.subtype (· ∈ m.divisors)
  have ht : IsAntichain (fun d f : m.divisors ↦ d.val ∣ f.val) (t : Set m.divisors) :=
    (hs.preimage (f := fun d : m.divisors ↦ d.val) Subtype.val_injective
      (fun {_ _} h ↦ h)).subset fun _ h ↦ by
        simpa only [t, mem_coe, mem_subtype, Set.mem_preimage] using h
  have hbound := TauCeti.card_le_of_isAntichain_piFin_of_forall_mem_uIcc (k := k)
    (s := t.map e.toEquiv.toEmbedding) (by
      simpa only [coe_map, RelIso.coe_toEmbedding] using ht.image_relIso e) (by
      intro f hf
      obtain ⟨d, hd, rfl⟩ := mem_map.mp hf
      simpa only [e, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
        Nat.sum_primeFactors_factorization,
        ← Nat.cardFactors_eq_sum_divisorsFactorizationRelIso m hm d] using
        hk d (mem_subtype.mp hd))
  rwa [card_map, card_subtype, filter_true_of_mem hsm,
    ← Nat.card_filter_cardFactors_eq_card_piFin m hm] at hbound

/-- **Sperner's theorem for divisors.** A family of divisors of `m`, no two distinct members of
which divide each other, has at most as many elements as the middle `Ω`-level of the divisors.
No nonzero hypothesis on `m` is needed: `Nat.divisors 0 = ∅`. -/
theorem sperner_divisors {m : ℕ} {s : Finset ℕ}
    (hs : IsAntichain (· ∣ ·) (s : Set ℕ)) (hsm : s ⊆ m.divisors) :
    #s ≤ #{d ∈ m.divisors | Ω d = Ω m / 2} := by
  refine hs.card_le_of_forall_mem_uIcc_divisors hsm fun d hd ↦ ?_
  have := Nat.cardFactors_le_of_mem_divisors (hsm hd)
  exact mem_uIcc.2 (by omega)

end IsAntichain
