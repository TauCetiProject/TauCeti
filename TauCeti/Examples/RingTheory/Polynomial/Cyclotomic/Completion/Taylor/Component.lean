/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Component
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Component

/-!
# Connected sets of orders and domains: examples

The ring `ℤ[q]^{1, 2}` is a domain, as `1` and `2` are adjacent over `ℤ`. The ring `ℤ[q]^{1, 6}` is
not, as `1` and `6` are not joined inside `{1, 6}`, but both of its comaximal factors are domains.
The order `0` has to be excluded: `ℤ[q]^{0, 1}` is a domain, although `{0, 1}` is not connected.
-/

namespace TauCeti.Examples

open CycloCompletion

/-- `ℤ[q]^{1, 2}` is a domain and `ℤ[q]^{1, 6}` is not. -/
example : IsDomain (CycloCompletion ℤ {1, 2}) ∧ ¬IsDomain (CycloCompletion ℤ {1, 6}) := by
  rw [isDomain_int_iff_isCycloAdjConnected (by simp),
    isDomain_int_iff_isCycloAdjConnected (by simp), IsCycloAdjConnected, IsCycloAdjConnected,
    Relation.isChainConnectedOn_pair_iff, Relation.isChainConnectedOn_pair_iff]
  exact ⟨cycloAdjacent_int_iff.2 (.inr ⟨2, Nat.prime_two, 1, by simp⟩),
    fun h ↦ h.not_isCoprime_cyclotomic (by simp) isCoprime_cyclotomic_one_six⟩

/-- Both factors of the component decomposition of `ℤ[q]^{1, 6}` are domains. -/
example (c : Quotient (cycloComaximalSetoid ℤ {1, 6})) :
    IsDomain (CycloCompletion ℤ (cycloComaximalClass ℤ {1, 6} c)) := by
  obtain ⟨⟨n, hn⟩, rfl⟩ := Quotient.exists_rep c
  refine isDomain_int_cycloComaximalClass (mem_cycloComaximalClass_mk hn) ?_
  rcases hn with rfl | rfl <;> norm_num

/-- `ℤ[q]^{0, 1}` is a domain, although `{0, 1}` is not connected over `ℤ`. -/
example : IsDomain (CycloCompletion ℤ {0, 1}) ∧ ¬IsCycloAdjConnected ℤ {0, 1} := by
  refine ⟨?_, fun h ↦ (Relation.isChainConnectedOn_pair_iff.1 h).not_isCoprime_cyclotomic (by simp)
    (by simpa using isCoprime_one_left)⟩
  have : IsDomain (CycloCompletion ℤ {1}) :=
    (isDomain_int_iff_isCycloAdjConnected (by simp)).2 (Relation.isChainConnectedOn_singleton 1)
  refine Function.Injective.isDomain (restrict ℤ (by simp : ({1} : Set ℕ) ⊆ {0, 1})).toRingHom
    ((restrict_injective_iff_chain_of_isNoetherianRing _).2 ?_)
  rintro n (rfl | rfl) hn
  exacts [absurd hn (lt_irrefl 0), ⟨1, rfl, .refl⟩]

end TauCeti.Examples
