/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Sym.Card
import TauCeti.Data.Multiset.Filter

/-!
# Multisets of bounded size

On a finite type `α` with `ℓ` elements, the multisets of size at most `n` form a finite set of
cardinality `binom(n + ℓ, ℓ)` (`Multiset.exists_finset_mem_iff_card_le`). Indeed, forgetting the
copies of `none` is a bijection from the multisets of size exactly `n` on `Option α`, that is from
`Sym (Option α) n`, onto them: the number of copies of `none` is recovered as `n` minus the size of
the rest. Mathlib counts `Sym (Option α) n` by `Sym.card_sym_eq_choose`.

In W00, Theorem 8.18 (Wüstholz's lemma), these multisets index the monomials of degree at most
`S₀` in `ℓ` polynomials, whose number `binom(S₀ + ℓ, ℓ)` is the multiplicity factor of the lemma.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §8.3.3, Theorem 8.18.
-/

public section

open Finset

namespace Multiset

/-- **The multisets of bounded size.** On a finite type `α`, the multisets of size at most `n` form
a finite set of cardinality `binom(n + #α, #α)`. -/
theorem exists_finset_mem_iff_card_le (α : Type*) [Fintype α] (n : ℕ) :
    ∃ 𝒜 : Finset (Multiset α), (∀ m, m ∈ 𝒜 ↔ card m ≤ n) ∧
      #𝒜 = (n + Fintype.card α).choose (Fintype.card α) := by
  classical
  -- a multiset over `Option α` is its points `some a` together with its copies of `none`
  have hdec (s : Multiset (Option α)) :
      (s.filterMap id).map some + replicate (s.count none) none = s := by
    rw [map_some_filterMap_id, filter_ne_add_replicate_count]
  have hcard (s : Multiset (Option α)) : card (s.filterMap id) + s.count none = card s := by
    conv_rhs => rw [← hdec s]
    simp
  refine ⟨univ.image fun s : Sym (Option α) n ↦ (s : Multiset (Option α)).filterMap id,
    fun m ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩, ?_⟩
  · obtain ⟨s, -, rfl⟩ := mem_image.mp hm
    simpa [s.property] using (hcard s).le.trans' (Nat.le_add_right _ _)
  · refine mem_image.mpr ⟨⟨m.map some + replicate (n - card m) none, by simp; omega⟩,
      mem_univ _, ?_⟩
    have h0 : (replicate (n - card m) (none : Option α)).filterMap id = 0 :=
      eq_zero_of_forall_notMem fun b hb ↦ by
        obtain ⟨a, ha, hab⟩ := (mem_filterMap _ _).mp hb
        simp [eq_of_mem_replicate ha] at hab
    simp [filterMap_add, filterMap_map, h0]
  · rw [card_image_of_injective _ fun s t hst ↦ ?_, card_univ, Sym.card_sym_eq_choose,
      Fintype.card_option, show Fintype.card α + 1 + n - 1 = n + Fintype.card α by omega,
      Nat.choose_symm_add]
    have hst' : (s : Multiset (Option α)).filterMap id = (t : Multiset (Option α)).filterMap id :=
      hst
    have hc : (s : Multiset (Option α)).count none = (t : Multiset (Option α)).count none := by
      have h₁ := hcard s
      have h₂ := hcard t
      rw [Sym.card_coe] at h₁ h₂
      rw [hst'] at h₁
      omega
    exact Sym.coe_injective (by rw [← hdec s, ← hdec t, hst', hc])

end Multiset
