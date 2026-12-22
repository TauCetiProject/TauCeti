/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Basic

/-!
# Objects of the model with scalar endomorphisms

Over a nontrivial commutative ring `R`, an object of the model category of F-symbols whose
endomorphisms are the scalars `R` is isomorphic to exactly one of the simple objects
`TauCeti.FSymbols.Model.simple P a`. So an `R`-linear equivalence between two models sends each
simple object to a simple object. `R` may have zero divisors and idempotents: the
endomorphisms of an object `X` are a free module of rank `∑ a, |X.basis a| ^ 2`, so if this rank is
`1` then `X` has a single basis vector.

## Main results

* `TauCeti.FSymbols.Model.existsUnique_nonempty_iso_simple`: an object with scalar endomorphisms
  is isomorphic to exactly one simple object.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti.FSymbols.Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R] {N : FusionRules ι}
  {P : PreFSymbols R N}

/-- An object with a single basis vector, in grade `a`, is isomorphic to `simple a`. -/
theorem nonempty_iso_simple_of_card {X : Model P} {a : ι}
    (h : ∀ b, Fintype.card (X.basis b) = if b = a then 1 else 0) : Nonempty (X ≅ simple P a) := by
  refine ⟨isoOfEquiv fun b ↦ Fintype.equivOfCardEq ?_⟩
  rw [h b]
  split_ifs with hb
  · subst hb
    exact Fintype.card_unique.symm
  · have := isEmpty_simple_basis (P := P) hb
    exact Fintype.card_eq_zero.symm

/-- **Objects with scalar endomorphisms are simple.** Over a nontrivial commutative ring, an object
of the model whose endomorphisms are the scalars is isomorphic to exactly one `simple a`. -/
theorem existsUnique_nonempty_iso_simple [Nontrivial R] {X : Model P}
    (hX : Function.Bijective (algebraMap R (End X))) : ∃! a, Nonempty (X ≅ simple P a) := by
  have hrank : ∑ a, Fintype.card (X.basis a) * Fintype.card (X.basis a) = 1 := by
    rw [← finrank_hom (P := P) X X, ← (End.linearEquiv (R := R)).finrank_eq,
      ← (LinearEquiv.ofBijective (Algebra.linearMap R (End X)) hX).finrank_eq,
      Module.finrank_self]
  obtain ⟨a, ha⟩ : ∃ a, Fintype.card (X.basis a) ≠ 0 := by
    by_contra! h
    simp [h] at hrank
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun a ↦ Fintype.card (X.basis a) * Fintype.card (X.basis a)) (Finset.mem_univ a)
  have hpos : 1 ≤ Fintype.card (X.basis a) * Fintype.card (X.basis a) :=
    Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero ha)
  have hzero :
      ∑ b ∈ Finset.univ.erase a, Fintype.card (X.basis b) * Fintype.card (X.basis b) = 0 := by
    omega
  have hone : Fintype.card (X.basis a) * Fintype.card (X.basis a) = 1 := by
    omega
  have hcard : ∀ b, Fintype.card (X.basis b) = if b = a then 1 else 0 := by
    intro b
    split_ifs with hb
    · subst hb
      exact Nat.eq_one_of_mul_eq_one_left hone
    · simpa using Finset.sum_eq_zero_iff.1 hzero b (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)
  obtain ⟨e⟩ := nonempty_iso_simple_of_card hcard
  refine ⟨a, ⟨e⟩, fun b ⟨f⟩ ↦ ?_⟩
  by_contra hb
  exact (isEmpty_simple_iso (P := P) hb).elim (f.symm ≪≫ e)

end TauCeti.FSymbols.Model
