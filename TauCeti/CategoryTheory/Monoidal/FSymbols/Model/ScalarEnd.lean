/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Basic
import TauCeti.Algebra.Order.BigOperators.Group.Finset

/-!
# Objects of the model with scalar endomorphisms

Over a nontrivial commutative ring `R`, an object of the model category of F-symbols whose
endomorphisms are the scalars `R` is isomorphic to exactly one of the simple objects
`TauCeti.FSymbols.Model.simple P a`. So an `R`-linear equivalence between the models of `P` and `Q`
sends each `simple P a` to an object isomorphic to exactly one `simple Q b`. `R` may have zero
divisors and idempotents: the endomorphisms of an object `X` are a free module of rank
`∑ a, |X.basis a| ^ 2`, and this rank is `1` if and only if `X` has a single basis vector.

## Main results

* `TauCeti.FSymbols.Model.finrank_end_eq_one_iff`: the endomorphisms of an object have rank `1` if
  and only if it is isomorphic to exactly one `simple P a`.
* `TauCeti.FSymbols.Model.existsUnique_nonempty_iso_simple`: an object with scalar endomorphisms
  is isomorphic to exactly one `simple P a`.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti.FSymbols.Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} {N : FusionRules ι}

section CommSemiring

variable [CommSemiring R] {P : PreFSymbols R N}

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

end CommSemiring

variable [CommRing R] [Nontrivial R] {P : PreFSymbols R N}

/-- Over a nontrivial commutative ring, the endomorphisms of an object of the model have rank `1`
if and only if the object is isomorphic to exactly one `simple a`. -/
theorem finrank_end_eq_one_iff {X : Model P} :
    Module.finrank R (X ⟶ X) = 1 ↔ ∃! a, Nonempty (X ≅ simple P a) := by
  refine ⟨fun hX ↦ ?_, fun ⟨a, ⟨e⟩, _⟩ ↦ ?_⟩
  swap
  · rw [(Linear.homCongr R e e).finrank_eq,
      (isSplitSimpleFamily_simple (P := P)).finrank_hom_self a]
  have hrank : ∑ a, Fintype.card (X.basis a) * Fintype.card (X.basis a) = 1 := by
    rw [← finrank_hom (P := P) X X, hX]
  obtain ⟨a, ha⟩ := Fintype.exists_eq_ite_of_sum_eq_one hrank
  have hcard (b : ι) : Fintype.card (X.basis b) = if b = a then 1 else 0 := by
    have h := ha b
    split_ifs at h ⊢
    · exact Nat.eq_one_of_mul_eq_one_left h
    · exact mul_self_eq_zero.1 h
  obtain ⟨e⟩ := nonempty_iso_simple_of_card hcard
  refine ⟨a, ⟨e⟩, fun b ⟨f⟩ ↦ ?_⟩
  by_contra hb
  exact (isEmpty_simple_iso (P := P) hb).elim (f.symm ≪≫ e)

/-- **Objects with scalar endomorphisms are the standard simple objects.** Over a nontrivial
commutative ring, an object of the model whose endomorphisms are the scalars is isomorphic to
exactly one `simple a`. -/
theorem existsUnique_nonempty_iso_simple {X : Model P}
    (hX : Function.Bijective (algebraMap R (End X))) : ∃! a, Nonempty (X ≅ simple P a) := by
  rw [← finrank_end_eq_one_iff, ← (End.linearEquiv (R := R)).finrank_eq]
  exact Module.finrank_of_bijective_algebraMap hX

end TauCeti.FSymbols.Model
