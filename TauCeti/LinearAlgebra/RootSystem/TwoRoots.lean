/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Defs
import TauCeti.LinearAlgebra.RootSystem.Basic
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Root pairings with exactly two roots

Let `P` be a root pairing over a domain `R` with `2 ≠ 0`, with exactly two roots, enumerated by
`s : Fin 2 ≃ ι`. The two roots are opposite
(`RootPairing.eq_reflectionPerm_self_of_equiv_fin_two`). This file records the consequences for the
roots, the coroots and their pairings. These are the root data of semisimple rank one.

## Main results

All results assume that `R` is a domain with `2 ≠ 0`.

* `RootPairing.root_one_of_equiv_fin_two`, `RootPairing.coroot_one_of_equiv_fin_two`: the second
  root and coroot are the negatives of the first.
* `RootPairing.eq_or_eq_reflectionPerm_of_equiv_fin_two`: every root is a given root or its
  opposite.
* `RootPairing.eq_and_pairing_eq_or_eq_and_pairing_eq_of_equiv_fin_two`: every
  root is one of the two, and pairs with the first coroot to `2` or to `-2`.
* `RootPairing.root_ne_root_add_root_of_equiv_fin_two`: no root is a sum of two roots, if `3 ≠ 0`.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (s : Fin 2 ≃ ι)

/-- Over a domain with `2 ≠ 0`, if there are exactly two roots, then the second is the negative of
the first. -/
theorem root_one_of_equiv_fin_two : P.root (s 1) = -P.root (s 0) := by
  rw [P.eq_reflectionPerm_self_of_equiv_fin_two s, P.root_reflectionPerm, P.reflection_apply_self,
    neg_neg]

/-- Over a domain with `2 ≠ 0`, if there are exactly two roots, then the second coroot is the
negative of the first. -/
theorem coroot_one_of_equiv_fin_two : P.coroot (s 1) = -P.coroot (s 0) :=
  P.flip.root_one_of_equiv_fin_two s

include s in
/-- Over a domain with `2 ≠ 0`, if there are exactly two roots, then every root is a given root `i`
or the opposite of `i`. -/
theorem eq_or_eq_reflectionPerm_of_equiv_fin_two (i j : ι) : j = i ∨ j = P.reflectionPerm i i := by
  have : Finite ι := .of_equiv _ s
  let _ := P.indexNeg
  exact Finite.eq_or_eq_of_card_le_two (by rw [Nat.card_congr s.symm, Nat.card_fin])
    (P.ne_neg i) j

/-- Over a domain with `2 ≠ 0`, if there are exactly two roots, then every root is the first, which
pairs with its coroot to `2`, or the second, which pairs with the coroot of the first to `-2`. -/
theorem eq_and_pairing_eq_or_eq_and_pairing_eq_of_equiv_fin_two (i : ι) :
    (i = s 0 ∧ P.pairing i (s 0) = 2) ∨ (i = s 1 ∧ P.pairing i (s 0) = -2) := by
  obtain ⟨a, rfl⟩ := s.surjective i
  fin_cases a
  · exact .inl ⟨rfl, P.pairing_same (s 0)⟩
  · refine .inr ⟨rfl, ?_⟩
    rw [Fin.mk_one, ← P.root_coroot_eq_pairing, root_one_of_equiv_fin_two, map_neg,
      LinearMap.neg_apply, P.root_coroot_two]

include s in
/-- Over a domain with `2 ≠ 0` and `3 ≠ 0`, if there are exactly two roots, then no root is a sum of
two roots. In characteristic three, `-α = α + α`. -/
theorem root_ne_root_add_root_of_equiv_fin_two [NeZero (3 : R)] (i j k : ι) :
    P.root k ≠ P.root i + P.root j := by
  intro h
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  have h6 : (2 : R) * 3 ≠ 0 := mul_ne_zero h2 three_ne_zero
  have h' := congrArg (P.coroot' (s 0)) h
  simp only [map_add, root_coroot'_eq_pairing] at h'
  rcases P.eq_and_pairing_eq_or_eq_and_pairing_eq_of_equiv_fin_two s i with ⟨-, hi⟩ | ⟨-, hi⟩ <;>
    rcases P.eq_and_pairing_eq_or_eq_and_pairing_eq_of_equiv_fin_two s j with ⟨-, hj⟩ | ⟨-, hj⟩ <;>
    rcases P.eq_and_pairing_eq_or_eq_and_pairing_eq_of_equiv_fin_two s k with ⟨-, hk⟩ | ⟨-, hk⟩ <;>
    rw [hi, hj, hk] at h' <;>
    first
    | exact h2 (by linear_combination h')
    | exact h2 (by linear_combination -h')
    | exact h6 (by linear_combination h')
    | exact h6 (by linear_combination -h')

end RootPairing
