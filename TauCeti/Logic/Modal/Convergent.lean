/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Relation

/-!
# Relational powers and Geach convergence of Kripke frames

A Kripke frame is a type `W` of worlds with an accessibility relation `R : W → W → Prop`. The
Geach formula `◇ʰ□ⁱp → □ʲ◇ᵏp` is valid on a frame exactly when the frame is
`(h, i, j, k)`-convergent: whenever `y` is reached from `x` in `h` steps and `z` in `j` steps,
some world is reached from `y` in `i` steps and from `z` in `k` steps. This file develops the
frame side of that correspondence, which mentions no formula.

Paths of a fixed length are measured by the relational power `Relation.relPow R n`.

* `TauCeti.Modal.Convergent h i j k R` is `(h, i, j, k)`-convergence.
* `TauCeti.Modal.convergent_iff_comp_le` restates it as an inclusion of relations: the converse of
  `relPow R h` composed with `relPow R j` is contained in `relPow R i` composed with the converse
  of `relPow R k`.
* The parameters `(0, 1, 0, 0)`, `(0, 1, 2, 0)`, `(0, 0, 1, 1)`, `(1, 0, 1, 1)` and `(0, 1, 0, 1)`
  of the schemas T, 4, B, 5 and D give reflexivity, transitivity, symmetry, the euclidean
  property and seriality (`convergent_iff_refl`, `convergent_iff_trans`, `convergent_iff_symm`,
  `convergent_iff_euclidean` and `convergent_iff_serial`).
* `TauCeti.Modal.equivalence_iff_convergent`: the equivalence relations are exactly the frames
  convergent for the parameters of T and 5, through the characterisation of equivalence relations
  as the reflexive euclidean relations, `Relation.equivalence_iff_refl_and_euclidean`.

## References

* James Garson, *Modal Logic*, Stanford Encyclopedia of Philosophy, revision of 23 January 2023,
  §9 (hijk-convergence), reporting the correspondence of Lemmon and Scott.
* E. J. Lemmon and D. Scott, *An Introduction to Modal Logic*, Blackwell, 1977.
* Richard Zach, *Boxes and Diamonds*, Fall 2025, Theorems 2.1 and 2.6 and Corollary 2.8,
  pp. 22–28, for the special frame conditions, and Proposition 2.12, p. 31, for reflexive
  euclidean relations.
-/

public section

open Relation

namespace TauCeti.Modal

variable {W : Type*} {R : W → W → Prop}

/-- `(h, i, j, k)`-convergence of a frame: if `y` is reached from `x` in `h` steps and `z` is
reached from `x` in `j` steps, then some `u` is reached from `y` in `i` steps and from `z` in
`k` steps. It is the frame condition of the Geach schema `◇ʰ□ⁱφ → □ʲ◇ᵏφ`. -/
def Convergent (h i j k : ℕ) (R : W → W → Prop) : Prop :=
  ∀ x y z, relPow R h x y → relPow R j x z → ∃ u, relPow R i y u ∧ relPow R k z u

/-- Unfolds `(h, i, j, k)`-convergence to its defining statement about paths. -/
theorem convergent_iff {h i j k : ℕ} :
    Convergent h i j k R ↔
      ∀ x y z, relPow R h x y → relPow R j x z → ∃ u, relPow R i y u ∧ relPow R k z u :=
  Iff.rfl

/-- `(h, i, j, k)`-convergence as an inclusion of relations: the converse of `relPow R h`
followed by `relPow R j` is contained in `relPow R i` followed by the converse of `relPow R k`. -/
theorem convergent_iff_comp_le {h i j k : ℕ} :
    Convergent h i j k R ↔
      Comp (flip (relPow R h)) (relPow R j) ≤ Comp (relPow R i) (flip (relPow R k)) :=
  ⟨fun hR y z ⟨x, hy, hz⟩ => hR x y z hy hz, fun hR x y z hy hz => hR y z ⟨x, hy, hz⟩⟩

/-- The parameters `(0, 1, 0, 0)` of the schema T, `□φ → φ`, give reflexivity. -/
@[simp] theorem convergent_iff_refl : Convergent 0 1 0 0 R ↔ ∀ x, R x x := by
  simp [convergent_iff_comp_le, Pi.le_def, Comp, flip]

/-- The parameters `(0, 1, 2, 0)` of the schema 4, `□φ → □□φ`, give transitivity. -/
@[simp] theorem convergent_iff_trans :
    Convergent 0 1 2 0 R ↔ ∀ x y z, R x y → R y z → R x z := by
  simp only [convergent_iff_comp_le, relPow_zero, relPow_succ, comp_eq, Pi.le_def, Comp, flip,
    exists_eq_left, exists_eq_right', le_Prop_eq, forall_exists_index, and_imp]
  exact ⟨fun hR x y z => hR x z y, fun hR x z y => hR x y z⟩

/-- The parameters `(0, 0, 1, 1)` of the schema B, `φ → □◇φ`, give symmetry. -/
@[simp] theorem convergent_iff_symm : Convergent 0 0 1 1 R ↔ ∀ x y, R x y → R y x := by
  simp [convergent_iff_comp_le, Pi.le_def, Comp, flip]

/-- The parameters `(1, 0, 1, 1)` of the schema 5, `◇φ → □◇φ`, give the euclidean property. -/
@[simp] theorem convergent_iff_euclidean :
    Convergent 1 0 1 1 R ↔ ∀ x y z, R x y → R x z → R y z := by
  simp only [convergent_iff_comp_le, relPow_one, relPow_zero, eq_comp, Pi.le_def, Comp, flip,
    le_Prop_eq, forall_exists_index, and_imp]
  exact ⟨fun hR x y z hy hz => hR z y x hz hy, fun hR y z x hy hz => hR x z y hz hy⟩

/-- The parameters `(0, 1, 0, 1)` of the schema D, `□φ → ◇φ`, say that every world has a
successor. -/
@[simp] theorem convergent_iff_serial : Convergent 0 1 0 1 R ↔ ∀ x, ∃ y, R x y := by
  simp [convergent_iff_comp_le, Pi.le_def, Comp, flip]

/-- The equivalence relations are exactly the frames convergent for the parameters `(0, 1, 0, 0)`
of T and `(1, 0, 1, 1)` of 5. -/
theorem equivalence_iff_convergent :
    Equivalence R ↔ Convergent 0 1 0 0 R ∧ Convergent 1 0 1 1 R := by
  rw [equivalence_iff_refl_and_euclidean, convergent_iff_refl, convergent_iff_euclidean]

end TauCeti.Modal
