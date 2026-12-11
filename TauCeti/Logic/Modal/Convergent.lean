/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Relation

/-!
# Relational powers and Geach convergence of Kripke frames

A Kripke frame is a type `W` of worlds with an accessibility relation `R : W → W → Prop`. The
Geach formula `◇ʰ□ⁱp → □ʲ◇ᵏp` is valid on a frame exactly when the frame is
`(h, i, j, k)`-convergent: whenever `y` is reached from `x` in `h` steps and `z` in `j` steps,
some world is reached from `y` in `i` steps and from `z` in `k` steps. This file develops the
frame side of that correspondence, which mentions no formula.

* `TauCeti.Modal.relPow R n` is the `n`-fold relational power of `R`, defined by composing `R`
  on the left of `relPow R n`. `relPow_succ_iff` and `relPow_succ_iff'` split off the first and
  the last step, and `relPow_add` splits a path at any point; these match the two ways an
  iterated box or diamond, written with `Nat.iterate`, can be unfolded.
* `TauCeti.Modal.Convergent h i j k R` is `(h, i, j, k)`-convergence.
* The parameters `(0, 1, 0, 0)`, `(0, 1, 2, 0)`, `(0, 0, 1, 1)`, `(1, 0, 1, 1)` and `(0, 1, 0, 1)`
  of the schemas T, 4, B, 5 and D give reflexivity, transitivity, symmetry, the euclidean
  property and seriality.
* `TauCeti.Modal.equivalence_iff_convergent`: the equivalence relations are exactly the frames
  convergent for the parameters of T and 5, through the characterisation of equivalence relations
  as the reflexive euclidean relations.

## References

* James Garson, *Modal Logic*, Stanford Encyclopedia of Philosophy, revision of 23 January 2023,
  §9 (hijk-convergence), reporting the correspondence of Lemmon and Scott.
* E. J. Lemmon and D. Scott, *An Introduction to Modal Logic*, Blackwell, 1977.
* Richard Zach, *Boxes and Diamonds*, Fall 2025, Theorems 2.1 and 2.6 and Corollary 2.8,
  pp. 22–28, for the special frame conditions, and Proposition 2.12, p. 31, for reflexive
  euclidean relations.
-/

public section

namespace TauCeti.Modal

variable {W : Type*}

/-- The `n`-fold relational power of `R`: `relPow R 0` is equality and `relPow R (n + 1) x z`
holds when `R x y` and `relPow R n y z` for some `y`. So `relPow R n x y` says that `y` is
reached from `x` in exactly `n` steps of `R`. -/
def relPow (R : W → W → Prop) : ℕ → W → W → Prop
  | 0 => Eq
  | n + 1 => Relation.Comp R (relPow R n)

variable {R : W → W → Prop} {m n : ℕ} {x y z : W}

@[simp] theorem relPow_zero (R : W → W → Prop) : relPow R 0 = Eq := (rfl)

theorem relPow_succ (R : W → W → Prop) (n : ℕ) :
    relPow R (n + 1) = Relation.Comp R (relPow R n) := (rfl)

/-- Zero steps relate a world only to itself. -/
theorem relPow_zero_iff : relPow R 0 x y ↔ x = y := Iff.rfl

/-- A path of `n + 1` steps is a first step followed by a path of `n` steps. -/
theorem relPow_succ_iff : relPow R (n + 1) x z ↔ ∃ y, R x y ∧ relPow R n y z := Iff.rfl

/-- One step of the power is one step of the relation. -/
@[simp] theorem relPow_one (R : W → W → Prop) : relPow R 1 = R := by
  rw [relPow_succ, relPow_zero]
  exact Relation.comp_eq

/-- A path of `m + n` steps splits into a path of `m` steps followed by one of `n` steps. -/
theorem relPow_add (R : W → W → Prop) (m n : ℕ) :
    relPow R (m + n) = Relation.Comp (relPow R m) (relPow R n) := by
  induction m with
  | zero => rw [Nat.zero_add, relPow_zero]; exact Relation.eq_comp.symm
  | succ m ih => rw [Nat.succ_add, relPow_succ, ih, relPow_succ, Relation.comp_assoc]

theorem relPow_add_iff : relPow R (m + n) x z ↔ ∃ y, relPow R m x y ∧ relPow R n y z := by
  simp only [relPow_add, Relation.Comp]

/-- A path of `n + 1` steps is a path of `n` steps followed by a last step. -/
theorem relPow_succ' (R : W → W → Prop) (n : ℕ) :
    relPow R (n + 1) = Relation.Comp (relPow R n) R := by
  rw [relPow_add, relPow_one]

theorem relPow_succ_iff' : relPow R (n + 1) x z ↔ ∃ y, relPow R n x y ∧ R y z := by
  simp only [relPow_succ', Relation.Comp]

theorem relPow_two_iff : relPow R 2 x z ↔ ∃ y, R x y ∧ R y z := by
  rw [relPow_succ_iff', relPow_one]

/-- `(h, i, j, k)`-convergence of a frame: if `y` is reached from `x` in `h` steps and `z` is
reached from `x` in `j` steps, then some `u` is reached from `y` in `i` steps and from `z` in
`k` steps. It is the frame condition of the Geach schema `◇ʰ□ⁱφ → □ʲ◇ᵏφ`. -/
def Convergent (h i j k : ℕ) (R : W → W → Prop) : Prop :=
  ∀ x y z, relPow R h x y → relPow R j x z → ∃ u, relPow R i y u ∧ relPow R k z u

theorem convergent_iff {h i j k : ℕ} :
    Convergent h i j k R ↔
      ∀ x y z, relPow R h x y → relPow R j x z → ∃ u, relPow R i y u ∧ relPow R k z u :=
  Iff.rfl

/-- The witness provided by a convergent frame. -/
theorem Convergent.exists_relPow {h i j k : ℕ} (hR : Convergent h i j k R)
    (hy : relPow R h x y) (hz : relPow R j x z) : ∃ u, relPow R i y u ∧ relPow R k z u :=
  hR x y z hy hz

/-- The parameters `(0, 1, 0, 0)` of the schema T, `□φ → φ`, give reflexivity. -/
theorem convergent_zero_one_zero_zero_iff : Convergent 0 1 0 0 R ↔ ∀ x, R x x := by
  simp only [convergent_iff, relPow_zero, relPow_one]
  refine ⟨fun hR x => ?_, fun hR x y z hy hz => ⟨x, hy ▸ hR x, hz.symm⟩⟩
  obtain ⟨u, hu, rfl⟩ := hR x x x rfl rfl
  exact hu

/-- The parameters `(0, 1, 2, 0)` of the schema 4, `□φ → □□φ`, give transitivity. -/
theorem convergent_zero_one_two_zero_iff :
    Convergent 0 1 2 0 R ↔ ∀ x y z, R x y → R y z → R x z := by
  simp only [convergent_iff, relPow_zero, relPow_one, relPow_two_iff]
  refine ⟨fun hR x y z hxy hyz => ?_, fun hR x y z hy ⟨w, hxw, hwz⟩ => ⟨z, hy ▸ hR x w z hxw hwz,
    rfl⟩⟩
  obtain ⟨u, hu, rfl⟩ := hR x x z rfl ⟨y, hxy, hyz⟩
  exact hu

/-- The parameters `(0, 0, 1, 1)` of the schema B, `φ → □◇φ`, give symmetry. -/
theorem convergent_zero_zero_one_one_iff : Convergent 0 0 1 1 R ↔ ∀ x y, R x y → R y x := by
  simp only [convergent_iff, relPow_zero, relPow_one]
  refine ⟨fun hR x y hxy => ?_, fun hR x y z hy hz => ⟨y, rfl, hy ▸ hR x z hz⟩⟩
  obtain ⟨u, rfl, hu⟩ := hR x x y rfl hxy
  exact hu

/-- The parameters `(1, 0, 1, 1)` of the schema 5, `◇φ → □◇φ`, give the euclidean property. -/
theorem convergent_one_zero_one_one_iff :
    Convergent 1 0 1 1 R ↔ ∀ x y z, R x y → R x z → R y z := by
  simp only [convergent_iff, relPow_zero, relPow_one]
  refine ⟨fun hR x y z hxy hxz => ?_, fun hR x y z hy hz => ⟨y, rfl, hR x z y hz hy⟩⟩
  obtain ⟨u, rfl, hu⟩ := hR x z y hxz hxy
  exact hu

/-- The parameters `(0, 1, 0, 1)` of the schema D, `□φ → ◇φ`, say that every world has a
successor. -/
theorem convergent_zero_one_zero_one_iff : Convergent 0 1 0 1 R ↔ ∀ x, ∃ y, R x y := by
  simp only [convergent_iff, relPow_zero, relPow_one]
  refine ⟨fun hR x => ?_, fun hR x y z hy hz => ?_⟩
  · obtain ⟨u, hu, -⟩ := hR x x x rfl rfl
    exact ⟨u, hu⟩
  · subst hy hz
    obtain ⟨u, hu⟩ := hR x
    exact ⟨u, hu, hu⟩

/-- The equivalence relations are exactly the reflexive euclidean relations. -/
theorem equivalence_iff_refl_and_euclidean :
    Equivalence R ↔ (∀ x, R x x) ∧ ∀ x y z, R x y → R x z → R y z := by
  refine ⟨fun hR => ⟨hR.refl, fun x y z hxy hxz => hR.trans (hR.symm hxy) hxz⟩,
    fun ⟨hrefl, heucl⟩ => ?_⟩
  have hsymm {x y : W} (hxy : R x y) : R y x := heucl x y x hxy (hrefl x)
  exact ⟨hrefl, hsymm, fun hxy hyz => heucl _ _ _ (hsymm hxy) hyz⟩

/-- The equivalence relations are exactly the frames convergent for the parameters `(0, 1, 0, 0)`
of T and `(1, 0, 1, 1)` of 5. -/
theorem equivalence_iff_convergent :
    Equivalence R ↔ Convergent 0 1 0 0 R ∧ Convergent 1 0 1 1 R := by
  rw [equivalence_iff_refl_and_euclidean, convergent_zero_one_zero_zero_iff,
    convergent_one_zero_one_one_iff]

end TauCeti.Modal
