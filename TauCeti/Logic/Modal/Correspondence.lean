/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Modal.Convergent
public import TauCeti.Logic.Modal.Semantics
public import TauCeti.Logic.Modal.System

/-!
# The Lemmon-Scott correspondence for Geach formulas

The Geach formula `◇ʰ□ⁱp → □ʲ◇ᵏp` of a propositional variable `p` is valid on a Kripke frame
`R` if and only if `R` is `(h, i, j, k)`-convergent. The formulas T, 4, B, 5 and D are special
cases: they are valid on a frame if and only if the frame is reflexive, transitive, symmetric,
euclidean or serial.

The correspondence is a statement about frames. A single model on a frame that is not reflexive
can make every instance of T true.

## Main statements

* `TauCeti.Modal.sat_box_iterate`, `TauCeti.Modal.sat_dia_iterate`: `□ⁿφ` and `◇ⁿφ` are true at
  `w` when `φ` is true at every world, or at some world, reached from `w` in `n` steps.
* `TauCeti.Modal.Convergent.frameValid_geachFormula`: a convergent frame validates every instance
  of the Geach schema.
* `TauCeti.Modal.frameValid_geachFormula_var_iff`: the Geach formula of a variable is valid on a
  frame if and only if the frame is convergent.
* `TauCeti.Modal.forall_frameValid_geachAxioms_iff`: if there is a variable, every instance of
  the Geach schema is valid on a frame if and only if the frame is convergent.
* `TauCeti.Modal.frameValid_box_imp_iff`, `frameValid_box_imp_box_box_iff`,
  `frameValid_imp_box_dia_iff`, `frameValid_dia_imp_box_dia_iff` and `frameValid_box_imp_dia_iff`:
  the cases T, 4, B, 5 and D.

## References

* James Garson, "Modal Logic", *The Stanford Encyclopedia of Philosophy*, substantive revision of
  23 January 2023, Section 9 "The General Axiom", reporting the correspondence of Lemmon and
  Scott.
* E. J. Lemmon and D. Scott, *An Introduction to Modal Logic*, Blackwell, 1977.
* Richard Zach, *Boxes and Diamonds: An Open Introduction to Modal Logic*, Open Logic Project,
  Fall 2025 edition, Corollary 2.8, p. 28, with Theorems 2.1 and 2.6, pp. 22-27, for the cases
  T, 4, B and 5.
-/

public section

universe u v

namespace TauCeti.Modal

open Formula Relation

variable {α : Type u} {W : Type v}

/-- `□ⁿφ` is true at `w` if and only if `φ` is true at every world reached from `w` in `n`
steps. -/
theorem sat_box_iterate (R : W → W → Prop) (V : α → Set W) (n : ℕ) (w : W) (φ : Formula α) :
    Sat R V w (box^[n] φ) ↔ ∀ u, relPow R n w u → Sat R V u φ := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', sat_box, ih, relPow_succ_iff]
    exact ⟨fun h u ⟨y, hy, hyu⟩ => h y hy u hyu, fun h y hy u hyu => h u ⟨y, hy, hyu⟩⟩

/-- `◇ⁿφ` is true at `w` if and only if `φ` is true at some world reached from `w` in `n`
steps. -/
theorem sat_dia_iterate (R : W → W → Prop) (V : α → Set W) (n : ℕ) (w : W) (φ : Formula α) :
    Sat R V w (dia^[n] φ) ↔ ∃ u, relPow R n w u ∧ Sat R V u φ := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', sat_dia, ih, relPow_succ_iff]
    exact ⟨fun ⟨y, hy, u, hyu, hu⟩ => ⟨u, ⟨y, hy, hyu⟩, hu⟩,
      fun ⟨u, ⟨y, hy, hyu⟩, hu⟩ => ⟨y, hy, u, hyu, hu⟩⟩

/-- An `(h, i, j, k)`-convergent frame validates every instance `◇ʰ□ⁱφ → □ʲ◇ᵏφ` of the Geach
schema. -/
theorem Convergent.frameValid_geachFormula {R : W → W → Prop} {h i j k : ℕ}
    (hR : Convergent h i j k R) (φ : Formula α) : FrameValid R (geachFormula h i j k φ) := by
  simp only [frameValid_iff, geachFormula_def, sat_imp, sat_dia_iterate, sat_box_iterate]
  rintro V x ⟨y, hxy, hy⟩ z hxz
  obtain ⟨u, hyu, hzu⟩ := convergent_iff.mp hR x y z hxy hxz
  exact ⟨u, hzu, hy u hyu⟩

/-- **Lemmon-Scott correspondence.** The Geach formula `◇ʰ□ⁱp → □ʲ◇ᵏp` of a variable `p` is
valid on a frame if and only if the frame is `(h, i, j, k)`-convergent. -/
theorem frameValid_geachFormula_var_iff (R : W → W → Prop) (h i j k : ℕ) (p : α) :
    FrameValid R (geachFormula h i j k (var p)) ↔ Convergent h i j k R := by
  refine ⟨fun hv => convergent_iff.mpr fun x y z hxy hxz => ?_,
    fun hR => hR.frameValid_geachFormula _⟩
  have hx := (frameValid_iff R).mp hv (fun _ => {u | relPow R i y u}) x
  simp only [geachFormula_def, sat_imp, sat_dia_iterate, sat_box_iterate, sat_var,
    Set.mem_ofPred_eq] at hx
  obtain ⟨u, hzu, hyu⟩ := hx ⟨y, hxy, fun _ hu => hu⟩ z hxz
  exact ⟨u, hyu, hzu⟩

/-- **Lemmon-Scott correspondence for the schema.** If there is at least one variable, every
instance of the Geach schema `◇ʰ□ⁱφ → □ʲ◇ᵏφ` is valid on a frame if and only if the frame is
`(h, i, j, k)`-convergent. -/
theorem forall_frameValid_geachAxioms_iff [Nonempty α] (R : W → W → Prop) (h i j k : ℕ) :
    (∀ φ ∈ (geachAxioms h i j k : Set (Formula α)), FrameValid R φ) ↔ Convergent h i j k R := by
  rw [geachAxioms_def, Set.forall_mem_range]
  exact ⟨fun hv => (frameValid_geachFormula_var_iff R h i j k
    (Classical.arbitrary α)).mp (hv _), fun hR => hR.frameValid_geachFormula⟩

/-- The formula T, `□p → p`, is valid on a frame if and only if the frame is reflexive. -/
theorem frameValid_box_imp_iff (R : W → W → Prop) (p : α) :
    FrameValid R (imp (box (var p)) (var p)) ↔ ∀ x, R x x := by
  simpa only [geachFormula_def, Function.iterate_zero, Function.iterate_one, id_eq,
    convergent_iff_refl] using frameValid_geachFormula_var_iff R 0 1 0 0 p

/-- The formula 4, `□p → □□p`, is valid on a frame if and only if the frame is transitive. -/
theorem frameValid_box_imp_box_box_iff (R : W → W → Prop) (p : α) :
    FrameValid R (imp (box (var p)) (box (box (var p)))) ↔ ∀ x y z, R x y → R y z → R x z := by
  simpa only [geachFormula_def, Function.iterate_zero, Function.iterate_one,
    Function.iterate_succ_apply', id_eq, convergent_iff_trans] using
    frameValid_geachFormula_var_iff R 0 1 2 0 p

/-- The formula B, `p → □◇p`, is valid on a frame if and only if the frame is symmetric. -/
theorem frameValid_imp_box_dia_iff (R : W → W → Prop) (p : α) :
    FrameValid R (imp (var p) (box (var p).dia)) ↔ ∀ x y, R x y → R y x := by
  simpa only [geachFormula_def, Function.iterate_zero, Function.iterate_one, id_eq,
    convergent_iff_symm] using frameValid_geachFormula_var_iff R 0 0 1 1 p

/-- The formula 5, `◇p → □◇p`, is valid on a frame if and only if the frame is euclidean. -/
theorem frameValid_dia_imp_box_dia_iff (R : W → W → Prop) (p : α) :
    FrameValid R (imp (var p).dia (box (var p).dia)) ↔ ∀ x y z, R x y → R x z → R y z := by
  simpa only [geachFormula_def, Function.iterate_zero, Function.iterate_one, id_eq,
    convergent_iff_euclidean] using frameValid_geachFormula_var_iff R 1 0 1 1 p

/-- The formula D, `□p → ◇p`, is valid on a frame if and only if every world has a
successor. -/
theorem frameValid_box_imp_dia_iff (R : W → W → Prop) (p : α) :
    FrameValid R (imp (box (var p)) (var p).dia) ↔ ∀ x, ∃ y, R x y := by
  simpa only [geachFormula_def, Function.iterate_zero, Function.iterate_one, id_eq,
    convergent_iff_serial] using frameValid_geachFormula_var_iff R 0 1 0 1 p

end TauCeti.Modal
