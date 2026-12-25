/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Logic.Modal.Correspondence
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Regression examples: truth values on the three-world cycle and path

These examples compute Kripke semantics on two frames with worlds `Fin 3`, from a downstream
module, through public statements only:

* the cycle `0 → 1 → 2 → 0`, where world `i` sees exactly `i + 1`;
* the path `0 → 1 → 2`, where world `i` sees exactly the world with value `i + 1`.

For every valuation `V` and variable `p`, they give the truth values of `□p`, `◇p`, `□◇p` and
`◇□p` at each world as a condition on `V p`. On the cycle, `□p` and `◇p` agree, both reading
`p` one step ahead, and `□◇p` and `◇□p` both read `p` two steps ahead. On the path, the
last world has no successor, so every box is true and every diamond false there.

They also check two consequences. Correspondence is about frames, not models: on the cycle
with a valuation invariant under rotation, every instance of T and of 4 is true at every
world, although the frame is neither reflexive nor transitive, and a valuation that is not
invariant refutes both. And a world without successor makes `□⊥` true and `◇(⊥ → ⊥)` false.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Definition 1.7 and Proposition 1.8, and
  Corollary 2.8.
-/

open TauCeti.Modal Formula

variable {α : Type*} (V : α → Set (Fin 3)) (p : α)

/-! ### The cycle `0 → 1 → 2 → 0` -/

-- `□p` is true at `i` exactly when `p` is true at `i + 1`.
example (i : Fin 3) : Sat (fun i j => j = i + 1) V i (box (var p)) ↔ i + 1 ∈ V p := by
  simp

-- `◇p` is true at `i` exactly when `p` is true at `i + 1`.
example (i : Fin 3) : Sat (fun i j => j = i + 1) V i (var p).dia ↔ i + 1 ∈ V p := by
  simp

-- `□◇p` is true at `i` exactly when `p` is true at `i + 2`.
example (i : Fin 3) : Sat (fun i j => j = i + 1) V i (box (var p).dia) ↔ i + 2 ∈ V p := by
  simp [add_assoc, show (1 : Fin 3) + 1 = 2 from rfl]

-- `◇□p` is true at `i` exactly when `p` is true at `i + 2`.
example (i : Fin 3) : Sat (fun i j => j = i + 1) V i (box (var p)).dia ↔ i + 2 ∈ V p := by
  simp [add_assoc, show (1 : Fin 3) + 1 = 2 from rfl]

-- If the rotation `i ↦ i + 1` preserves the valuation, it is an automorphism of the model, so
-- every instance of T and of 4 is true at every world ...
example (hV : ∀ q i, i + 1 ∈ V q ↔ i ∈ V q) (φ : Formula α) (i : Fin 3) :
    Sat (fun i j => j = i + 1) V i (imp (box φ) φ) ∧
      Sat (fun i j => j = i + 1) V i (imp (box φ) (box (box φ))) := by
  have hrot (j : Fin 3) :
      Sat (fun i j => j = i + 1) V (j + 1) φ ↔ Sat (fun i j => j = i + 1) V j φ := by
    have h := sat_comap_iff (fun i j : Fin 3 => j = i + 1) V (f := (· + 1))
      (fun _ y _ => ⟨y - 1, sub_add_cancel y 1⟩) j φ
    have hV' : (fun q => (· + 1) ⁻¹' V q) = V := funext fun q => Set.ext fun i => hV q i
    simp only [add_left_inj, hV'] at h
    exact h.symm
  simp only [sat_imp, sat_box, forall_eq]
  exact ⟨fun h => (hrot i).mp h, fun h => (hrot (i + 1)).mpr h⟩

-- ... although the cycle is neither reflexive nor transitive ...
example : ¬∀ i : Fin 3, i = i + 1 := fun h => by simpa using h 0

example : ¬∀ i j k : Fin 3, j = i + 1 → k = j + 1 → k = i + 1 := fun h => by
  simpa using h 0 1 2 rfl rfl

-- ... and with `p` true only at `1`, both `□p → p` and `□p → □□p` fail at `0`.
example : ¬Sat (fun i j : Fin 3 => j = i + 1) (fun _ => {1}) 0 (imp (box (var p)) (var p)) := by
  simp

example : ¬Sat (fun i j : Fin 3 => j = i + 1) (fun _ => {1}) 0
    (imp (box (var p)) (box (box (var p)))) := by
  simp

/-! ### The path `0 → 1 → 2` -/

-- `□p` is true at `0` exactly when `p` is true at `1`, at `1` exactly when `p` is true at `2`,
-- and always at `2`.
example : Sat (fun i j : Fin 3 => j.val = i.val + 1) V 0 (box (var p)) ↔ 1 ∈ V p := by
  simp [Fin.forall_fin_succ]

example : Sat (fun i j : Fin 3 => j.val = i.val + 1) V 1 (box (var p)) ↔ 2 ∈ V p := by
  simp [Fin.forall_fin_succ]

example : Sat (fun i j : Fin 3 => j.val = i.val + 1) V 2 (box (var p)) := by
  simp [Fin.forall_fin_succ]

-- `◇p` is true at `0` exactly when `p` is true at `1`, at `1` exactly when `p` is true at `2`,
-- and never at `2`.
example : Sat (fun i j : Fin 3 => j.val = i.val + 1) V 0 (var p).dia ↔ 1 ∈ V p := by
  simp [Fin.exists_fin_succ]

example : Sat (fun i j : Fin 3 => j.val = i.val + 1) V 1 (var p).dia ↔ 2 ∈ V p := by
  simp [Fin.exists_fin_succ]

example : ¬Sat (fun i j : Fin 3 => j.val = i.val + 1) V 2 (var p).dia := by
  simp [Fin.exists_fin_succ]

-- `□◇p` is true at `0` exactly when `p` is true at `2`, never at `1`, and always at `2`.
example : Sat (fun i j : Fin 3 => j.val = i.val + 1) V 0 (box (var p).dia) ↔ 2 ∈ V p := by
  simp [Fin.forall_fin_succ, Fin.exists_fin_succ]

example : ¬Sat (fun i j : Fin 3 => j.val = i.val + 1) V 1 (box (var p).dia) := by
  simp [Fin.forall_fin_succ, Fin.exists_fin_succ]

example : Sat (fun i j : Fin 3 => j.val = i.val + 1) V 2 (box (var p).dia) := by
  simp [Fin.forall_fin_succ]

-- `◇□p` is true at `0` exactly when `p` is true at `2`, always at `1`, and never at `2`.
example : Sat (fun i j : Fin 3 => j.val = i.val + 1) V 0 (box (var p)).dia ↔ 2 ∈ V p := by
  simp [Fin.forall_fin_succ, Fin.exists_fin_succ]

example : Sat (fun i j : Fin 3 => j.val = i.val + 1) V 1 (box (var p)).dia := by
  simp [Fin.forall_fin_succ, Fin.exists_fin_succ]

example : ¬Sat (fun i j : Fin 3 => j.val = i.val + 1) V 2 (box (var p)).dia := by
  simp [Fin.exists_fin_succ]

-- At the world `2`, which has no successor, `□⊥` is true and `◇(⊥ → ⊥)` is false.
example : Sat (fun i j : Fin 3 => j.val = i.val + 1) V 2 (box bot) := by
  simp [Fin.forall_fin_succ]

example : ¬Sat (fun i j : Fin 3 => j.val = i.val + 1) V 2 (imp bot bot).dia := by
  simp [Fin.exists_fin_succ]
