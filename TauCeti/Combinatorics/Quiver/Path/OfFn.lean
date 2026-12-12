/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Data.List.OfFn

/-!
# Quiver paths from finite vertex sequences

Consecutive arrows along a finite vertex sequence assemble into a quiver path
with exactly those vertices, in the given order.
-/

public section

namespace Quiver.Path

variable {V : Type*} [Quiver V]

/-- Assemble the arrows between consecutive vertices into a path. -/
def ofFn : ∀ {n : ℕ} (v : Fin (n + 1) → V),
    (∀ i : Fin n, v i.castSucc ⟶ v i.succ) → Path (v 0) (v (Fin.last n))
  | 0, _, _ => .nil
  | n + 1, v, e =>
    (ofFn (fun i => v i.castSucc) (fun i => e i.castSucc)).cons (e (Fin.last n))

/-- A singleton vertex sequence gives the empty path at that vertex. -/
@[simp]
theorem ofFn_zero (v : Fin 1 → V) (e : ∀ i : Fin 0, v i.castSucc ⟶ v i.succ) :
    ofFn v e = .nil :=
  (rfl)

/-- Appending an arrow to the sequence appends it to the path of the prefix. -/
theorem ofFn_succ {n : ℕ} (v : Fin (n + 2) → V)
    (e : ∀ i : Fin (n + 1), v i.castSucc ⟶ v i.succ) :
    ofFn v e = (ofFn (fun i => v i.castSucc) (fun i => e i.castSucc)).cons (e (Fin.last n)) :=
  (rfl)

/-- The path assembled from consecutive arrows visits the prescribed vertices in order. -/
@[simp]
theorem vertices_ofFn {n : ℕ} (v : Fin (n + 1) → V) (e : ∀ i : Fin n, v i.castSucc ⟶ v i.succ) :
    (ofFn v e).vertices = List.ofFn v := by
  induction n with
  | zero => simp [List.ofFn_succ]
  | succ n ih =>
    -- The recursive prefix starts at `Fin.castSucc 0`, definitionally the first vertex.
    change ((ofFn (fun i => v i.castSucc) (fun i => e i.castSucc)).vertices).concat
      (v (Fin.last (n + 1))) = List.ofFn v
    rw [ih, List.ofFn_succ' v]

/-- The path assembled from `n` consecutive arrows has length `n`. -/
@[simp]
theorem length_ofFn {n : ℕ} (v : Fin (n + 1) → V) (e : ∀ i : Fin n, v i.castSucc ⟶ v i.succ) :
    (ofFn v e).length = n := by
  simpa only [vertices_length, List.length_ofFn, Nat.add_right_cancel_iff] using
    congrArg List.length (vertices_ofFn v e)

end Quiver.Path
