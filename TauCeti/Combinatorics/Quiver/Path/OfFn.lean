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

/-- The path assembled from consecutive arrows visits the prescribed vertices in order. -/
@[simp]
theorem vertices_ofFn {n : ℕ} (v : Fin (n + 1) → V) (e : ∀ i : Fin n, v i.castSucc ⟶ v i.succ) :
    (ofFn v e).vertices = List.ofFn v := by
  induction n with
  | zero => simp [ofFn, List.ofFn_succ]
  | succ n ih =>
    -- The recursive prefix starts at `Fin.castSucc 0`, definitionally the first vertex.
    change ((ofFn (fun i => v i.castSucc) (fun i => e i.castSucc)).vertices).concat
      (v (Fin.last (n + 1))) = List.ofFn v
    rw [ih, List.ofFn_succ' v]

end Quiver.Path
