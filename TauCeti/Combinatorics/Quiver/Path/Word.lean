/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Path

/-!
# Words of indexed arrows

Unlike the list of vertices, this encoding remembers which parallel arrow was used.
With the source fixed, the word determines the path including its target.
-/

public section

namespace Quiver.Path

universe u v

variable {Q : Type u} [Quiver.{v} Q] {i j : Q}

/-- Source, target and arrow, as a single letter of a path. -/
abbrev Letter (Q : Type u) [Quiver.{v} Q] := Σ i j : Q, i ⟶ j

/-- Arrows in traversal order. The empty path forgets its vertex. -/
@[expose] def word : {j : Q} → Path i j → List (Letter Q)
  | _, .nil => []
  | _, .cons p a => word p ++ [⟨_, _, a⟩]

@[simp]
theorem word_nil : word (.nil : Path i i) = [] := (rfl)

@[simp]
theorem word_cons {m : Q} (p : Path i j) (a : j ⟶ m) :
    word (p.cons a) = word p ++ [⟨j, m, a⟩] := (rfl)

@[simp]
theorem length_word (p : Path i j) : (word p).length = p.length := by
  induction p <;> simp_all [word]

theorem word_comp {l : Q} (p : Path i j) (q : Path j l) :
    word (p.comp q) = word p ++ word q := by
  induction q <;> simp_all [word]

/-- At fixed source the word determines even the endpoint of a path. -/
theorem word_injective (i : Q) :
    Function.Injective (fun p : Σ j, Path i j => word p.2) := by
  rintro ⟨j, p⟩ ⟨l, q⟩
  induction p generalizing l with
  | nil => cases q <;> simp [word]
  | @cons j m p a ih =>
    cases q with
    | nil => simp [word]
    | @cons n l q b =>
      simp only [word]
      intro h
      have hp := List.append_inj_left' h rfl
      have he := List.append_inj_right' h rfl
      obtain rfl : j = n := congrArg Sigma.fst (ih n q hp)
      obtain rfl : p = q := eq_of_heq (Sigma.mk.inj (ih j q hp)).2
      simp only [List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, and_true, true_and] at he
      obtain ⟨rfl, he⟩ := he
      cases eq_of_heq he
      rfl

end Quiver.Path
