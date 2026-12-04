/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Order.DirectedInverseSystem

/-!
# Sequential systems of linear isometries

Iterating the step maps of a sequence of normed spaces gives isometric transition maps and a
`DirectedSystem`. These allow the algebraic direct-limit construction to apply to an isometric
sequence, in particular to tensor prefixes with unit reference vectors.

The iteration uses `Nat.leRecOn`, following the sequential star-homomorphism construction
`TauCeti.seqTransHom` in `TauCeti.Algebra.Star.DirectedSystem`.
-/

public section

namespace LinearIsometry

variable {𝕜 : Type*} [Semiring 𝕜] {E : ℕ → Type*}
  [∀ n, SeminormedAddCommGroup (E n)] [∀ n, Module 𝕜 (E n)]
  (α : ∀ n, E n →ₗᵢ[𝕜] E (n + 1))

/-- The composite transition isometry along a sequential system, from stage `m` to stage `n`. -/
def seqComp {m n : ℕ} (h : m ≤ n) : E m →ₗᵢ[𝕜] E n :=
  Nat.leRecOn (motive := fun k ↦ E m →ₗᵢ[𝕜] E k) h
    (fun {k} g ↦ (α k).comp g) (LinearIsometry.id : E m →ₗᵢ[𝕜] E m)

@[simp]
theorem seqComp_self {n : ℕ} (h : n ≤ n) : seqComp α h = LinearIsometry.id := by
  exact Nat.leRecOn_self (motive := fun k ↦ E n →ₗᵢ[𝕜] E k)
    (next := fun {k} g ↦ (α k).comp g) (LinearIsometry.id : E n →ₗᵢ[𝕜] E n)

/-- Append one more step to a composite transition. -/
theorem seqComp_succ {m n : ℕ} (h : m ≤ n) (h' : m ≤ n + 1) :
    seqComp α h' = (α n).comp (seqComp α h) := by
  exact Nat.leRecOn_succ (motive := fun k ↦ E m →ₗᵢ[𝕜] E k) h
    (next := fun {k} g ↦ (α k).comp g) (LinearIsometry.id : E m →ₗᵢ[𝕜] E m)

@[simp]
theorem seqComp_le_succ (n : ℕ) : seqComp α (Nat.le_succ n) = α n := by
  rw [seqComp_succ α le_rfl, seqComp_self, LinearIsometry.comp_id]

/-- Transition isometries compose along an increasing triple of stages. -/
@[simp]
theorem seqComp_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (seqComp α hjk).comp (seqComp α hij) = seqComp α (hij.trans hjk) := by
  induction k, hjk using Nat.le_induction with
  | base => rw [seqComp_self, LinearIsometry.id_comp]
  | succ k hjk ih =>
    rw [seqComp_succ α hjk, seqComp_succ α (hij.trans hjk),
      LinearIsometry.comp_assoc, ih]

instance directedSystem_seqComp : DirectedSystem E (fun _ _ h ↦ ⇑(seqComp α h)) where
  map_self _ x := by simp
  map_map _ _ _ hij hjk x := DFunLike.congr_fun (seqComp_comp α hij hjk) x

end LinearIsometry
