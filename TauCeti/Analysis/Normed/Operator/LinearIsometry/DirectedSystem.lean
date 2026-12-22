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

namespace TauCeti

variable {𝕜 : Type*} [Semiring 𝕜] {E : ℕ → Type*}
  [∀ n, SeminormedAddCommGroup (E n)] [∀ n, Module 𝕜 (E n)]
  (α : ∀ n, E n →ₗᵢ[𝕜] E (n + 1))

/-- The composite transition isometry along a sequential system, from stage `m` to stage `n`. -/
def seqTransIsometry {m n : ℕ} (h : m ≤ n) : E m →ₗᵢ[𝕜] E n :=
  Nat.leRecOn (motive := fun k ↦ E m →ₗᵢ[𝕜] E k) h
    (fun {k} g ↦ (α k).comp g) (LinearIsometry.id : E m →ₗᵢ[𝕜] E m)

@[simp]
theorem seqTransIsometry_self {n : ℕ} (h : n ≤ n) : seqTransIsometry α h = LinearIsometry.id := by
  exact Nat.leRecOn_self (motive := fun k ↦ E n →ₗᵢ[𝕜] E k)
    (next := fun {k} g ↦ (α k).comp g) (LinearIsometry.id : E n →ₗᵢ[𝕜] E n)

/-- Append one more step to a composite transition. -/
theorem seqTransIsometry_succ {m n : ℕ} (h : m ≤ n) (h' : m ≤ n + 1) :
    seqTransIsometry α h' = (α n).comp (seqTransIsometry α h) := by
  exact Nat.leRecOn_succ (motive := fun k ↦ E m →ₗᵢ[𝕜] E k) h
    (next := fun {k} g ↦ (α k).comp g) (LinearIsometry.id : E m →ₗᵢ[𝕜] E m)

/-- Applying a transition ending at a successor appends the final step. -/
theorem seqTransIsometry_succ_apply {m n : ℕ} (h : m ≤ n) (h' : m ≤ n + 1) (x : E m) :
    seqTransIsometry α h' x = α n (seqTransIsometry α h x) :=
  DFunLike.congr_fun (seqTransIsometry_succ α h h') x

@[simp]
theorem seqTransIsometry_le_succ (n : ℕ) : seqTransIsometry α (Nat.le_succ n) = α n := by
  rw [seqTransIsometry_succ α le_rfl, seqTransIsometry_self, LinearIsometry.comp_id]

/-- Transition isometries compose along an increasing triple of stages. -/
@[simp]
theorem seqTransIsometry_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (seqTransIsometry α hjk).comp (seqTransIsometry α hij) =
      seqTransIsometry α (hij.trans hjk) := by
  induction k, hjk using Nat.le_induction with
  | base => rw [seqTransIsometry_self, LinearIsometry.id_comp]
  | succ k hjk ih =>
    rw [seqTransIsometry_succ α hjk, seqTransIsometry_succ α (hij.trans hjk),
      LinearIsometry.comp_assoc, ih]

/-- Composite transitions act by successive application. -/
@[simp]
theorem seqTransIsometry_comp_apply {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : E i) :
    seqTransIsometry α hjk (seqTransIsometry α hij x) = seqTransIsometry α (hij.trans hjk) x :=
  DFunLike.congr_fun (seqTransIsometry_comp α hij hjk) x

/-- Sequential transition isometries form a directed system. -/
instance directedSystem_seqTransIsometry :
    DirectedSystem E (fun _ _ h ↦ ⇑(seqTransIsometry α h)) where
  map_self _ x := by simp
  map_map _ _ _ hij hjk x := DFunLike.congr_fun (seqTransIsometry_comp α hij hjk) x

/-- A family of isometries compatible with each step is compatible with every transition. -/
theorem comp_seqTransIsometry_of_comp_eq {F : Type*} [SeminormedAddCommGroup F] [Module 𝕜 F]
    {g : ∀ n, E n →ₗᵢ[𝕜] F} (hg : ∀ n, (g (n + 1)).comp (α n) = g n)
    {m n : ℕ} (h : m ≤ n) : (g n).comp (seqTransIsometry α h) = g m := by
  induction n, h using Nat.le_induction with
  | base => rw [seqTransIsometry_self, LinearIsometry.comp_id]
  | succ n h ih =>
    rw [seqTransIsometry_succ α h, ← LinearIsometry.comp_assoc, hg, ih]

/-- Elementwise compatibility of a step-compatible family along composite transitions. -/
theorem comp_seqTransIsometry_apply_of_comp_eq {F : Type*}
    [SeminormedAddCommGroup F] [Module 𝕜 F] {g : ∀ n, E n →ₗᵢ[𝕜] F}
    (hg : ∀ n, (g (n + 1)).comp (α n) = g n) {m n : ℕ} (h : m ≤ n) (x : E m) :
    g n (seqTransIsometry α h x) = g m x :=
  DFunLike.congr_fun (comp_seqTransIsometry_of_comp_eq α hg h) x

/-- A family of vectors carried to the next vector by each step is preserved by transitions. -/
theorem seqTransIsometry_apply_eq {x : ∀ n, E n} (hx : ∀ n, α n (x n) = x (n + 1))
    {m n : ℕ} (h : m ≤ n) : seqTransIsometry α h (x m) = x n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih => rw [seqTransIsometry_succ_apply α h, ih, hx]

end TauCeti
