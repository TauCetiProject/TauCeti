/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Bounded finitely supported sequences

This file identifies finitely supported sequences on `ℕ` that vanish above a
fixed bound with functions on the corresponding finite interval.
-/

public noncomputable section

/-- The order-preserving identification of naturals at most `N` with `Fin (N + 1)`. -/
def Nat.IicEquivFin (N : ℕ) : {n : ℕ | n ≤ N} ≃ Fin (N + 1) where
  toFun n := ⟨n, Nat.lt_succ_of_le n.property⟩
  invFun i := ⟨i, Nat.le_of_lt_succ i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem Nat.IicEquivFin_apply (N : ℕ) (n : {n : ℕ | n ≤ N}) :
    Nat.IicEquivFin N n = ⟨n, Nat.lt_succ_of_le n.property⟩ := by
  simp [Nat.IicEquivFin]

@[simp]
theorem Nat.IicEquivFin_symm_apply (N : ℕ) (i : Fin (N + 1)) :
    (Nat.IicEquivFin N).symm i = ⟨i, Nat.le_of_lt_succ i.isLt⟩ := by
  simp [Nat.IicEquivFin]

namespace Finsupp

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Coefficient sequences supported in degrees at most `N`. -/
abbrev boundedSubmodule (R : Type*) [Semiring R] (N : ℕ) (V : Type*)
    [AddCommMonoid V] [Module R V] : Submodule R (ℕ →₀ V) :=
  Finsupp.supported V R {n | n ≤ N}

/-- Canonical coefficient evaluation on a bounded finitely supported sequence. -/
def boundedLinearEquiv (N : ℕ) :
    boundedSubmodule R N V ≃ₗ[R] (Fin (N + 1) → V) :=
  Finsupp.supportedEquivFinsupp {n : ℕ | n ≤ N} ≪≫ₗ
    Finsupp.linearEquivFunOnFinite R V {n : ℕ | n ≤ N} ≪≫ₗ
      LinearEquiv.piCongrLeft R (fun _ : Fin (N + 1) ↦ V) (Nat.IicEquivFin N)

@[simp]
theorem boundedLinearEquiv_apply (N : ℕ) (p : boundedSubmodule R N V)
    (i : Fin (N + 1)) : boundedLinearEquiv N p i = p.val i := by
  -- Expose the supported-Finsupp component of the composed equivalence at this index.
  change (Finsupp.supportedEquivFinsupp {n : ℕ | n ≤ N} p)
      ⟨i, Nat.le_of_lt_succ i.isLt⟩ = p.val i
  rfl

@[simp]
theorem boundedLinearEquiv_symm_apply_of_le (N n : ℕ) (h : n ≤ N)
    (a : Fin (N + 1) → V) :
    ((boundedLinearEquiv (R := R) (V := V) N).symm a : ℕ →₀ V) n =
      a ⟨n, Nat.lt_succ_of_le h⟩ := by
  have hread := congrFun ((boundedLinearEquiv (R := R) (V := V) N).apply_symm_apply a)
    ⟨n, Nat.lt_succ_of_le h⟩
  simpa only [boundedLinearEquiv_apply] using hread

@[simp]
theorem boundedLinearEquiv_symm_apply_of_lt (N n : ℕ) (h : N < n)
    (a : Fin (N + 1) → V) :
    ((boundedLinearEquiv (R := R) (V := V) N).symm a : ℕ →₀ V) n = 0 := by
  exact (Finsupp.mem_supported' R _).1
    ((boundedLinearEquiv (R := R) (V := V) N).symm a).property n (by simpa)

theorem mem_boundedSubmodule_iff (N : ℕ) (p : ℕ →₀ V) :
    p ∈ boundedSubmodule R N V ↔ ∀ n, N < n → p n = 0 := by
  simpa [boundedSubmodule, not_le] using
    (Finsupp.mem_supported' (R := R) (s := {n : ℕ | n ≤ N}) p)

/-- Every finitely supported sequence on `ℕ` vanishes above some bound. -/
theorem exists_bound {W : Type*} [Zero W] (p : ℕ →₀ W) :
    ∃ N : ℕ, ∀ n, N < n → p n = 0 := by
  classical
  refine ⟨p.support.sup id, fun n hn ↦ ?_⟩
  have hnot : n ∉ p.support := by
    intro hmem
    have hle : n ≤ p.support.sup id := Finset.le_sup (f := id) hmem
    omega
  simpa only [Finsupp.mem_support_iff, not_not] using hnot

end Finsupp
