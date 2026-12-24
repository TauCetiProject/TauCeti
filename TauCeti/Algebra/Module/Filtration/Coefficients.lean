/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Data.Nat.Basic

/-!
# Coefficients on a decreasing filtration

When `F 0 = ⊤` and the kernel of `C i` on `F i` is `F (i + 1)`, the first `n` coefficients
detect membership in `F n`. A coefficient vanishing on the next step can be prescribed independently
of earlier coefficients if its restriction to its own step is surjective.
-/

public section

namespace TauCeti

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {N : ℕ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {F : ℕ → Submodule R M} (hF : Antitone F) (C : ∀ i, M →ₗ[R] N i)
variable (hk : ∀ i, ∀ x ∈ F i, C i x = 0 ↔ x ∈ F (i + 1))

include hF hk in
/-- The first `n` coefficients detect membership in filtration step `n`. -/
theorem mem_iff_coefficients_eq_zero (h0 : F 0 = ⊤) (x : M) (n : ℕ) :
    x ∈ F n ↔ ∀ i < n, C i x = 0 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Nat.forall_lt_succ_right, ← ih]
    exact ⟨fun h ↦ ⟨hF (Nat.le_succ n) h, (hk n x (hF (Nat.le_succ n) h)).mpr h⟩,
      fun h ↦ (hk n x h.1).mp h.2⟩

include hF hk in
/-- Exactness on each step implies that a coefficient factors through the next quotient. -/
theorem succ_le_ker_of_forall_eq_zero_iff (i : ℕ) : F (i + 1) ≤ LinearMap.ker (C i) :=
  fun y hy ↦ (hk i y (hF (Nat.le_succ i) hy)).mpr hy

variable (hv : ∀ i, F (i + 1) ≤ LinearMap.ker (C i))

include hF hv in
/-- Every finite list of coefficients admits a simultaneous representative. -/
theorem exists_coefficients_eq (hs : ∀ i, ∀ z, ∃ x ∈ F i, C i x = z)
    (z : ∀ i, N i) (n : ℕ) :
    ∃ x, ∀ i < n, C i x = z i := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy, he⟩ := hs n (z n - C n x)
    refine ⟨x + y, ?_⟩
    rw [Nat.forall_lt_succ_right]
    refine ⟨fun i hi ↦ ?_, by rw [map_add, he, add_sub_cancel]⟩
    have h : C i y = 0 := hv i (hF hi hy)
    rw [map_add, hx i hi, h, add_zero]

end TauCeti
