/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.LinearAlgebra.FiniteDimensional.Kernel
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Restriction bounds for the range of an idempotent matrix

On a finite set of coordinates, exact sampling of squares gives an upper bound on the
trace, while interpolation of point indicators gives a lower bound. For sums of primitive
idempotents these are the dimension arguments in the Fisher and absolute bounds for
association schemes (Martin–Tanaka, *Commutative association schemes*, Theorem 5.4).
-/

public section

open Finset LinearMap

namespace Submodule

variable {X K : Type*} [Ring K] [StrongRankCondition K] (V : Submodule K (X → K)) {Y : Finset X}

/-- A function space determined by its values on a finite set has dimension at most the
size of that set. -/
theorem finrank_le_card_of_forall_eq_zero
    (h : ∀ f ∈ V, (∀ x ∈ Y, f x = 0) → f = 0) : Module.finrank K V ≤ #Y := by
  by_contra! hlt
  obtain ⟨v, hv, h₀⟩ := TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank
    (fun x : Y ↦ (LinearMap.proj (R := K) x.val).comp V.subtype) (by simpa using hlt)
  exact hv (Subtype.ext (h v v.property fun x hx ↦ h₀ ⟨x, hx⟩))

open Classical in
/-- If each point indicator on a finite set extends to a member of a finitely generated
function space, its dimension is at least the size of that set. -/
theorem card_le_finrank_of_interpolation [Module.Finite K V]
    (h : ∀ y ∈ Y, ∃ f ∈ V, ∀ x ∈ Y, f x = if x = y then 1 else 0) :
    #Y ≤ Module.finrank K V := by
  classical
  choose f hf he using fun y : Y ↦ h y y.property
  let v : Y → V := fun y ↦ ⟨f y, hf y⟩
  have hi : LinearIndependent K v := by
    refine .of_pairwise_dual_eq_zero_one v (fun y ↦ (LinearMap.proj (R := K) y.val).comp
      V.subtype) ?_ ?_
    · intro x y hxy
      exact (he y x x.property).trans (ite_eq_right (fun e ↦ hxy (Subtype.ext e)))
    · intro y
      exact (he y y y.property).trans (ite_eq_left rfl)
  simpa only [Fintype.card_coe] using hi.fintype_card_le_finrank

end Submodule

namespace Matrix.IsIdempotentElem

variable {X K : Type*} [Fintype X] [CommRing K] {P : Matrix X X K} {Y : Finset X}

/-- If summing squares on `Y` recovers the full sum of squares up to a fixed factor on the
range of an idempotent matrix, its trace is at most the size of `Y`. -/
theorem trace_le_card_of_sum_sq [LinearOrder K] [IsStrictOrderedRing K]
    (hP : IsIdempotentElem P) {c : K}
    (h : ∀ f ∈ range P.mulVecLin, ∑ x, f x ^ 2 = c * ∑ x ∈ Y, f x ^ 2) :
    P.trace ≤ (#Y : K) := by
  rw [trace_eq_finrank_range hP]
  apply Nat.cast_le.mpr
  refine Submodule.finrank_le_card_of_forall_eq_zero _ fun f hf hz ↦ ?_
  have hs := h f hf
  rw [sum_eq_zero (s := Y) (fun x hx ↦ by rw [hz x hx, zero_pow (by decide : 2 ≠ 0)]),
    mul_zero] at hs
  exact funext fun x ↦ (sum_sq_eq_zero_iff _ _).mp hs x (mem_univ x)

open Classical in
/-- If each point indicator on `Y` extends to a vector in the range of an idempotent
matrix, its trace is at least the size of `Y`. -/
theorem card_le_trace_of_interpolation [PartialOrder K] [IsOrderedRing K] [IsDomain K]
    (hP : IsIdempotentElem P)
    (h : ∀ y ∈ Y, ∃ f ∈ range P.mulVecLin, ∀ x ∈ Y, f x = if x = y then 1 else 0) :
    (#Y : K) ≤ P.trace := by
  rw [trace_eq_finrank_range hP]
  exact Nat.cast_le.mpr (Submodule.card_le_finrank_of_interpolation _ h)

end Matrix.IsIdempotentElem
