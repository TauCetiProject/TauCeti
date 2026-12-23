/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Restriction bounds for the range of an idempotent matrix

On a finite set of coordinates, exact sampling of squares gives an upper bound on the
trace, while interpolation of point indicators gives a lower bound. For sums of primitive
idempotents these are the dimension arguments in the Fisher and absolute bounds for
association schemes (Martin–Tanaka, *Commutative association schemes*, Theorem 5.4).
-/

public section

namespace Matrix.IsIdempotentElem

open Finset LinearMap

variable {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {P : Matrix X X K} {Y : Finset X}

/-- If summing squares on `Y` recovers the full sum of squares up to a fixed factor on the
range of an idempotent matrix, its trace is at most the size of `Y`. -/
theorem trace_le_card_of_sum_sq (hP : IsIdempotentElem P) {c : K}
    (h : ∀ f ∈ range P.mulVecLin, ∑ x, f x ^ 2 = c * ∑ x ∈ Y, f x ^ 2) :
    P.trace ≤ (#Y : K) := by
  let r : range P.mulVecLin →ₗ[K] (Y → K) :=
    LinearMap.pi fun x ↦ (LinearMap.proj x.val).comp (range P.mulVecLin).subtype
  have hr : Function.Injective r := by
    refine (injective_iff_map_eq_zero r).mpr fun f hf ↦ ?_
    have hz : ∑ x ∈ Y, f.val x ^ 2 = 0 := by
      refine sum_eq_zero fun x hx ↦ ?_
      have he : f.val x = 0 := congrFun hf ⟨x, hx⟩
      rw [he, zero_pow (by decide : 2 ≠ 0)]
    have hs := h f.val f.property
    rw [hz, mul_zero] at hs
    exact Subtype.ext (funext fun x ↦ (sum_sq_eq_zero_iff _ _).mp hs x (mem_univ x))
  have hd := LinearMap.finrank_le_finrank_of_injective hr
  rw [finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_coe] at hd
  rw [Matrix.IsIdempotentElem.trace_eq_rank hP]
  exact_mod_cast hd

open Classical in
/-- If each point indicator on `Y` extends to a vector in the range of an idempotent
matrix, its trace is at least the size of `Y`. -/
theorem card_le_trace_of_interpolation (hP : IsIdempotentElem P)
    (h : ∀ y ∈ Y, ∃ f ∈ range P.mulVecLin, ∀ x ∈ Y, f x = if x = y then 1 else 0) :
    (#Y : K) ≤ P.trace := by
  choose f hf he using fun y : Y ↦ h y y.property
  have hi : LinearIndependent K (fun y : Y ↦ (⟨f y, hf y⟩ : range P.mulVecLin)) := by
    refine Fintype.linearIndependent_iff.mpr fun a ha y ↦ ?_
    have hy := congrArg (fun v : range P.mulVecLin ↦ v.val y) ha
    simpa [Submodule.coe_sum, Finset.sum_apply, he _ _ y.property, Subtype.ext_iff.symm] using hy
  have hd := hi.fintype_card_le_finrank
  rw [Fintype.card_coe, finrank_range_mulVecLin] at hd
  rw [Matrix.IsIdempotentElem.trace_eq_rank hP]
  exact_mod_cast hd

end Matrix.IsIdempotentElem
