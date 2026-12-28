/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.EulerDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Analytic.Constructions

/-!
# Shifted Euler differentiation

The canonical shifted Euler operator and its iterates depend only on the germ of their argument.
These declarations are extracted from `TauCeti.Analysis.SpecialFunctions.Eulerian`.
-/

public noncomputable section

open Filter Topology

namespace TauCeti

/-- Shifted Euler differential operator `f ↦ (w ↦ w * deriv f w + c * f w)`. -/
noncomputable def shiftedEulerOp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (c : 𝕜) (f : 𝕜 → 𝕜) (w : 𝕜) : 𝕜 :=
  w * deriv f w + c * f w

/-- Pointwise evaluation of `shiftedEulerOp`. -/
@[simp]
theorem shiftedEulerOp_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (c : 𝕜) (f : 𝕜 → 𝕜) (w : 𝕜) :
    shiftedEulerOp c f w = w * deriv f w + c * f w := by rfl

/-- The zero-shift Euler operator is the ordinary Euler derivative. -/
@[simp]
theorem shiftedEulerOp_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] :
    shiftedEulerOp (0 : 𝕜) = eulerDeriv := by
  funext f z
  simp only [shiftedEulerOp_apply, eulerDeriv_apply, zero_mul, add_zero, smul_eq_mul]

/-- Iterates of `shiftedEulerOp c` depend only on the germ of their argument: if `f` and `g` agree
near `z`, so do `(shiftedEulerOp c)^[k] f` and `(shiftedEulerOp c)^[k] g`. -/
theorem _root_.Filter.EventuallyEq.iterate_shiftedEulerOp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f g : 𝕜 → 𝕜} {z : 𝕜}
    (h : f =ᶠ[𝓝 z] g) (c : 𝕜) (k : ℕ) :
    (shiftedEulerOp c)^[k] f =ᶠ[𝓝 z] (shiftedEulerOp c)^[k] g := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    filter_upwards [ih.eventuallyEq_nhds] with w hw
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', shiftedEulerOp_apply,
      shiftedEulerOp_apply, hw.deriv_eq, hw.eq_of_nhds]

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` depends only on the germ of the function. -/
theorem _root_.Filter.EventuallyEq.foldr_shiftedEulerOp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f g : 𝕜 → 𝕜} {z : 𝕜}
    (h : f =ᶠ[𝓝 z] g) (l : List 𝕜) :
    l.foldr TauCeti.shiftedEulerOp f =ᶠ[𝓝 z] l.foldr TauCeti.shiftedEulerOp g := by
  induction l with
  | nil => exact h
  | cons s l ih =>
    simpa only [List.foldr_cons, Function.iterate_one] using
      ih.iterate_shiftedEulerOp s 1

/-- The operator `ϑ + s` commutes with multiplication by constants. -/
theorem shiftedEulerOp_const_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] (s k : 𝕜) (f : 𝕜 → 𝕜) :
    TauCeti.shiftedEulerOp s (fun z => k * f z) = fun z => k * TauCeti.shiftedEulerOp s f z := by
  funext z
  simp only [TauCeti.shiftedEulerOp_apply, deriv_const_mul_field]
  ring

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` commutes with multiplication by constants. -/
theorem foldr_shiftedEulerOp_const_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (k : 𝕜) (f : 𝕜 → 𝕜) (l : List 𝕜) :
    l.foldr TauCeti.shiftedEulerOp (fun z => k * f z) =
      fun z => k * l.foldr TauCeti.shiftedEulerOp f z := by
  exact List.foldr_hom (fun g : 𝕜 → 𝕜 => fun z => k * g z)
    (g₁ := TauCeti.shiftedEulerOp) (g₂ := TauCeti.shiftedEulerOp)
    (fun s => shiftedEulerOp_const_mul s k)

/-- The operator `ϑ + s` preserves analyticity on a set. -/
theorem _root_.AnalyticOnNhd.shiftedEulerOp
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {f : 𝕜 → 𝕜} {U : Set 𝕜} (hf : AnalyticOnNhd 𝕜 f U)
    (s : 𝕜) : AnalyticOnNhd 𝕜 (TauCeti.shiftedEulerOp s f) U := by
  rw [funext (TauCeti.shiftedEulerOp_apply s f)]
  exact (analyticOnNhd_id.mul hf.deriv).add (analyticOnNhd_const.mul hf)

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` preserves analyticity on a set. -/
theorem _root_.AnalyticOnNhd.foldr_shiftedEulerOp
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {f : 𝕜 → 𝕜} {U : Set 𝕜} (hf : AnalyticOnNhd 𝕜 f U)
    (l : List 𝕜) : AnalyticOnNhd 𝕜 (l.foldr TauCeti.shiftedEulerOp f) U := by
  induction l with
  | nil => exact hf
  | cons s l ih => exact ih.shiftedEulerOp s


end TauCeti
