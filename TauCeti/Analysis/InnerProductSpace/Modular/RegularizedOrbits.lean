/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Regularized orbits on the modular strip

`HasRegularizedStripExtension U P T` relates three orbits of a family of linear isometries.
For each `x`, a single bounded continuous function on `-1 ≤ im z ≤ 0`, holomorphic inside,
takes the values `U t (P x)`, `U t (T x)` and `U t (x - P x)` at `t`, `t - i/2` and `t - i`,
respectively. This condition implies strong continuity of `U` without a group law.

The strip condition adapts Bora Basa’s `OperatorAlgebras.VectorStates.Orbits`.
-/

namespace TauCeti.Modular

/-- For every `x`, the orbit `t ↦ U t (P x)` extends to a bounded continuous function `F`
on `-1 ≤ im z ≤ 0`, holomorphic in the interior, with `F (t - i/2) = U t (T x)` on the
midline and `F (t - i) = U t (x - P x)` on the lower boundary. -/
public structure HasRegularizedStripExtension {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (P T : H →L[ℂ] H) : Prop where
  /-- A single extension realizes the orbits of `P x`, `T x` and `x - P x` at all real times. -/
  exists_extension : ∀ x, ∃ F : ℂ → H,
    ContinuousOn F {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0} ∧
    Bornology.IsBounded (F '' {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0}) ∧
    DifferentiableOn ℂ F {z : ℂ | -1 < z.im ∧ z.im < 0} ∧
    (∀ t : ℝ, F t = U t (P x)) ∧
    (∀ t : ℝ, F ((t : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I) = U t (T x)) ∧
    (∀ t : ℝ, F ((t : ℂ) - ((1 : ℝ) : ℂ) * Complex.I) = U t (x - P x))

/-- The family `U` is strongly continuous, so `t ↦ U t x` is continuous for every `x`.
No group law is assumed. -/
public theorem HasRegularizedStripExtension.continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : ℝ → E ≃ₗᵢ[ℂ] E} {P T : E →L[ℂ] E} (hw : HasRegularizedStripExtension U P T) (x : E) :
    Continuous (fun t => U t x) := by
  obtain ⟨F, c, _, _, top, _, bot⟩ := hw.exists_extension x
  have c₁ : Continuous (fun t : ℝ => F t) :=
    c.comp_continuous Complex.continuous_ofReal (fun t => by simp)
  have c₂ : Continuous (fun t : ℝ => F ((t : ℂ) - ((1 : ℝ) : ℂ) * Complex.I)) :=
    c.comp_continuous (by fun_prop) (fun t => by simp)
  -- The two boundary values sum to U t x.
  have c : Continuous (fun t : ℝ => F ((t : ℂ) - ((1 : ℝ) : ℂ) * Complex.I) + F t) :=
    c₂.add c₁
  simpa only [top, bot, map_sub, sub_add_cancel] using c

end TauCeti.Modular
