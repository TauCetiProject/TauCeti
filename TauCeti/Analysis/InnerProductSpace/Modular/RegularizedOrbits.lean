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

For each vector, this condition records a bounded continuous extension from the real line
to the strip of depth one, holomorphic inside, with prescribed values at depths one half
and one. The two boundary values already imply strong continuity of the family.

The strip condition adapts Bora Basa’s `OperatorAlgebras.VectorStates.Orbits`.
-/

namespace TauCeti.Modular

/-- The family `U` admits a bounded analytic strip extension on the range of `P`, with values on
the two boundary lines and the midline. -/
public structure RegularizedOrbits {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (P T : H →L[ℂ] H) : Prop where
  /-- The extension at each vector, with its boundary and midline evaluations. -/
  exists_extension : ∀ x, ∃ F : ℂ → H,
    ContinuousOn F {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0} ∧
    Bornology.IsBounded (F '' {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0}) ∧
    DifferentiableOn ℂ F {z : ℂ | -1 < z.im ∧ z.im < 0} ∧
    (∀ t : ℝ, F t = U t (P x)) ∧
    (∀ t : ℝ, F ((t : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I) = U t (T x)) ∧
    (∀ t : ℝ, F ((t : ℂ) - ((1 : ℝ) : ℂ) * Complex.I) = U t (x - P x))

/-- The sum of the two boundary values gives continuity of every orbit. -/
public theorem RegularizedOrbits.continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : ℝ → E ≃ₗᵢ[ℂ] E} {P T : E →L[ℂ] E} (hw : RegularizedOrbits U P T) (x : E) :
    Continuous (fun t => U t x) := by
  obtain ⟨F, c, _, _, top, _, bot⟩ := hw.exists_extension x
  have c₁ : Continuous (fun t : ℝ => F t) :=
    c.comp_continuous Complex.continuous_ofReal (fun t => by simp)
  have c₂ : Continuous (fun t : ℝ => F ((t : ℂ) - ((1 : ℝ) : ℂ) * Complex.I)) :=
    c.comp_continuous (by fun_prop) (fun t => by simp)
  have c : Continuous (fun t : ℝ => F ((t : ℂ) - ((1 : ℝ) : ℂ) * Complex.I) + F t) :=
    c₂.add c₁
  simpa only [top, bot, map_sub, sub_add_cancel] using c

end TauCeti.Modular
