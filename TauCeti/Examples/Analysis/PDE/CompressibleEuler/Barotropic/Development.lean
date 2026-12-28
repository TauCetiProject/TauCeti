/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Barotropic.Development
import TauCeti.Examples.Analysis.PDE.CompressibleEuler.Development

/-!
# Checks for developments of barotropic data

* For constant barotropic data of sound speed `c₀` and velocity `v₀` on the ball `B(x₀, R)`, the
  constant solution on `{t ≥ t₀, |x - x₀ - (t - t₀) v₀| < R - c₀ (t - t₀)}` is a development.
* For constant barotropic data of sound speed `c₀` at rest, in space dimension `n ≥ 1`, the constant
  solution on `{t ≥ 0, |x| < 1 + β t}` is not a development when `β > -c₀`.
* In one space dimension, for the pressure law `p = ρ² / 2`, the expanding flow `ρ = (1 + t)⁻¹`,
  `v = x / (1 + t)` on `{t ≥ 0, |x| < 2 √(1 + t) - (1 + t)}` is a development of its data on
  `(-1, 1)`.
* A full field whose entropy is not constant on `D` is not a development of data of constant
  entropy, even if its density and velocity form a barotropic development.
-/

public section

open Set Metric

namespace TauCeti.CompressibleEuler.Examples

variable {n : ℕ} {e : BarotropicEquationOfState}

/-- **Constant barotropic data on a ball.** For constant data `(ρ₀, v₀)` of sound speed `c₀` on the
ball `B(x₀, R)` at the time `t₀`, the constant solution on
`{t ≥ t₀, |x - x₀ - (t - t₀) v₀| < R - c₀ (t - t₀)}` is a development. -/
theorem isDevelopment_barotropic_const_ball {ρ : ℝ} (hρ : ρ ∈ e.domain)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (t₀ R : ℝ) :
    e.IsDevelopment t₀ ⊥ (ball x₀ R) (fun _ ↦ (ρ, v₀))
      {q | t₀ ≤ q.1 ∧ ‖q.2 - x₀ - (q.1 - t₀) • v₀‖ < R - e.soundSpeed ρ * (q.1 - t₀)}
      (fun _ ↦ (ρ, v₀)) :=
  (BarotropicEquationOfState.isDevelopment_toEquationOfState_iff 0).1 <| by
    simpa using isDevelopment_const_ball (e := e.toEquationOfState) (s := 0) (by simpa using hρ)
      v₀ x₀ t₀ R

/-- For constant barotropic data `(ρ₀, 0)` of sound speed `c₀`, in space dimension `n ≥ 1`, the
constant solution on `{t ≥ 0, |x| < 1 + β t}` is not a development when `β > -c₀`. For `c₀ = 1` this
excludes `{|x| < 1 + t}` and `{|x| < 1 - t / 2}`. -/
theorem not_isDevelopment_barotropic_const_norm_lt [NeZero n] {ρ β : ℝ}
    (hβ : -e.soundSpeed ρ < β) (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)) :
    ¬ e.IsDevelopment 0 Λ S Ubar {q | 0 ≤ q.1 ∧ ‖q.2‖ < 1 + β * q.1} (fun _ ↦ (ρ, 0)) := fun h ↦
  not_isDevelopment_const_norm_lt (e := e.toEquationOfState) (s := 0) (by simpa using hβ) Λ S _
    ((BarotropicEquationOfState.isDevelopment_toEquationOfState_iff 0).2 h)

/-- **The expanding flow as a barotropic development.** In one space dimension, for the pressure law
`p = ρ² / 2`, the expanding flow `ρ = (1 + t)⁻¹`, `v = x / (1 + t)` on
`{t ≥ 0, |x| < 2 √(1 + t) - (1 + t)}` is a development of the data `ρ = 1`, `v = x` on the interval
`|x| < 1`. -/
theorem isDevelopment_barotropic_expandingFlow :
    (BarotropicEquationOfState.polytropic (1 / 2) 2 one_half_pos two_pos).IsDevelopment 0 ⊥
      (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) (fun x ↦ (1, x))
      {q | 0 ≤ q.1 ∧ ‖q.2‖ < 2 * √(1 + q.1) - (1 + q.1)}
      (fun q ↦ (1 / (1 + q.1) ^ 1, (1 + q.1)⁻¹ • q.2)) :=
  (BarotropicEquationOfState.isDevelopment_toEquationOfState_iff 0).1
    (isDevelopment_expandingFlow 0)

/-- A full field with the density and velocity of a barotropic development, but with an entropy that
differs from `s₀` somewhere on the domain, is not a development of the data of entropy `s₀`. -/
theorem not_isDevelopment_of_entropy_ne {t₀ s₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
    {s : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q ∈ D)
    (hs : s q ≠ s₀) :
    ¬ e.toEquationOfState.IsDevelopment t₀ Λ S (fun x ↦ ((Ubar x).1, (Ubar x).2, s₀)) D
      (fun q ↦ ((U q).1, (U q).2, s q)) := fun h ↦
  hs (((BarotropicEquationOfState.isDevelopment_toEquationOfState_iff_and
    (Ubar := fun x ↦ ((Ubar x).1, (Ubar x).2, s₀)) (U := fun q ↦ ((U q).1, (U q).2, s q))
    fun _ _ ↦ rfl).1 h).2 q hq)

end TauCeti.CompressibleEuler.Examples
