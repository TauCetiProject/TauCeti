/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!

# The de Sitter horizon and Friedmann equations from horizon entropy

Defines the flat/curved FLRW Friedmann equations (`FirstOrderFriedmann`, `SecondOrderFriedmann`),
the Hubble parameter `hubbleConstant`, the de Sitter scale factor `deSitterScaleFactor`, and the
Gibbons–Hawking horizon radius, area, and entropy. Reading the entropy-area relation backwards
fixes the cosmological constant `Λ = 3 π / (ℓ² S)`, which solves both Friedmann equations for
every `S > 0` and `ℓ ≠ 0`, with `H² = π c² / (ℓ² S)` strictly decreasing in `S`.

## Main results

* `TauCeti.Manifold.FirstOrderFriedmann`:
  `(a'(t) / a(t))² = (8πG/3) ρ(t) - k c² / a(t)² + Λ c² / 3`.
* `TauCeti.Manifold.SecondOrderFriedmann`:
  `a''(t) / a(t) = -(4πG/3) (ρ(t) + 3 p(t) / c²) + Λ c² / 3`.
* `TauCeti.Manifold.deSitterScaleFactor_firstOrderFriedmann`:
  de Sitter solves the 1st Friedmann equation.
* `TauCeti.Manifold.deSitterScaleFactor_secondOrderFriedmann`:
  de Sitter solves the 2nd Friedmann equation.
* `TauCeti.Manifold.entropyCosmologicalConstant_firstOrderFriedmann`:
  `Λ(S, ℓ)` solves the 1st Friedmann equation.
* `TauCeti.Manifold.entropyCosmologicalConstant_secondOrderFriedmann`:
  `Λ(S, ℓ)` solves the 2nd Friedmann equation.
* `TauCeti.Manifold.sq_hubbleConstant_entropyCosmologicalConstant`: `H² = π c² / (ℓ² S)`.
* `TauCeti.Manifold.entropyCosmologicalConstant_strictAntiOn`:
  `Λ(·, ℓ)` is strictly decreasing on `(0, ∞)`.

## References

* G. W. Gibbons and S. W. Hawking, *Cosmological event horizons, thermodynamics, and particle
  creation*, Phys. Rev. D 15 (1977), 2738–2751.
-/

@[expose] public section

namespace TauCeti.Manifold

open Real

/-! ## FLRW Friedmann equations and de Sitter scale factor -/

/-- First-order Friedmann equation at cosmic time `t`:
`(a'(t) / a(t))² = (8πG/3) ρ(t) - k c² / a(t)² + Λ c² / 3`. -/
def FirstOrderFriedmann (a ρ : ℝ → ℝ) (k Λ G c t : ℝ) : Prop :=
  (deriv a t / a t) ^ 2 =
    ((8 * Real.pi * G) / 3) * ρ t - k * c ^ 2 / (a t) ^ 2 + Λ * c ^ 2 / 3

/-- Second-order Friedmann equation at cosmic time `t`:
`a''(t) / a(t) = -(4πG/3) (ρ(t) + 3 p(t) / c²) + Λ c² / 3`. -/
def SecondOrderFriedmann (a ρ p : ℝ → ℝ) (Λ G c t : ℝ) : Prop :=
  deriv (deriv a) t / a t =
    -(4 * Real.pi * G / 3) * (ρ t + 3 * p t / c ^ 2) + Λ * c ^ 2 / 3

/-- Hubble parameter `H(t) = a'(t) / a(t)`. -/
noncomputable def hubbleConstant (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv a t / a t

/-- De Sitter scale factor `a(t) = a₀ exp(σ √(Λ/3) c t)` for `σ = ±1`. -/
noncomputable def deSitterScaleFactor (a₀ σ Λ c : ℝ) : ℝ → ℝ :=
  fun t => a₀ * Real.exp (σ * √(Λ / 3) * c * t)

lemma deriv_deSitterScaleFactor (a₀ σ Λ c : ℝ) :
    deriv (deSitterScaleFactor a₀ σ Λ c) =
      fun t => a₀ * (σ * √(Λ / 3) * c) * Real.exp (σ * √(Λ / 3) * c * t) := by
  funext t
  have h : HasDerivAt (fun y : ℝ => a₀ * Real.exp (σ * √(Λ / 3) * c * y))
      (a₀ * (σ * √(Λ / 3) * c) * Real.exp (σ * √(Λ / 3) * c * t)) t := by
    have h₁ := (((hasDerivAt_id t).const_mul (σ * √(Λ / 3) * c)).exp).const_mul a₀
    refine h₁.congr_deriv ?_
    simp only [id_eq]
    ring
  exact h.deriv

lemma deriv_deriv_deSitterScaleFactor (a₀ σ Λ c : ℝ) :
    deriv (deriv (deSitterScaleFactor a₀ σ Λ c)) =
      fun t => a₀ * (σ * √(Λ / 3) * c) * (σ * √(Λ / 3) * c) *
        Real.exp (σ * √(Λ / 3) * c * t) := by
  rw [deriv_deSitterScaleFactor]
  funext t
  have h : HasDerivAt
      (fun y : ℝ => a₀ * (σ * √(Λ / 3) * c) * Real.exp (σ * √(Λ / 3) * c * y))
      (a₀ * (σ * √(Λ / 3) * c) * (σ * √(Λ / 3) * c) *
        Real.exp (σ * √(Λ / 3) * c * t)) t := by
    have h₁ := (((hasDerivAt_id t).const_mul (σ * √(Λ / 3) * c)).exp).const_mul
      (a₀ * (σ * √(Λ / 3) * c))
    refine h₁.congr_deriv ?_
    simp only [id_eq]
    ring
  exact h.deriv

lemma sq_deSitterRate {σ Λ c : ℝ} (hΛ : 0 ≤ Λ) (hσ : σ = 1 ∨ σ = -1) :
    (σ * √(Λ / 3) * c) ^ 2 = Λ * c ^ 2 / 3 := by
  have hs : √(Λ / 3) ^ 2 = Λ / 3 := Real.sq_sqrt (by linarith)
  rcases hσ with rfl | rfl <;> linear_combination c ^ 2 * hs

/-- De Sitter scale factor solves the 1st Friedmann equation
with `ρ = 0`, `k = 0`, `Λ > 0`. -/
lemma deSitterScaleFactor_firstOrderFriedmann {a₀ σ Λ G c : ℝ} (hΛ : 0 < Λ)
    (ha₀ : a₀ ≠ 0) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    FirstOrderFriedmann (deSitterScaleFactor a₀ σ Λ c) (fun _ => 0) 0 Λ G c t := by
  unfold FirstOrderFriedmann
  rw [deriv_deSitterScaleFactor]
  simp only [deSitterScaleFactor]
  have he := Real.exp_ne_zero (σ * √(Λ / 3) * c * t)
  rw [show a₀ * (σ * √(Λ / 3) * c) * Real.exp (σ * √(Λ / 3) * c * t) /
      (a₀ * Real.exp (σ * √(Λ / 3) * c * t)) = σ * √(Λ / 3) * c by field_simp,
    sq_deSitterRate hΛ.le hσ]
  ring

/-- De Sitter scale factor solves the 2nd Friedmann equation
with `ρ = 0`, `p = 0`, `Λ > 0`. -/
lemma deSitterScaleFactor_secondOrderFriedmann {a₀ σ Λ G c : ℝ} (hΛ : 0 < Λ)
    (ha₀ : a₀ ≠ 0) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    SecondOrderFriedmann (deSitterScaleFactor a₀ σ Λ c) (fun _ => 0) (fun _ => 0) Λ G c t := by
  unfold SecondOrderFriedmann
  rw [deriv_deriv_deSitterScaleFactor]
  simp only [deSitterScaleFactor]
  have he := Real.exp_ne_zero (σ * √(Λ / 3) * c * t)
  rw [show a₀ * (σ * √(Λ / 3) * c) * (σ * √(Λ / 3) * c) *
      Real.exp (σ * √(Λ / 3) * c * t) / (a₀ * Real.exp (σ * √(Λ / 3) * c * t))
      = (σ * √(Λ / 3) * c) ^ 2 by field_simp,
    sq_deSitterRate hΛ.le hσ]
  ring

/-- Hubble parameter of the de Sitter solution equals `σ √(Λ/3) c`. -/
lemma hubbleConstant_deSitterScaleFactor {a₀ σ Λ c : ℝ} (ha₀ : a₀ ≠ 0) (t : ℝ) :
    hubbleConstant (deSitterScaleFactor a₀ σ Λ c) t = σ * √(Λ / 3) * c := by
  unfold hubbleConstant
  rw [deriv_deSitterScaleFactor]
  simp only [deSitterScaleFactor]
  have he := Real.exp_ne_zero (σ * √(Λ / 3) * c * t)
  field_simp

/-! ## De Sitter horizon, entropy, and Λ fixed by entropy -/

/-- Radius `√(3/Λ)` of the de Sitter cosmological horizon. -/
noncomputable def deSitterHorizonRadius (Λ : ℝ) : ℝ := √(3 / Λ)

/-- Area `4 π r²` of the de Sitter cosmological horizon. -/
noncomputable def deSitterHorizonArea (Λ : ℝ) : ℝ := 4 * Real.pi * deSitterHorizonRadius Λ ^ 2

lemma deSitterHorizonArea_eq {Λ : ℝ} (hΛ : 0 < Λ) : deSitterHorizonArea Λ = 12 * Real.pi / Λ := by
  rw [deSitterHorizonArea, deSitterHorizonRadius, Real.sq_sqrt (by positivity)]
  ring

/-- Horizon radius equals the Hubble radius `c / |H|` for the de Sitter solution. -/
lemma deSitterHorizonRadius_eq_div_abs_hubbleConstant {a₀ σ Λ c : ℝ} (hΛ : 0 < Λ) (hc : 0 < c)
    (ha₀ : a₀ ≠ 0) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    deSitterHorizonRadius Λ = c / |hubbleConstant (deSitterScaleFactor a₀ σ Λ c) t| := by
  have habs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs : 0 < √(Λ / 3) := Real.sqrt_pos.mpr (by positivity)
  rw [hubbleConstant_deSitterScaleFactor ha₀, abs_mul, abs_mul, habs, abs_of_pos hs,
    abs_of_pos hc, deSitterHorizonRadius, one_mul, div_mul_cancel_right₀ hc.ne',
    Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_div' _ hΛ.le, inv_div]

/-- Horizon entropy `A / (4 ℓ²)` in Boltzmann units for length scale `ℓ`. -/
noncomputable def deSitterEntropy (Λ ℓ : ℝ) : ℝ := deSitterHorizonArea Λ / (4 * ℓ ^ 2)

lemma deSitterEntropy_eq {Λ ℓ : ℝ} (hΛ : 0 < Λ) :
    deSitterEntropy Λ ℓ = 3 * Real.pi / (ℓ ^ 2 * Λ) := by
  rw [deSitterEntropy, deSitterHorizonArea_eq hΛ]
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  · field_simp
    ring

/-- Cosmological constant `3 π / (ℓ² S)` fixed by de Sitter horizon entropy `S`. -/
noncomputable def entropyCosmologicalConstant (S ℓ : ℝ) : ℝ := 3 * Real.pi / (ℓ ^ 2 * S)

lemma entropyCosmologicalConstant_pos {S ℓ : ℝ} (hS : 0 < S) (hℓ : ℓ ≠ 0) :
    0 < entropyCosmologicalConstant S ℓ := by
  unfold entropyCosmologicalConstant
  positivity

lemma deSitterEntropy_entropyCosmologicalConstant {S ℓ : ℝ} (hS : 0 < S) (hℓ : ℓ ≠ 0) :
    deSitterEntropy (entropyCosmologicalConstant S ℓ) ℓ = S := by
  rw [deSitterEntropy_eq (entropyCosmologicalConstant_pos hS hℓ), entropyCosmologicalConstant]
  field_simp

/-- De Sitter scale factor with `Λ = 3π / (ℓ² S)` solves the first-order Friedmann equation. -/
lemma entropyCosmologicalConstant_firstOrderFriedmann {a₀ σ S ℓ G c : ℝ} (hS : 0 < S)
    (hℓ : ℓ ≠ 0) (ha₀ : a₀ ≠ 0) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    FirstOrderFriedmann (deSitterScaleFactor a₀ σ (entropyCosmologicalConstant S ℓ) c)
      (fun _ => 0) 0 (entropyCosmologicalConstant S ℓ) G c t :=
  deSitterScaleFactor_firstOrderFriedmann (entropyCosmologicalConstant_pos hS hℓ) ha₀ hσ t

/-- De Sitter scale factor with `Λ = 3π / (ℓ² S)` solves the second-order Friedmann equation. -/
lemma entropyCosmologicalConstant_secondOrderFriedmann {a₀ σ S ℓ G c : ℝ} (hS : 0 < S)
    (hℓ : ℓ ≠ 0) (ha₀ : a₀ ≠ 0) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    SecondOrderFriedmann (deSitterScaleFactor a₀ σ (entropyCosmologicalConstant S ℓ) c)
      (fun _ => 0) (fun _ => 0) (entropyCosmologicalConstant S ℓ) G c t :=
  deSitterScaleFactor_secondOrderFriedmann (entropyCosmologicalConstant_pos hS hℓ) ha₀ hσ t

/-- Hubble parameter of the entropy-fixed de Sitter horizon obeys `H² = π c² / (ℓ² S)`. -/
lemma sq_hubbleConstant_entropyCosmologicalConstant {a₀ σ S ℓ c : ℝ} (hS : 0 < S)
    (hℓ : ℓ ≠ 0) (ha₀ : a₀ ≠ 0) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    hubbleConstant (deSitterScaleFactor a₀ σ (entropyCosmologicalConstant S ℓ) c) t ^ 2 =
      Real.pi * c ^ 2 / (ℓ ^ 2 * S) := by
  rw [hubbleConstant_deSitterScaleFactor ha₀,
    sq_deSitterRate (entropyCosmologicalConstant_pos hS hℓ).le hσ, entropyCosmologicalConstant]
  field_simp

/-- The entropy-fixed cosmological constant is strictly decreasing in `S` on `(0, ∞)`. -/
lemma entropyCosmologicalConstant_strictAntiOn {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    StrictAntiOn (fun S => entropyCosmologicalConstant S ℓ) (Set.Ioi 0) := by
  intro S₁ hS₁ S₂ _ h
  have hS₁ : (0 : ℝ) < S₁ := hS₁
  simp only [entropyCosmologicalConstant]
  gcongr

end TauCeti.Manifold
