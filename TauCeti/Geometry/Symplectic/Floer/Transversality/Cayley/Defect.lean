/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
import TauCeti.Geometry.Symplectic.Floer.Linearization.ZeroLeft

/-!
# The Cayley defect of a solution of the Floer equation

Let `u` be a map of the cylinder, `J_t` a family of almost complex structures and `H_t` a
Hamiltonian. The **Cayley defect** of `u` is the vector field
`∂_s u - J (∂_t u - X_H(u))` along `u`. In Cayley coordinates `C` at `J`, the Floer equation of the
structure `J'` with `(1 + C) J' = (1 - C) J` is `(1 + C) ∂_s u + (1 - C) J (∂_t u - X_H(u)) = 0`, so
the defect is the coefficient of a change of `C`.

## Main definitions

* `TauCeti.SymplecticForm.cayleyDefect`: the Cayley defect.

## Main results

* `TauCeti.SymplecticForm.cayleyDefect_ne_zero_of_floerOperator_eq_zero`: the Cayley defect of a
  solution of the Floer equation of a tame `J'` does not vanish where `∂_s u` does not.
* `TauCeti.SymplecticForm.continuous_cayleyDefect`: the Cayley defect of a `C¹` map is continuous.
-/

public noncomputable section

open Function

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **Cayley defect** `∂_s u - J (∂_t u - X_H(u))` at `z = (s, t)` of a map `u` of the plane,
for the family `J` of almost complex structures and the Hamiltonian `H`. It is the coefficient of
`C` in `(1 + C) ∂_s u + (1 - C) J (∂_t u - X_H(u))`. -/
def cayleyDefect (ω : SymplecticForm V) (J : ℝ → V → AlmostComplexStructure V) (H : ℝ → V → ℝ)
    (u : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  fderiv ℝ u z (1, 0) -
    J z.2 (u z) (fderiv ℝ u z (0, 1) - ω.hamiltonianVectorField (H z.2) (u z))

/-- The definition of the Cayley defect. -/
theorem cayleyDefect_def (ω : SymplecticForm V) (J : ℝ → V → AlmostComplexStructure V)
    (H : ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.cayleyDefect J H u z = fderiv ℝ u z (1, 0) -
      J z.2 (u z) (fderiv ℝ u z (0, 1) - ω.hamiltonianVectorField (H z.2) (u z)) := (rfl)

variable {ω : SymplecticForm V} {J J' : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ}
  {u : ℝ × ℝ → V} {z : ℝ × ℝ}

/-- **The Cayley defect does not vanish where `∂_s u` does not.** If `u` solves the Floer equation
of `J'` at `z` and `ω` tames both `J` and `J'`, then `∂_s u - J (∂_t u - X_H(u))` vanishes only
where `∂_s u` does: it is `-(J + J') (∂_t u - X_H(u))`. -/
theorem cayleyDefect_ne_zero_of_floerOperator_eq_zero (hJ : ω.Tames (J z.2 (u z)))
    (hJ' : ω.Tames (J' z.2 (u z)))
    (hF : ω.floerOperator (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u z = 0) (hz : fderiv ℝ u z (1, 0) ≠ 0) :
    ω.cayleyDefect J H u z ≠ 0 := by
  rw [cayleyDefect_def]
  set τ := fderiv ℝ u z (0, 1) - ω.hamiltonianVectorField (H z.2) (u z)
  have hF' : fderiv ℝ u z (1, 0) + J' z.2 (u z) τ = 0 := by
    simpa only [floerOperator_zero_left, LinearMap.coe_toContinuousLinearMap'] using hF
  have hs := eq_neg_of_add_eq_zero_left hF'
  intro h
  have hτ : τ ≠ 0 := fun h0 ↦ hz (by rw [hs, h0, map_zero, neg_zero])
  have h' : J' z.2 (u z) τ = -J z.2 (u z) τ := by
    rw [hs, sub_eq_zero] at h
    rw [← h, neg_neg]
  have h₁ := hJ τ hτ
  have h₂ := hJ' τ hτ
  beta_reduce at h₁ h₂
  rw [h', map_neg] at h₂
  linarith

/-- The Cayley defect of a `C¹` map is continuous. -/
theorem continuous_cayleyDefect
    (hJ : Continuous fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ 1 (uncurry H)) (hu : ContDiff ℝ 1 u) :
    Continuous (ω.cayleyDefect J H u) := by
  have hg : Continuous fun z : ℝ × ℝ ↦ (z.2, u z) := continuous_snd.prodMk hu.continuous
  have hdu (e : ℝ × ℝ) : Continuous fun z ↦ fderiv ℝ u z e :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := (hdu (1, 0)).sub ((hJ.comp hg).clm_apply
    ((hdu (0, 1)).sub ((ω.continuous_uncurry_hamiltonianVectorField hH).comp hg)))
  refine h.congr fun z ↦ ?_
  simp only [cayleyDefect_def, Pi.sub_apply, Function.comp_apply, uncurry_apply_pair,
    LinearMap.coe_toContinuousLinearMap']

end TauCeti.SymplecticForm
