/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Elasticity.Kolosov

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gauge freedom of the Kolosov potentials

For a plane displacement `u : ℂ → ℂ`, the stress `TauCeti.planeStress λ μ u` depends on the
symmetric part of the real derivative. Infinitesimal rotations and translations therefore
leave it unchanged (`TauCeti.planeStress_add_rigid`).

The gauge change `φ(z) ↦ φ(z) + iεz + a`, `ψ(z) ↦ ψ(z) + b` adds precisely such a rigid motion
to the Kolosov displacement (`TauCeti.kolosovDisplacement_gauge`). In particular:

* `TauCeti.planeStress_kolosov_gauge` gives equality of the two stress tensors.
* `TauCeti.kolosovDisplacement_gauge_eqOn_iff` characterizes equality of the displacements.
  Two distinct points of complex differentiability of `φ` suffice to determine the rigid motion.

## References

* N. I. Muskhelishvili, *Some Basic Problems of the Mathematical Theory of Elasticity*,
  Noordhoff, 1953, Chapter 5, §§ 32–33.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Topology

namespace TauCeti

/-- The isotropic stress `λ div(u) Id + μ (Du + Duᵀ)` of a plane displacement. -/
def planeStress (lam mu : ℝ) (u : ℂ → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![lam * planeDiv u z + 2 * mu * (fderiv ℝ u z 1).re,
     mu * ((fderiv ℝ u z 1).im + (fderiv ℝ u z I).re);
     mu * ((fderiv ℝ u z 1).im + (fderiv ℝ u z I).re),
     lam * planeDiv u z + 2 * mu * (fderiv ℝ u z I).im]

/-- The Cartesian entries of the plane stress. -/
theorem planeStress_def (lam mu : ℝ) (u : ℂ → ℂ) (z : ℂ) :
    planeStress lam mu u z =
      !![lam * planeDiv u z + 2 * mu * (fderiv ℝ u z 1).re,
         mu * ((fderiv ℝ u z 1).im + (fderiv ℝ u z I).re);
         mu * ((fderiv ℝ u z 1).im + (fderiv ℝ u z I).re),
         lam * planeDiv u z + 2 * mu * (fderiv ℝ u z I).im] := (rfl)

/-- The plane stress is symmetric. -/
@[simp]
theorem transpose_planeStress (lam mu : ℝ) (u : ℂ → ℂ) (z : ℂ) :
    (planeStress lam mu u z).transpose = planeStress lam mu u z := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Infinitesimal rotation and translation do not change the plane stress. The equality also
holds at a point of non-differentiability, where both total derivatives vanish. -/
theorem planeStress_add_rigid (lam mu t : ℝ) (u : ℂ → ℂ) (b z : ℂ) :
    planeStress lam mu (fun w ↦ u w + (I * t * w + b)) z = planeStress lam mu u z := by
  have hr := ((hasDerivAt_id' z).const_mul (I * t) |>.add_const b).complexToReal_fderiv
  by_cases hu : DifferentiableAt ℝ u z
  · have hd := hu.hasFDerivAt.fun_add hr
    simp only [planeStress_def, planeDiv_def, hd.fderiv]
    simp
    ring_nf
    simp
  · have hn : ¬ DifferentiableAt ℝ (fun w ↦ u w + (I * t * w + b)) z := by
      intro h
      exact hu (by simpa using h.fun_sub hr.differentiableAt)
    simp [planeStress_def, planeDiv_def, fderiv_zero_of_not_differentiableAt hu,
      fderiv_zero_of_not_differentiableAt hn]

/-- **Kolosov gauge transformation.** Adding `iεz + a` to `φ` and `b` to `ψ` changes the
displacement by a rigid motion. The rotation coefficient is `(κ + 1) ε / (2μ)` and the translation
is `(κa − conj b) / (2μ)`. -/
theorem kolosovDisplacement_gauge (lam mu ε : ℝ) (a b : ℂ) {φ : ℂ → ℂ} (ψ : ℂ → ℂ)
    {z : ℂ} (hφ : DifferentiableAt ℂ φ z) :
    kolosovDisplacement lam mu (fun w ↦ φ w + I * ε * w + a) (fun w ↦ ψ w + b) z =
      kolosovDisplacement lam mu φ ψ z +
        (I * (((lam + 3 * mu) / (lam + mu) + 1) * ε / (2 * mu) : ℝ) * z +
          (((lam + 3 * mu) / (lam + mu) : ℝ) * a - conj b) / (2 * (mu : ℂ))) := by
  have hd := (hφ.hasDerivAt.fun_add ((hasDerivAt_id' z).const_mul (I * ε))).add_const a
  rw [kolosovDisplacement_apply, kolosovDisplacement_apply, hd.deriv]
  simp only [map_add, map_mul, conj_I, conj_ofReal, mul_one, ofReal_div, ofReal_mul, ofReal_add,
    ofReal_one, ofReal_ofNat]
  ring

/-- **Gauge invariance of Kolosov stresses.** The gauge acts on the displacement by a rigid
motion. This does not require any regularity of the second potential. -/
theorem planeStress_kolosov_gauge (lam mu ε : ℝ) (a b : ℂ) {φ : ℂ → ℂ} (ψ : ℂ → ℂ)
    {z : ℂ} (hφ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ φ w) :
    planeStress lam mu
      (kolosovDisplacement lam mu (fun w ↦ φ w + I * ε * w + a) (fun w ↦ ψ w + b)) z =
    planeStress lam mu (kolosovDisplacement lam mu φ ψ) z := by
  have hu := hφ.mono fun _ hw ↦ kolosovDisplacement_gauge lam mu ε a b ψ hw
  have hd := EventuallyEq.fderiv_eq (𝕜 := ℝ) hu
  rw [← planeStress_add_rigid lam mu (((lam + 3 * mu) / (lam + mu) + 1) * ε / (2 * mu))
    (kolosovDisplacement lam mu φ ψ)
    ((((lam + 3 * mu) / (lam + mu) : ℝ) * a - conj b) / (2 * (mu : ℂ))) z]
  simp only [planeStress_def, planeDiv_def, hd]

/-- A constant change `φ ↦ φ + a` is canceled by `ψ ↦ ψ + κ conj a`, where
`κ = (λ + 3μ) / (λ + μ)`. This holds even where the potentials are not differentiable. -/
theorem kolosovDisplacement_add_const (lam mu : ℝ) (φ ψ : ℂ → ℂ) (a : ℂ) :
    kolosovDisplacement lam mu (fun w ↦ φ w + a)
      (fun w ↦ ψ w + ((lam + 3 * mu) / (lam + mu) : ℝ) * conj a) =
    kolosovDisplacement lam mu φ ψ := by
  funext z
  simp only [kolosovDisplacement_apply, deriv_add_const, map_add, map_mul, conj_ofReal,
    starRingEnd_self_apply]
  ring

/-- A gauge change fixes the displacement on `Ω` exactly when its rotation vanishes and its
translations cancel. The forward implication needs two distinct points of `Ω` where `φ` is
complex differentiable. There is no regularity requirement on `ψ`. -/
theorem kolosovDisplacement_gauge_eqOn_iff {Ω : Set ℂ} {φ : ℂ → ℂ}
    (hΩ : {z ∈ Ω | DifferentiableAt ℂ φ z}.Nontrivial)
    {lam mu : ℝ} (hmu : mu ≠ 0) (hden : lam + 2 * mu ≠ 0) (ε : ℝ) (a b : ℂ) (ψ : ℂ → ℂ) :
    Ω.EqOn (kolosovDisplacement lam mu (fun w ↦ φ w + I * ε * w + a) (fun w ↦ ψ w + b))
      (kolosovDisplacement lam mu φ ψ) ↔
    ε = 0 ∧ b = ((lam + 3 * mu) / (lam + mu) : ℝ) * conj a := by
  constructor
  · intro hu
    set κ := (lam + 3 * mu) / (lam + mu)
    have hk : κ + 1 ≠ 0 := by
      by_cases hl : lam + mu = 0
      · simp [κ, hl]
      intro he
      dsimp only [κ] at he
      field_simp at he
      apply hden
      linear_combination he / 2
    have rigid (z : ℂ) (hz : z ∈ Ω) (hd : DifferentiableAt ℂ φ z) :
        I * ((κ + 1) * ε / (2 * mu) : ℝ) * z + (κ * a - conj b) / (2 * (mu : ℂ)) = 0 := by
      have eq := hu hz
      rw [kolosovDisplacement_gauge lam mu ε a b ψ hd, add_eq_left] at eq
      exact eq
    obtain ⟨z, ⟨hz, hdz⟩, w, ⟨hw, hdw⟩, hzw⟩ := hΩ
    have hr : I * ((κ + 1) * ε / (2 * mu) : ℝ) * (z - w) = 0 := by
      linear_combination rigid z hz hdz - rigid w hw hdw
    have hε : ε = 0 := by
      have hk' : (κ : ℂ) + 1 ≠ 0 := by exact_mod_cast hk
      simpa [div_eq_zero_iff, sub_ne_zero.mpr hzw, hmu, hk'] using hr
    have hb : (κ : ℂ) * a = conj b := by
      simpa [hε, div_eq_zero_iff, hmu, sub_eq_zero] using rigid z hz hdz
    exact ⟨hε, by simpa using congrArg (starRingEnd ℂ) hb.symm⟩
  · rintro ⟨rfl, rfl⟩
    simp only [ofReal_zero, mul_zero, zero_mul, add_zero, kolosovDisplacement_add_const]
    exact Set.eqOn_refl _ _

end TauCeti
