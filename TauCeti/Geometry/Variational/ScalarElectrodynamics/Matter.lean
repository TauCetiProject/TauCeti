/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.ScalarElectrodynamics.Fields
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# First variation of the covariant kinetic energy

The derivative in the real perturbation parameter is taken before extracting the field
equations. The Green formula in one direction separates the coefficient of the connection
variation, the second covariant derivative and the total derivative. The resulting current
satisfies a local divergence identity without imposing either Euler equation.
-/

public section

noncomputable section

open scoped Manifold ContDiff ComplexConjugate RealInnerProductSpace

namespace TauCeti.ScalarGauge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

variable (e : ℝ) (d : Derivation ℝ C^∞⟮J, M; ℝ⟯ C^∞⟮J, M; ℝ⟯)
  (a : C^∞⟮J, M; ℝ⟯) (φ : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯)

/-- Coefficient of the variation of one connection component in `‖D φ‖²`, before
contraction with the inverse metric. -/
def source : C^∞⟮J, M; ℝ⟯ :=
  pairing (covariantDeriv e d a φ) ((Complex.I * e) • φ)

@[simp]
theorem source_apply (x : M) :
    source e d a φ x = 2 * ⟪covariantDeriv e d a φ x, Complex.I * e * φ x⟫ := by
  simp [source]

variable (b : C^∞⟮J, M; ℝ⟯) (h : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M)

/-- The linearized covariant derivative, with both arguments varying. -/
theorem hasDerivAt_covariantDeriv :
    HasDerivAt (fun t : ℝ ↦ covariantDeriv e d (a + t • b) (φ + t • h) x)
      (covariantDeriv e d a h x + Complex.I * e * (b x : ℂ) * φ x) 0 := by
  have h₁ := ((hasDerivAt_id (0 : ℝ)).smul_const (Derivation.complexify d h x)).const_add
    (Derivation.complexify d φ x)
  have h₂ := (((hasDerivAt_id (0 : ℝ)).mul_const (b x)).const_add (a x)).ofReal_comp
  have h₃ := ((hasDerivAt_id (0 : ℝ)).smul_const (h x)).const_add (φ x)
  convert h₁.add ((h₂.mul h₃).const_mul (Complex.I * e)) using 1
  · funext t
    rw [covariantDeriv_def, map_add, Derivation.map_smul_of_tower]
    simp [-Derivation.complexify_apply]
  · simp [covariantDeriv_def, -Derivation.complexify_apply]
    ring

/-- The kinetic Green formula, evaluated at a point. -/
theorem hasDerivAt_norm_sq_covariantDeriv :
    HasDerivAt (fun t : ℝ ↦ ‖covariantDeriv e d (a + t • b) (φ + t • h) x‖ ^ 2)
      (source e d a φ x * b x - pairing (covariantDeriv e d a (covariantDeriv e d a φ)) h x +
        d (pairing (covariantDeriv e d a φ) h) x) 0 := by
  convert (hasDerivAt_covariantDeriv e d a φ b h x).norm_sq using 1
  rw [deriv_pairing_eq_covariantDeriv e d a, source_apply,
    show Complex.I * e * (b x : ℂ) * φ x = b x • (Complex.I * e * φ x) by
      rw [Complex.real_smul]
      ring]
  simp [pairing_apply, inner_add_right]
  ring

/-- The phase variation converts the scalar boundary term to minus the gauge source. -/
theorem pairing_covariantDeriv_generator (D : ι → Derivation ℝ C^∞⟮J, M; ℝ⟯ C^∞⟮J, M; ℝ⟯)
    (ε : C^∞⟮J, M; ℝ⟯) :
    pairing (covariantDeriv e d a φ) (generator e φ D ε).2 = -(ε * source e d a φ) := by
  ext y
  simp [Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

/-- In one direction, the derivative of the source pairs the kinetic contribution
`-D(Dφ)` to the scalar Euler coefficient with the infinitesimal phase rotation. -/
theorem deriv_source :
    d (source e d a φ) x =
      2 * ⟪-(covariantDeriv e d a (covariantDeriv e d a φ) x), -(Complex.I * e) * φ x⟫ := by
  let D := fun _ : Unit ↦ d
  have hc := covariantDeriv_generator_add e a φ D 1 ()
  simp only [generator_fst, D, Derivation.map_one_eq_zero, map_zero, zero_mul, smul_zero,
    add_zero] at hc
  have hp := deriv_pairing_eq_covariantDeriv e d a (covariantDeriv e d a φ) (generator e φ D 1).2
  rw [hc, pairing_covariantDeriv_generator, one_mul, map_neg,
    pairing_generator_self, add_zero] at hp
  have hx := congrArg (fun f : C^∞⟮J, M; ℝ⟯ ↦ f x) hp
  rw [inner_neg_left, mul_neg, ← neg_eq_iff_eq_neg]
  simpa using hx

end TauCeti.ScalarGauge
