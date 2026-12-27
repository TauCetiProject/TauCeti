/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation
public import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Complex.Inner

/-!
# The infinitesimal gauge generator for a charged scalar field

Take real directions `dᵢ` acting on smooth functions. Use `Derivation.complexify` to extend
them by complex linearity.
The convention is `Dᵢ = dᵢ + ie Aᵢ`. With this sign the gauge parameter `ε` acts by
`(dε, -ie ε φ)`. The product rule cancels the derivative of the parameter in the variation
of `Dᵢ φ`. No metric, field equation or commutation assumption is needed for this step.

We use twice the real inner product for the paired complex variation, so the coefficient of
`δ(conj φ)` is the complex vector in the first slot.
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

/-- The covariant derivative in a single direction of the Abelian connection. -/
def covariantDeriv : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  Derivation.complexify d φ + (Complex.I * e) • (ContMDiffMap.ofReal a * φ)

theorem covariantDeriv_def :
    covariantDeriv e d a φ =
      Derivation.complexify d φ + (Complex.I * e) • (ContMDiffMap.ofReal a * φ) :=
  (rfl)

theorem covariantDeriv_apply (x : M) :
    covariantDeriv e d a φ x = Derivation.complexify d φ x + Complex.I * e * a x * φ x := by
  simp [covariantDeriv_def, -Derivation.complexify_apply, mul_assoc]

theorem covariantDeriv_add (ψ : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    covariantDeriv e d a (φ + ψ) = covariantDeriv e d a φ + covariantDeriv e d a ψ := by
  rw [covariantDeriv_def, covariantDeriv_def, covariantDeriv_def, map_add, mul_add, smul_add,
    add_add_add_comm]

theorem covariantDeriv_smul (c : ℂ) :
    covariantDeriv e d a (c • φ) = c • covariantDeriv e d a φ := by
  rw [covariantDeriv_def, covariantDeriv_def, Derivation.map_smul, mul_smul_comm, smul_add,
    smul_comm c]

/-- A smooth multiplier contributes its ordinary derivative, while the connection acts
on the field. -/
theorem covariantDeriv_mul (f φ : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    covariantDeriv e d a (f * φ) =
      Derivation.complexify d f * φ + f * covariantDeriv e d a φ := by
  rw [covariantDeriv_def, covariantDeriv_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    mul_comm φ, add_comm (f * _), add_assoc, mul_add, mul_smul_comm,
    mul_left_comm (ContMDiffMap.ofReal a) f]

/-- The real pairing of a complex Euler coefficient with a field variation. -/
def pairing (u v : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮J, M; ℝ⟯ :=
  (2 : ℝ) • (v * ContMDiffMap.conj u).re

@[simp]
theorem pairing_apply (u v : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    pairing u v x = 2 * ⟪u x, v x⟫ := by
  simp [pairing, Complex.inner]

section Pairing

variable (u v w : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯)

theorem pairing_comm : pairing u v = pairing v u := by
  ext x
  rw [pairing_apply, pairing_apply, real_inner_comm]

theorem pairing_add_left : pairing (u + v) w = pairing u w + pairing v w := by
  ext x
  simp [inner_add_left, mul_add]

theorem pairing_add_right : pairing u (v + w) = pairing u v + pairing u w := by
  rw [pairing_comm, pairing_add_left, pairing_comm v, pairing_comm w]

theorem pairing_neg_left : pairing (-u) v = -pairing u v := by
  ext x
  simp only [pairing_apply, ContMDiffMap.coe_neg, Pi.neg_apply, inner_neg_left, mul_neg]

theorem pairing_neg_right : pairing u (-v) = -pairing u v := by
  rw [pairing_comm, pairing_neg_left, pairing_comm v]

theorem pairing_smul_left (r : ℝ) : pairing (r • u) v = r • pairing u v := by
  ext x
  simp [mul_left_comm]

theorem pairing_smul_right (r : ℝ) : pairing u (r • v) = r • pairing u v := by
  rw [pairing_comm, pairing_smul_left, pairing_comm v]

end Pairing

private theorem deriv_pairing (u v : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    d (pairing u v) = pairing (Derivation.complexify d u) v +
      pairing u (Derivation.complexify d v) := by
  simp only [pairing, ContMDiffMap.mul_re, ContMDiffMap.conj_re, ContMDiffMap.conj_im]
  ext x
  simp
  ring

/-- The imaginary connection terms cancel in the derivative of the real pairing. -/
theorem deriv_pairing_eq_covariantDeriv (u v : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    d (pairing u v) = pairing (covariantDeriv e d a u) v + pairing u (covariantDeriv e d a v) := by
  rw [deriv_pairing]
  ext x
  simp [covariantDeriv, pairing_apply, Complex.inner, Complex.mul_re, Complex.mul_im,
    -Derivation.complexify_apply]
  ring

variable (D : ι → Derivation ℝ C^∞⟮J, M; ℝ⟯ C^∞⟮J, M; ℝ⟯)

/-- The infinitesimal gauge generator at a fixed scalar configuration. Its first component
is independent of the connection. -/
def generator :
    C^∞⟮J, M; ℝ⟯ →ₗ[ℝ] (ι → C^∞⟮J, M; ℝ⟯) × C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun ε := (fun i ↦ D i ε, -(Complex.I * e) • (ContMDiffMap.ofReal ε * φ))
  map_add' ε θ := by simp [add_mul, smul_add, Pi.add_def]
  map_smul' r ε := by
    apply Prod.ext
    · ext i
      simp
    · ext x
      simp [Complex.real_smul]
      ring

@[simp]
theorem generator_fst (ε : C^∞⟮J, M; ℝ⟯) (i : ι) :
    (generator e φ D ε).1 i = D i ε :=
  (rfl)

@[simp]
theorem generator_snd (ε : C^∞⟮J, M; ℝ⟯) :
    (generator e φ D ε).2 = -(Complex.I * e) • (ContMDiffMap.ofReal ε * φ) :=
  (rfl)

/-- The two scalar components have opposite signs. -/
theorem conj_generator_snd_apply (ε : C^∞⟮J, M; ℝ⟯) (x : M) :
    conj ((generator e φ D ε).2 x) = Complex.I * e * ε x * conj (φ x) := by
  simp [mul_assoc]

/-- Linearizing the covariant derivative along the gauge generator leaves only the
infinitesimal phase rotation of the covariant derivative itself. -/
theorem covariantDeriv_generator_add (ε : C^∞⟮J, M; ℝ⟯) (i : ι) :
    covariantDeriv e (D i) a (generator e φ D ε).2 +
        (Complex.I * e) • (ContMDiffMap.ofReal ((generator e φ D ε).1 i) * φ) =
      (generator e (covariantDeriv e (D i) a φ) D ε).2 := by
  rw [generator_fst, generator_snd, generator_snd, covariantDeriv_smul, covariantDeriv_mul,
    Derivation.complexify_apply_ofReal, smul_add, add_right_comm, neg_smul, neg_add_cancel,
    zero_add]

/-- The gauge variation is pointwise orthogonal to the field. -/
theorem pairing_generator_self (ε : C^∞⟮J, M; ℝ⟯) :
    pairing φ (generator e φ D ε).2 = 0 := by
  ext x
  rw [pairing_apply, generator_snd, ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply, ContMDiffMap.ofReal_apply, ← mul_assoc, Complex.real_inner_mul_self_right]
  simp

end TauCeti.ScalarGauge
