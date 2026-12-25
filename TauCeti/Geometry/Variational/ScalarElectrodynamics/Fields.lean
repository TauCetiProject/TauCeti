/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation
public import Mathlib.Analysis.InnerProductSpace.Basic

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
def covariant : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  Derivation.complexify d φ + (Complex.I * e) • (ContMDiffMap.ofReal a * φ)

theorem covariant_def :
    covariant e d a φ =
      Derivation.complexify d φ + (Complex.I * e) • (ContMDiffMap.ofReal a * φ) :=
  (rfl)

/-- The real pairing of a complex Euler coefficient with a field variation. -/
def pairing (u v : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮J, M; ℝ⟯ :=
  (2 : ℝ) • (v * ContMDiffMap.conj u).re

theorem pairing_apply (u v : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    pairing u v x = 2 * ⟪u x, v x⟫ := by
  simp [pairing, Complex.inner]

private theorem deriv_pairing (u v : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    d (pairing u v) = pairing (Derivation.complexify d u) v +
      pairing u (Derivation.complexify d v) := by
  simp only [pairing, ContMDiffMap.mul_re, ContMDiffMap.conj_re, ContMDiffMap.conj_im]
  ext x
  simp
  ring

/-- The imaginary connection terms cancel in the derivative of the real pairing. -/
theorem covariant_pairing (u v : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    d (pairing u v) = pairing (covariant e d a u) v + pairing u (covariant e d a v) := by
  rw [deriv_pairing]
  ext x
  simp [covariant, pairing_apply, Complex.inner, Complex.mul_re, Complex.mul_im,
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

theorem generator_fst (ε : C^∞⟮J, M; ℝ⟯) (i : ι) :
    (generator e φ D ε).1 i = D i ε :=
  (rfl)

theorem generator_snd (ε : C^∞⟮J, M; ℝ⟯) :
    (generator e φ D ε).2 = -(Complex.I * e) • (ContMDiffMap.ofReal ε * φ) :=
  (rfl)

/-- The two scalar components have opposite signs. -/
theorem generator_conj (ε : C^∞⟮J, M; ℝ⟯) (x : M) :
    conj ((generator e φ D ε).2 x) = Complex.I * e * ε x * conj (φ x) := by
  simp [generator_snd, mul_assoc]

/-- Linearizing the covariant derivative along the gauge generator leaves only the
infinitesimal phase rotation of the covariant derivative itself. -/
theorem covariant_generator (ε : C^∞⟮J, M; ℝ⟯) (i : ι) :
    covariant e (D i) a (generator e φ D ε).2 +
        (Complex.I * e) • (ContMDiffMap.ofReal ((generator e φ D ε).1 i) * φ) =
      (generator e (covariant e (D i) a φ) D ε).2 := by
  rw [generator_fst, generator_snd, generator_snd, covariant, covariant,
    Derivation.map_smul, Derivation.leibniz, Derivation.complexify_apply_ofReal]
  ext x
  simp [smul_eq_mul, -Derivation.complexify_apply]
  ring

/-- The gauge variation is pointwise orthogonal to the field. -/
theorem pairing_generator_self (ε : C^∞⟮J, M; ℝ⟯) :
    pairing φ (generator e φ D ε).2 = 0 := by
  ext x
  simp [pairing_apply, generator_snd, Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

end TauCeti.ScalarGauge
