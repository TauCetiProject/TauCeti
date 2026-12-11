/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.Petersson

/-!
# The Petersson norm of the modular discriminant

For `τ` in the upper half-plane, the **Petersson norm of the modular discriminant** is

```text
φ(τ) = ‖Δ(τ)‖ (Im τ)⁶,
```

where `Δ = η²⁴ = q ∏ (1 - qⁿ)²⁴` is Mathlib's normalized discriminant `ModularForm.discriminant`
(`UpperHalfPlane.peterssonNormDiscriminant`). Its square is the norm of the pointwise Petersson
product `conj (Δ τ) Δ(τ) (Im τ)¹²` of `Δ` with itself
(`UpperHalfPlane.sq_peterssonNormDiscriminant`). Since `Δ` has weight `12` for `SL(2, ℤ)`, the
function `φ` is `SL(2, ℤ)`-invariant (`UpperHalfPlane.peterssonNormDiscriminant_smul`), and it is
positive because `Δ` does not vanish on the upper half-plane
(`UpperHalfPlane.peterssonNormDiscriminant_pos`).

The function `φ` is the archimedean term in the formula for the Faltings height of an elliptic
curve: if `E(ℂ) ≅ ℂ / (ℤ τ + ℤ)` and `ω` is an invariant differential of a Weierstrass equation of
`E` with discriminant `Δ_ω` and period lattice `Λ_ω`, then
`‖Δ_ω‖ covol(Λ_ω)⁶ = (2 π)¹² φ(τ)`, the Faltings norm `‖ω‖²` being the covolume of `Λ_ω`. The
invariance of `φ` says that this does not depend on the choice of `τ`.

## Main definitions

* `UpperHalfPlane.peterssonNormDiscriminant`: `φ(τ) = ‖Δ(τ)‖ (Im τ)⁶`.

## Main results

* `UpperHalfPlane.peterssonNormDiscriminant_pos`: `0 < φ(τ)`.
* `UpperHalfPlane.sq_peterssonNormDiscriminant`: `φ(τ)²` is the norm of the Petersson product
  of `Δ` with itself at `τ`.
* `UpperHalfPlane.peterssonNormDiscriminant_smul`: `φ(γ τ) = φ(τ)` for `γ ∈ SL(2, ℤ)`.

## References

* P. Deligne, *Preuve des conjectures de Tate et de Shafarevitch (d'après G. Faltings)*,
  Séminaire Bourbaki 616 (1983/84), Exemple 1.4.
* É. Gaudron, G. Rémond, *Périodes abéliennes et hauteur de Faltings*, §7.6, proof of Lemme 7.9.
-/

public section

open ModularForm

open scoped MatrixGroups

namespace UpperHalfPlane

/-- The **Petersson norm of the modular discriminant** at `τ`: `φ(τ) = ‖Δ(τ)‖ (Im τ)⁶`, for
Mathlib's normalized discriminant `Δ = η²⁴`. It is invariant under `SL(2, ℤ)`
(`UpperHalfPlane.peterssonNormDiscriminant_smul`). -/
noncomputable def peterssonNormDiscriminant (τ : ℍ) : ℝ :=
  ‖discriminant τ‖ * τ.im ^ 6

/-- The defining formula `φ(τ) = ‖Δ(τ)‖ (Im τ)⁶`. -/
theorem peterssonNormDiscriminant_def (τ : ℍ) :
    τ.peterssonNormDiscriminant = ‖discriminant τ‖ * τ.im ^ 6 :=
  (rfl)

/-- **The Petersson norm of `Δ` is positive**, because `Δ` does not vanish on the upper
half-plane. -/
theorem peterssonNormDiscriminant_pos (τ : ℍ) : 0 < τ.peterssonNormDiscriminant :=
  mul_pos (norm_pos_iff.mpr (discriminant_ne_zero τ)) (pow_pos τ.im_pos 6)

/-- The square of `φ(τ)` is the norm of the pointwise Petersson product
`conj (Δ τ) Δ(τ) (Im τ)¹²` of `Δ` with itself. -/
theorem sq_peterssonNormDiscriminant (τ : ℍ) :
    τ.peterssonNormDiscriminant ^ 2 = ‖petersson 12 discriminant discriminant τ‖ := by
  rw [peterssonNormDiscriminant_def, petersson, norm_mul, norm_mul, Complex.norm_conj, norm_zpow,
    Complex.norm_real, Real.norm_of_nonneg τ.im_pos.le, zpow_ofNat]
  ring

/-- **The Petersson norm of `Δ` is `SL(2, ℤ)`-invariant**: `φ(γ τ) = φ(τ)`. -/
theorem peterssonNormDiscriminant_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ • τ).peterssonNormDiscriminant = τ.peterssonNormDiscriminant := by
  have h := petersson_slash_SL 12 discriminant discriminant γ τ
  rw [SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant
    discriminant_T_invariant γ] at h
  refine (pow_left_inj₀ (peterssonNormDiscriminant_pos _).le
    (peterssonNormDiscriminant_pos τ).le two_ne_zero).mp ?_
  rw [sq_peterssonNormDiscriminant, sq_peterssonNormDiscriminant, h]

end UpperHalfPlane
