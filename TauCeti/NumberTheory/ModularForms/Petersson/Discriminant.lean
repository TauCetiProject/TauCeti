/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.Petersson

/-!
# The Petersson metric of the modular discriminant

For `τ` in the upper half-plane, the **Petersson metric of the modular discriminant** is

```text
φ(τ) = ‖Δ(τ)‖ (Im τ)⁶,
```

where `Δ = η²⁴ = q ∏ (1 - qⁿ)²⁴` is Mathlib's normalized discriminant `ModularForm.discriminant`
(`UpperHalfPlane.discriminantPeterssonMetric`). Its square is the norm of the pointwise Petersson
product `conj (Δ τ) Δ(τ) (Im τ)¹²` of `Δ` with itself
(`UpperHalfPlane.sq_discriminantPeterssonMetric`). Since `Δ` has weight `12` for `SL(2, ℤ)`, the
function `φ` is `SL(2, ℤ)`-invariant (`UpperHalfPlane.discriminantPeterssonMetric_smul`), and it is
positive because `Δ` does not vanish on the upper half-plane
(`UpperHalfPlane.discriminantPeterssonMetric_pos`).

The function `φ` is the archimedean term in the formula for the Faltings height of an elliptic
curve: if `E(ℂ) ≅ ℂ / (ℤ τ + ℤ)` and `ω` is an invariant differential of a Weierstrass equation of
`E` with discriminant `Δ_ω` and period lattice `Λ_ω`, then
`‖Δ_ω‖ covol(Λ_ω)⁶ = (2 π)¹² φ(τ)`, the Faltings norm `‖ω‖²` being the covolume of `Λ_ω`. The
invariance of `φ` says that this does not depend on the choice of `τ`.

## Main definitions

* `UpperHalfPlane.discriminantPeterssonMetric`: `φ(τ) = ‖Δ(τ)‖ (Im τ)⁶`.

## Main results

* `UpperHalfPlane.discriminantPeterssonMetric_pos`: `0 < φ(τ)`.
* `UpperHalfPlane.sq_discriminantPeterssonMetric`: `φ(τ)²` is the norm of the Petersson product
  of `Δ` with itself at `τ`.
* `UpperHalfPlane.discriminantPeterssonMetric_smul`: `φ(γ τ) = φ(τ)` for `γ ∈ SL(2, ℤ)`.

## References

* P. Deligne, *Preuve des conjectures de Tate et de Shafarevitch (d'après G. Faltings)*,
  Séminaire Bourbaki 616 (1983/84), Exemple 1.4.
* É. Gaudron, G. Rémond, *Périodes abéliennes et hauteur de Faltings*, §7.6, proof of Lemme 7.9.
-/

public section

open ModularForm

open scoped MatrixGroups

namespace UpperHalfPlane

/-- The **Petersson metric of the modular discriminant** at `τ`: `φ(τ) = ‖Δ(τ)‖ (Im τ)⁶`, for
Mathlib's normalized discriminant `Δ = η²⁴`. This is a function of `τ`, the pointwise length of
`Δ` for the Petersson metric, not the integrated Petersson norm of `Δ`. It is invariant under
`SL(2, ℤ)` (`UpperHalfPlane.discriminantPeterssonMetric_smul`). -/
noncomputable def discriminantPeterssonMetric (τ : ℍ) : ℝ :=
  ‖discriminant τ‖ * τ.im ^ 6

/-- The defining formula `φ(τ) = ‖Δ(τ)‖ (Im τ)⁶`. -/
theorem discriminantPeterssonMetric_def (τ : ℍ) :
    τ.discriminantPeterssonMetric = ‖discriminant τ‖ * τ.im ^ 6 :=
  (rfl)

/-- **The Petersson metric of `Δ` is positive**, because `Δ` does not vanish on the upper
half-plane. -/
theorem discriminantPeterssonMetric_pos (τ : ℍ) : 0 < τ.discriminantPeterssonMetric :=
  mul_pos (norm_pos_iff.mpr (discriminant_ne_zero τ)) (pow_pos τ.im_pos 6)

/-- The square of `φ(τ)` is the norm of the pointwise Petersson product
`conj (Δ τ) Δ(τ) (Im τ)¹²` of `Δ` with itself. -/
theorem sq_discriminantPeterssonMetric (τ : ℍ) :
    τ.discriminantPeterssonMetric ^ 2 = ‖petersson 12 discriminant discriminant τ‖ := by
  rw [discriminantPeterssonMetric_def, petersson]
  simp only [zpow_ofNat, Complex.norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos τ.im_pos]
  ring

/-- **The Petersson metric of `Δ` is `SL(2, ℤ)`-invariant**: `φ(γ τ) = φ(τ)`. -/
theorem discriminantPeterssonMetric_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ • τ).discriminantPeterssonMetric = τ.discriminantPeterssonMetric := by
  have h : petersson 12 discriminant discriminant (γ • τ) =
      petersson 12 discriminant discriminant τ := by
    -- Mathlib's invariance is stated for the cusp form `CuspForm.discriminant` and the action of
    -- `mapGL ℝ γ ∈ 𝒮ℒ` on `ℍ`. `CuspForm.coe_discriminant` turns the cusp form back into
    -- `ModularForm.discriminant`. The action of `γ : SL(2, ℤ)` is by definition the action of its
    -- image `mapGL ℝ γ` (`ModularGroup.sl_moeb` is `rfl`), so the final `exact` uses that defeq.
    have h' := SlashInvariantFormClass.petersson_smul (k := 12) (τ := τ)
      (f := CuspForm.discriminant) (f' := CuspForm.discriminant)
      (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
    rw [CuspForm.coe_discriminant] at h'
    exact h'
  refine (pow_left_inj₀ (discriminantPeterssonMetric_pos _).le
    (discriminantPeterssonMetric_pos τ).le two_ne_zero).mp ?_
  rw [sq_discriminantPeterssonMetric, sq_discriminantPeterssonMetric, h]

end UpperHalfPlane
