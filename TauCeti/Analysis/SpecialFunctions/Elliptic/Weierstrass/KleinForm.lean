/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Value
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.ReducedSigma
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Addition

/-!
# Klein forms of complex lattices

Let `Λ` be a lattice of covolume `A` with Weierstrass sigma function `σ_W`, quasi-period map
`η : Λ → ℂ` and sigma correction `s₂`, so that `η(l) = s₂ l + (π / A) conj(l)` for `l ∈ Λ`. The
right side defines an `ℝ`-linear map `η_ℝ : ℂ → ℂ` extending `η`
(`PeriodPair.quasiPeriodExtension`), and the **Klein form** of `Λ` is
`𝔨(u; Λ) = exp(-η_ℝ(u) u / 2) σ_W(u)` (`PeriodPair.kleinForm`).

Since `η_ℝ(u) u = s₂ u² + (π / A) |u|²`, the Klein form is the torsion value of the reduced sigma
function `σ_Λ(u) = exp(-s₂ u² / 2) σ_W(u)` in degree one, `exp(-π |u|² / (2 A)) σ_Λ(u)`, that is,
the value at `0` of the twisted translate of `σ_Λ` by `u`. At a point `u` of order two this
gives `𝔨(u; Λ)⁴ = 2 / ℘''(u)`, and so the scale-invariant number
`s_Λ(u) = 288 ℘(u)² / ℘''(u) - 64` is `𝔨(u; Λ)¹² Δ(Λ)`. The three numbers `s_Λ(uᵢ)` are the roots
of Weber's cubic `(X + 16)³ - j(Λ) X` (`PeriodPair.prod_X_sub_C_scaledDiscr`).

## Main definitions

* `PeriodPair.quasiPeriodExtension`: the `ℝ`-linear map `u ↦ s₂ u + (π / A) conj(u)`.
* `PeriodPair.kleinForm`: the Klein form `𝔨(u; Λ) = exp(-η_ℝ(u) u / 2) σ_W(u)`.

## Main results

* `PeriodPair.quasiPeriodExtension_coe`: `η_ℝ` restricts to the quasi-period map on `Λ`.
* `PeriodPair.kleinForm_eq_torsionValue_reducedSigma`: the Klein form at `u` is the torsion value
  of the reduced sigma function at `u`.
* `PeriodPair.kleinForm_smul`: `𝔨(c u; c Λ) = c 𝔨(u; Λ)` for `c ∈ ℂˣ`.
* `PeriodPair.kleinForm_eq_zero_iff`: `𝔨(u; Λ) = 0` exactly when `u ∈ Λ`; in particular
  `PeriodPair.kleinForm_coe`: `𝔨(l; Λ) = 0` for `l ∈ Λ`.
* `PeriodPair.torsionValue_translatedTheta`: the torsion value of the translated theta function
  `L.translatedTheta t` at `u` is `𝔨(t; Λ)⁻¹ exp(-π i Im(u conj(t)) / A) 𝔨(u + t; Λ)`.
* `PeriodPair.kleinForm_pow_four_mul_deriv_derivWeierstrassP`: `𝔨(u; Λ)⁴ ℘''(u) = 2` at a point
  `u` of order two.
* `PeriodPair.scaledDiscr_eq_kleinForm_pow_twelve_mul_Δ`: `s_Λ(u) = 𝔨(u; Λ)¹² Δ(Λ)` at a point
  `u` of order two.

## References

* D. S. Kubert and S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Springer, 1981.
-/

public noncomputable section

open Complex TauCeti
open scoped ComplexConjugate

namespace PeriodPair

variable (L : PeriodPair)

/-- The `ℝ`-linear extension `η_ℝ(u) = s₂ u + (π / A) conj(u)` of the quasi-period map of a
lattice, where `s₂` is `PeriodPair.sigmaCorrection` and `A` the covolume. It agrees with the
quasi-period map on the lattice (`PeriodPair.quasiPeriodExtension_coe`). -/
def quasiPeriodExtension : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.mulLeft ℝ L.sigmaCorrection +
    (LinearMap.mulLeft ℝ ((Real.pi / ZLattice.covolume L.lattice : ℝ) : ℂ)).comp
      conjAe.toLinearMap

/-- Unfolding lemma for `PeriodPair.quasiPeriodExtension`. -/
theorem quasiPeriodExtension_apply (u : ℂ) :
    L.quasiPeriodExtension u =
      L.sigmaCorrection * u + (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj u :=
  (rfl)

/-- On the lattice, `η_ℝ` is the quasi-period map: `η_ℝ(l) = η(l)` for `l ∈ Λ`. -/
@[simp]
theorem quasiPeriodExtension_coe (l : L.lattice) :
    L.quasiPeriodExtension l = L.quasiPeriod l := by
  rw [quasiPeriodExtension_apply, ← L.quasiPeriod_sub_sigmaCorrection_mul l]
  ring

/-- The **Klein form** `𝔨(u; Λ) = exp(-η_ℝ(u) u / 2) σ_W(u)` of a lattice, where `η_ℝ` is the
`ℝ`-linear extension of the quasi-period map (`PeriodPair.quasiPeriodExtension`) and `σ_W` the
Weierstrass sigma function. -/
def kleinForm (u : ℂ) : ℂ :=
  exp (-(L.quasiPeriodExtension u * u / 2)) * L.weierstrassSigma u

/-- Unfolding lemma for `PeriodPair.kleinForm`. -/
theorem kleinForm_def (u : ℂ) :
    L.kleinForm u = exp (-(L.quasiPeriodExtension u * u / 2)) * L.weierstrassSigma u :=
  (rfl)

/-- The Klein form vanishes at `0`. -/
@[simp]
theorem kleinForm_zero : L.kleinForm 0 = 0 := by
  simp [kleinForm_def]

/-- The Klein form is odd. -/
@[simp]
theorem kleinForm_neg (u : ℂ) : L.kleinForm (-u) = -L.kleinForm u := by
  simp [kleinForm_def, weierstrassSigma_neg]

/-- **The Klein form is the torsion value of the reduced sigma function**: `𝔨(u; Λ)` is the
torsion value of `σ_Λ` at `u` in degree one, that is, the value at `0` of its twisted translate
by `u`, which is `exp(-π |u|² / (2 A)) σ_Λ(u)` (`TauCeti.AppellHumbertData.torsionValue_eq`). -/
theorem kleinForm_eq_torsionValue_reducedSigma (u : ℂ) :
    L.kleinForm u = (ZLattice.sigmaSignData L.lattice).torsionValue L.reducedSigma u := by
  rw [AppellHumbertData.torsionValue_eq, reducedSigma_def, kleinForm_def, ← mul_assoc, ← exp_add,
    quasiPeriodExtension_apply, ZLattice.form_sigmaSignData_apply]
  -- the exponents agree: `η_ℝ(u) u / 2 = π |u|² / (2 A) + s₂ u² / 2`
  congr 2
  push_cast
  ring

/-- **Homogeneity of the Klein form**: `𝔨(c u; c Λ) = c 𝔨(u; Λ)` for `c ∈ ℂˣ`. -/
@[simp]
theorem kleinForm_smul (c : ℂˣ) (u : ℂ) :
    (c • L).kleinForm (c * u) = c * L.kleinForm u := by
  rw [kleinForm_eq_torsionValue_reducedSigma, kleinForm_eq_torsionValue_reducedSigma,
    AppellHumbertData.torsionValue_def, AppellHumbertData.torsionValue_def]
  simpa only [mul_zero] using L.twistedTranslate_reducedSigma_smul c u 0

/-- The Klein form vanishes exactly on the lattice. -/
@[simp]
theorem kleinForm_eq_zero_iff {u : ℂ} : L.kleinForm u = 0 ↔ u ∈ L.lattice := by
  simp [kleinForm_def, weierstrassSigma_eq_zero_iff]

/-- The Klein form vanishes at the points of the lattice. -/
@[simp]
theorem kleinForm_coe (l : L.lattice) : L.kleinForm l = 0 :=
  L.kleinForm_eq_zero_iff.mpr l.property

/-- **Torsion values of the translated theta function through Klein forms.** For `t, u ∈ ℂ`, the
torsion value of `θ = L.translatedTheta t` at `u` is
`θ[u] = 𝔨(t; Λ)⁻¹ exp(-π i Im(u conj(t)) / A) 𝔨(u + t; Λ)`, where `A` is the covolume of `Λ`.
For `t ∈ Λ` both sides vanish, as `θ = 0` and `𝔨(t; Λ) = 0`. -/
theorem torsionValue_translatedTheta (t u : ℂ) :
    (ZLattice.sigmaSignData L.lattice).torsionValue (L.translatedTheta t) u =
      (L.kleinForm t)⁻¹ *
        exp (-(Real.pi * I * ((u * conj t).im / ZLattice.covolume L.lattice : ℝ))) *
          L.kleinForm (u + t) := by
  by_cases ht : t ∈ L.lattice
  · simp [AppellHumbertData.torsionValue_eq, ht]
  set D := ZLattice.sigmaSignData L.lattice
  -- `T_t σ = 𝔨(t; Λ) θ`, and twisting by `t` moves the torsion value from `u` to `u + t`
  have hθ : D.twistedTranslate t L.reducedSigma = L.kleinForm t • L.translatedTheta t := by
    rw [kleinForm_eq_torsionValue_reducedSigma, AppellHumbertData.torsionValue_def]
    exact L.twistedTranslate_reducedSigma_eq_smul_translatedTheta ht
  have h := D.torsionValue_twistedTranslate L.reducedSigma u t
  rw [hθ, ← kleinForm_eq_torsionValue_reducedSigma, ZLattice.riemannForm_sigmaSignData_apply,
    AppellHumbertData.torsionValue_eq, Pi.smul_apply, smul_eq_mul] at h
  rw [AppellHumbertData.torsionValue_eq, mul_assoc,
    eq_inv_mul_iff_mul_eq₀ (L.kleinForm_eq_zero_iff.not.mpr ht), ← h]
  ring

variable {L} {u : ℂ}

/-- **The fourth power of the Klein form at a point of order two**: if `u ∉ Λ` and `2 u ∈ Λ`,
then `𝔨(u; Λ)⁴ ℘''(u) = 2`, that is, `𝔨(u; Λ)⁴ = 2 / ℘''(u)`
(`PeriodPair.deriv_derivWeierstrassP_ne_zero`). -/
theorem kleinForm_pow_four_mul_deriv_derivWeierstrassP (hu : u ∉ L.lattice)
    (h2u : 2 * u ∈ L.lattice) : L.kleinForm u ^ 4 * deriv ℘'[L] u = 2 := by
  have h := L.twistedTranslate_reducedSigma_zero_pow_four_mul_eq_one hu h2u
  rw [← AppellHumbertData.torsionValue_def, ← kleinForm_eq_torsionValue_reducedSigma] at h
  rw [L.deriv_derivWeierstrassP hu]
  linear_combination 2 * h

/-- **The scaled discriminant through the Klein form**: at a point `u` of order two
(`u ∉ Λ`, `2 u ∈ Λ`), `s_Λ(u) = 𝔨(u; Λ)¹² Δ(Λ)`, where `Δ(Λ) = g₂³ - 27 g₃²`. -/
theorem scaledDiscr_eq_kleinForm_pow_twelve_mul_Δ (hu : u ∉ L.lattice)
    (h2u : 2 * u ∈ L.lattice) :
    L.scaledDiscr u = L.kleinForm u ^ 12 * L.weierstrassCurve.Δ := by
  -- `𝔨¹² ℘''³ = (𝔨⁴ ℘'')³ = 8 = s_Λ(u) ℘''³ / Δ`
  have h : L.kleinForm u ^ 12 * deriv ℘'[L] u ^ 3 = 8 := by
    rw [show 12 = 4 * 3 by rfl, pow_mul, ← mul_pow,
      kleinForm_pow_four_mul_deriv_derivWeierstrassP hu h2u]
    norm_num
  apply mul_right_cancel₀ (pow_ne_zero 3 (L.deriv_derivWeierstrassP_ne_zero hu h2u))
  rw [L.scaledDiscr_mul_pow_three_eq_eight_mul_Δ hu h2u]
  linear_combination -L.weierstrassCurve.Δ * h

end PeriodPair
