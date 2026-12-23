/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

/-!
# Translated Weierstrass coordinates

For a lattice `Λ` (`PeriodPair`) and complex parameters `t` and `a₁`, this file defines the
translated Weierstrass coordinates

  `x(z) = ℘(z + t) - ℘(t)` (`PeriodPair.translatedX`),
  `y(z) = (℘'(z + t) - a₁ x(z)) / 2` (`PeriodPair.translatedY`),

and proves their basic properties: periodicity, basepoint values, parity/reflection identities at a
half-period `2 * t ∈ Λ`, analyticity off `-t + Λ`, the differential relation
`x'(z) = 2 y(z) + a₁ x(z)` for `z + t ∉ Λ`, and (at a half-period `2 * t ∈ Λ`, for
`z + t, w + t ∉ Λ`) value separation `x(z) = x(w) ↔ z - w ∈ Λ ∨ z + w ∈ Λ`.

## Main definitions

* `PeriodPair.translatedX`: `x(z) = ℘(z + t) - ℘(t)`.
* `PeriodPair.translatedY`: `y(z) = (℘'(z + t) - a₁ x(z)) / 2`.

## Main results

* `PeriodPair.translatedX_zero`, `PeriodPair.translatedY_zero`: `x(0) = 0` and (for `2 * t ∈ Λ`)
  `y(0) = 0`.
* `PeriodPair.isOpen_setOf_add_notMem_lattice`: the domain `{w | w + t ∉ Λ}` is open.
* `PeriodPair.translatedX_add_coe`, `PeriodPair.translatedY_add_coe`: `Λ`-periodicity of `x` and
  `y`.
* `PeriodPair.weierstrassP_neg_add_of_two_mul_mem`,
  `PeriodPair.derivWeierstrassP_neg_add_of_two_mul_mem`: for `2 * t ∈ Λ`, `℘(-z + t) = ℘(z + t)`
  and `℘'(-z + t) = -℘'(z + t)`.
* `PeriodPair.exists_translatedX_eq`: `x` takes every value off `-t + Λ`.
* `PeriodPair.translatedX_neg`, `PeriodPair.translatedY_add_translatedY_neg`,
  `PeriodPair.translatedY_sub_translatedY_neg`: for `2 * t ∈ Λ`, `x(-z) = x(z)`,
  `y(z) + y(-z) = -a₁ x(z)`, and (for `z + t ∉ Λ`) `y(z) - y(-z) = x'(z)`.
* `PeriodPair.analyticAt_translatedX`, `PeriodPair.analyticAt_translatedY`: analyticity off
  `-t + Λ`.
* `PeriodPair.hasDerivAt_translatedX`, `PeriodPair.deriv_translatedX`,
  `PeriodPair.deriv_translatedX_zero`: `x'(z) = 2 y(z) + a₁ x(z)` for `z + t ∉ Λ`, and
  `x'(0) = 0` when `t ∉ Λ` and `2 * t ∈ Λ`.
* `PeriodPair.hasDerivAt_translatedY`: `y' = 1 + 3x² - a₁y` under the two normalization equations.
* `PeriodPair.hasDerivAt_translatedY_zero`: `y'(0) = 1` at a half-period with `℘''(t) = 2`,
  for any `a₁`.
* `PeriodPair.translatedX_eq_translatedX_iff`, `PeriodPair.translatedX_eq_zero_iff`: value
  separation and zero set of `x` at a half-period `2 * t ∈ Λ` off `-t + Λ`.

## Provenance

Parity and reflection identities adapted from `New.CMLattice.translatedX_neg` and
`New.CMLattice.translatedY_sub_translatedY_neg` in
`grh/src/Lib/CM/Integrality/IntegralSections.lean` and
`grh/src/Lib/CM/FormalGroup/IntegralParameter.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from `CMLattice d` to an arbitrary `PeriodPair`.
The differential equation for `y` follows `New.CMLattice.deriv_translatedY_eq` in
`grh/src/Lib/CM/Sigma/ThetaSections.lean` at the same revision.
`PeriodPair.exists_translatedX_eq` follows `New.CMLattice.exists_translatedX_eq` in
`grh/src/Lib/CM/Integrality/IntegralSections.lean` at the same revision.
-/

public section

namespace PeriodPair

/-- The translated `x`-coordinate `x(z) = ℘(z + t) - ℘(t)` of a pointed lattice. -/
noncomputable def translatedX (L : PeriodPair) (t z : ℂ) : ℂ :=
  ℘[L] (z + t) - ℘[L] t

/-- Entry formula for `PeriodPair.translatedX`. -/
@[simp]
theorem translatedX_apply (L : PeriodPair) (t z : ℂ) :
    L.translatedX t z = ℘[L] (z + t) - ℘[L] t := by
  rfl

/-- The translated `y`-coordinate `y(z) = (℘'(z + t) - a₁ x(z)) / 2` of a pointed lattice. -/
noncomputable def translatedY (L : PeriodPair) (t a₁ z : ℂ) : ℂ :=
  (℘'[L] (z + t) - a₁ * L.translatedX t z) / 2

/-- Entry formula for `PeriodPair.translatedY`. -/
@[simp]
theorem translatedY_apply (L : PeriodPair) (t a₁ z : ℂ) :
    L.translatedY t a₁ z = (℘'[L] (z + t) - a₁ * L.translatedX t z) / 2 := by
  rfl

/-- For `z + t ∉ Λ`, `x = L.translatedX t` has derivative `2 y + a₁ x` at `z`. -/
theorem hasDerivAt_translatedX (L : PeriodPair) {t z : ℂ} (a₁ : ℂ) (hzt : z + t ∉ L.lattice) :
    HasDerivAt (L.translatedX t) (2 * L.translatedY t a₁ z + a₁ * L.translatedX t z) z := by
  have hderiv : HasDerivAt (L.translatedX t) (℘'[L] (z + t)) z :=
    L.hasDerivAt_weierstrassP_add_sub hzt
  convert hderiv using 1
  simp only [translatedY_apply]
  ring

/-- For `z + t ∉ Λ`, `x = L.translatedX t` satisfies `x' = 2 y + a₁ x`. -/
theorem deriv_translatedX (L : PeriodPair) {t z : ℂ} (a₁ : ℂ) (hzt : z + t ∉ L.lattice) :
    deriv (L.translatedX t) z = 2 * L.translatedY t a₁ z + a₁ * L.translatedX t z :=
  (L.hasDerivAt_translatedX a₁ hzt).deriv

/-- Under the two normalization equations, `y = L.translatedY t a₁` has derivative
`1 + 3x² - a₁y` off the translated lattice. The point `t` need not be a half-period. -/
theorem hasDerivAt_translatedY (L : PeriodPair) {t z a₁ : ℂ}
    (hg₂ : L.g₂ = 12 * ℘[L] t ^ 2 - 4) (ha₁ : a₁ ^ 2 = 12 * ℘[L] t)
    (hzt : z + t ∉ L.lattice) :
    HasDerivAt (L.translatedY t a₁)
      (1 + 3 * L.translatedX t z ^ 2 - a₁ * L.translatedY t a₁ z) z := by
  have hy := ((L.hasDerivAt_derivWeierstrassP hzt).comp_add_const z t).fun_sub
    ((L.hasDerivAt_translatedX a₁ hzt).const_mul a₁)
  rw [funext (L.translatedY_apply t a₁)]
  convert hy.div_const 2 using 1
  simp only [translatedY_apply, translatedX_apply]
  linear_combination hg₂ / 4 + (℘[L] (z + t) - ℘[L] t) * ha₁ / 2

/-- `L.translatedX t` vanishes at `0`. -/
theorem translatedX_zero (L : PeriodPair) (t : ℂ) : L.translatedX t 0 = 0 := by
  simp

/-- `L.translatedX t` is periodic with respect to `L.lattice`. -/
theorem translatedX_add_coe (L : PeriodPair) (t z : ℂ) (l : L.lattice) :
    L.translatedX t (z + l) = L.translatedX t z := by
  rw [translatedX_apply, translatedX_apply, add_right_comm, L.weierstrassP_add_coe]

/-- `L.translatedY t a₁` is periodic with respect to `L.lattice`. -/
theorem translatedY_add_coe (L : PeriodPair) (t a₁ z : ℂ) (l : L.lattice) :
    L.translatedY t a₁ (z + l) = L.translatedY t a₁ z := by
  rw [translatedY_apply, translatedY_apply, add_right_comm, L.derivWeierstrassP_add_coe,
    L.translatedX_add_coe]

/-- At a half-period `2 * t ∈ Λ`, `℘(-z + t) = ℘(z + t)`. -/
theorem weierstrassP_neg_add_of_two_mul_mem (L : PeriodPair) {t : ℂ}
    (h2t : 2 * t ∈ L.lattice) (z : ℂ) : ℘[L] (-z + t) = ℘[L] (z + t) := by
  rw [show -z + t = -(z + t) + (⟨2 * t, h2t⟩ : L.lattice) by ring,
    L.weierstrassP_add_coe, L.weierstrassP_neg]

/-- At a half-period `2 * t ∈ Λ`, `℘'(-z + t) = -℘'(z + t)`. -/
theorem derivWeierstrassP_neg_add_of_two_mul_mem (L : PeriodPair) {t : ℂ}
    (h2t : 2 * t ∈ L.lattice) (z : ℂ) : ℘'[L] (-z + t) = -℘'[L] (z + t) := by
  rw [show -z + t = -(z + t) + (⟨2 * t, h2t⟩ : L.lattice) by ring,
    L.derivWeierstrassP_add_coe, L.derivWeierstrassP_neg]

/-- The translated coordinate `x = L.translatedX t` takes every value at a point `z` with
`z + t ∉ Λ`. -/
theorem exists_translatedX_eq (L : PeriodPair) (t c : ℂ) :
    ∃ z, z + t ∉ L.lattice ∧ L.translatedX t z = c := by
  obtain ⟨w, hw, hw_eq⟩ := L.exists_weierstrassP_eq (c + ℘[L] t)
  exact ⟨w - t, by simpa using hw, by simp [hw_eq]⟩

/-- At a half-period `2 * t ∈ Λ`, `L.translatedX t` is an even function. -/
theorem translatedX_neg (L : PeriodPair) {t : ℂ} (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.translatedX t (-z) = L.translatedX t z := by
  rw [translatedX_apply, translatedX_apply, L.weierstrassP_neg_add_of_two_mul_mem h2t]

/-- At a half-period `2 * t ∈ Λ`, `y(z) + y(-z) = -a₁ x(z)`. -/
theorem translatedY_add_translatedY_neg (L : PeriodPair) {t : ℂ} (a₁ : ℂ)
    (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.translatedY t a₁ z + L.translatedY t a₁ (-z) = -a₁ * L.translatedX t z := by
  rw [translatedY_apply, translatedY_apply, L.translatedX_neg h2t,
    L.derivWeierstrassP_neg_add_of_two_mul_mem h2t]
  ring

/-- At a half-period `2 * t ∈ Λ`, `L.translatedY t a₁` vanishes at `0`. -/
theorem translatedY_zero (L : PeriodPair) {t : ℂ} (a₁ : ℂ) (h2t : 2 * t ∈ L.lattice) :
    L.translatedY t a₁ 0 = 0 := by
  have h := L.translatedY_add_translatedY_neg a₁ h2t 0
  rw [neg_zero, L.translatedX_zero] at h
  linear_combination h / 2

/-- At a half-period `2 * t ∈ Λ` and `z + t ∉ Λ`, `y(z) - y(-z) = x'(z)`. -/
theorem translatedY_sub_translatedY_neg (L : PeriodPair) {t z : ℂ} (a₁ : ℂ)
    (h2t : 2 * t ∈ L.lattice) (hzt : z + t ∉ L.lattice) :
    L.translatedY t a₁ z - L.translatedY t a₁ (-z) = deriv (L.translatedX t) z := by
  rw [L.deriv_translatedX a₁ hzt]
  linear_combination -L.translatedY_add_translatedY_neg a₁ h2t z

/-- The set of points `w` with `w + t ∉ Λ`, where the translated coordinates are analytic, is
open. -/
theorem isOpen_setOf_add_notMem_lattice (L : PeriodPair) (t : ℂ) :
    IsOpen {w : ℂ | w + t ∉ L.lattice} :=
  L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)

/-- `L.translatedX t` is analytic at every `z` with `z + t ∉ Λ`. -/
theorem analyticAt_translatedX (L : PeriodPair) {t z : ℂ} (hzt : z + t ∉ L.lattice) :
    AnalyticAt ℂ (L.translatedX t) z := by
  have hadd : AnalyticAt ℂ (fun w ↦ w + t) z := analyticAt_id.add analyticAt_const
  exact (AnalyticAt.comp (f := fun w ↦ w + t) (L.analyticOnNhd_weierstrassP (z + t) hzt) hadd).sub
    analyticAt_const

/-- `L.translatedY t a₁` is analytic at every `z` with `z + t ∉ Λ`. -/
theorem analyticAt_translatedY (L : PeriodPair) {t z : ℂ} (a₁ : ℂ) (hzt : z + t ∉ L.lattice) :
    AnalyticAt ℂ (L.translatedY t a₁) z := by
  have hadd : AnalyticAt ℂ (fun w ↦ w + t) z := analyticAt_id.add analyticAt_const
  have h1 : AnalyticAt ℂ (fun w ↦ ℘'[L] (w + t)) z :=
    AnalyticAt.comp (f := fun w ↦ w + t) (L.analyticOnNhd_derivWeierstrassP (z + t) hzt) hadd
  exact (h1.sub (analyticAt_const.mul (L.analyticAt_translatedX hzt))).div_const

/-- For a point `t` of exact order two (`t ∉ Λ`, `2 * t ∈ Λ`), `deriv (L.translatedX t) 0 = 0`. -/
theorem deriv_translatedX_zero (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) : deriv (L.translatedX t) 0 = 0 := by
  rw [L.deriv_translatedX 0 (by simpa using ht), L.translatedY_zero 0 h2t]
  ring

/-- At a half-period normalized by `℘''(t) = 2`, the translated `y`-coordinate has derivative
`1` at `0` for any choice of `a₁`. -/
theorem hasDerivAt_translatedY_zero (L : PeriodPair) {t a₁ : ℂ} (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) (hg₂ : L.g₂ = 12 * ℘[L] t ^ 2 - 4) :
    HasDerivAt (L.translatedY t a₁) 1 0 := by
  have hp : HasDerivAt ℘'[L] 2 (0 + t) := by
    rw [zero_add, ← L.deriv_derivWeierstrassP_eq_two ht hg₂]
    exact (L.hasDerivAt_derivWeierstrassP ht).differentiableAt.hasDerivAt
  have hx := (L.analyticAt_translatedX (z := 0) (by simpa using ht)).differentiableAt.hasDerivAt
  rw [L.deriv_translatedX_zero ht h2t] at hx
  rw [funext (L.translatedY_apply t a₁)]
  convert (((hp.comp_add_const 0 t).fun_sub (hx.const_mul a₁)).div_const 2) using 1
  norm_num

/-- At a half-period `2 * t ∈ Λ`, `x(z) = x(w)` holds off `-t + Λ` if and only if
`z - w ∈ Λ` or `z + w ∈ Λ`. -/
theorem translatedX_eq_translatedX_iff (L : PeriodPair) {t z w : ℂ} (h2t : 2 * t ∈ L.lattice)
    (hz : z + t ∉ L.lattice) (hw : w + t ∉ L.lattice) :
    L.translatedX t z = L.translatedX t w ↔ z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  rw [translatedX_apply, translatedX_apply, sub_left_inj, L.weierstrassP_eq_weierstrassP_iff hz hw]
  have hsub : z + t - (w + t) = z - w := by ring
  have hadd : z + t + (w + t) = (z + w) + 2 * t := by ring
  rw [hsub, hadd, L.lattice.add_mem_iff_left h2t]

/-- For a point `t` of exact order two (`t ∉ Λ`, `2 * t ∈ Λ`), `x(z) = 0` holds off `-t + Λ` if
and only if `z ∈ Λ`. -/
theorem translatedX_eq_zero_iff (L : PeriodPair) {t z : ℂ} (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) (hz : z + t ∉ L.lattice) :
    L.translatedX t z = 0 ↔ z ∈ L.lattice := by
  rw [← L.translatedX_zero t, L.translatedX_eq_translatedX_iff h2t hz (by simpa using ht)]
  simp

end PeriodPair
