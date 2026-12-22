/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod

/-!
# Addition and duplication of the translated theta function at a half-period

Let `Λ` be the lattice of a period pair `L`, `σ = L.reducedSigma` its reduced sigma function and
`t` a point of order two of `ℂ / Λ` (`t ∉ Λ`, `2 t ∈ Λ`). The translated theta function
`θ = L.translatedTheta t`, `θ (z) = exp (-(π / A) conj(t) z) σ (z + t) / σ (t)`, is the normalised
twisted translate of `σ` by `t`. Write `e = ℘ (t)` and `c = 3 e² - g₂ / 4`, which is `℘'' (t) / 2`.
This file transfers the addition and duplication formulas of `σ` to the pair `(θ, σ)`:

* `θ (z)² = (℘ (z) - e) σ (z)²` for `z ∉ Λ` (`PeriodPair.translatedTheta_sq`), and
  `(℘ (z + t) - e) θ (z)² = c σ (z)²` for `z + t ∉ Λ`
  (`PeriodPair.weierstrassP_add_sub_mul_translatedTheta_sq`); so the coordinate
  `x (z) = ℘ (z + t) - e` is `c σ² / θ²`;
* the **addition formula** `θ (z + w) θ (z - w) = θ (z)² θ (w)² - c σ (z)² σ (w)²`
  (`PeriodPair.translatedTheta_add_mul_translatedTheta_sub`), for all `z`, `w`;
* the **duplication formulas** `θ (2 z) = θ (z)⁴ - c σ (z)⁴`
  (`PeriodPair.translatedTheta_two_mul`) and
  `σ (2 z)² = 4 θ (z)² σ (z)² (θ (z)⁴ + 3 e θ (z)² σ (z)² + c σ (z)⁴)`
  (`PeriodPair.reducedSigma_two_mul_sq`), for all `z`; and `σ (2 z)` itself, not only its square:
  `σ (2 z) = c₀⁴ ℘' (z + t) θ (z)⁴`
  (`PeriodPair.reducedSigma_two_mul_eq_mul_translatedTheta_pow_four`, the duplication formula
  `σ (2 z) = -℘' (z) σ (z)⁴` read at `z + t`) and `c σ (2 z) = ℘' (z + t) θ (z)⁴`
  (`PeriodPair.mul_reducedSigma_two_mul`), with `c₀` as below;
* for `c₀ = (T_t σ) (0)`, the twisted translate of `σ` at `0`, so that `T_t σ = c₀ θ`
  (`PeriodPair.twistedTranslate_reducedSigma_eq_smul_translatedTheta`): `c₀ T_t θ = -σ`
  (`PeriodPair.smul_twistedTranslate_translatedTheta`) and `c₀⁴ c = 1`
  (`PeriodPair.twistedTranslate_reducedSigma_zero_pow_four_mul_eq_one`).

So doubling `z ↦ 2 z` acts on the pair `(θ (z)², σ (z)²)` by binary quartic forms: these are the
homogenised duplication formulas of `ℂ / Λ`, with its origin `0`, in the coordinate
`X = θ² / σ² = ℘ - e`, whose pole is at `0`. For a lattice scaled so that `℘'' (t) = 2`, `c = 1`
and `(X, ℘' / 2 - a₁ X / 2)` lies on the curve `y² + a₁ x y = x³ + x` with `a₁² = 12 e`. The
coordinate `x = c / X = c σ² / θ² = ℘ (z + t) - e` is a different function, with its pole at `t`;
`X ↦ c / X` is the translation by `t`, not a change of origin, so in `x` the forms describe
`x (z) ↦ x (2 z)` rather than doubling for the origin `t`. At torsion points the forms drive the
integrality of the values of `θ` and `σ`.

The constant `c` is identified through a second point of order two `u`: evaluating the second
identity at `u` gives `c = (e - ℘ (u)) (e - ℘ (u + t))`, which is `3 e² - g₂ / 4` because the
three values of `℘` at the points of order two are the roots of `4 X³ - g₂ X - g₃`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §I.5 (the sigma function and its addition formula).
* NIST Digital Library of Mathematical Functions, §23.10 (addition and duplication formulas for
  `σ` and `℘`).
* The statements follow `New.CMLattice.theta_sq`, `New.CMLattice.theta_add_mul_theta_sub`,
  `New.CMLattice.theta_two_mul`, `New.CMLattice.sigma_two_mul_sq`,
  `New.CMLattice.sigma_two_mul_eq` and `New.CMLattice.twistedTranslate_t_sigma_zero_pow_four` in
  `Lib/CM/Sigma/ThetaSections.lean` and `Lib/CM/Integrality/Doubling.lean` of the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, there
  for a lattice normalised by `℘'' (t) = 2`.
-/

public section

open Complex TauCeti

namespace PeriodPair

variable (L : PeriodPair) {t : ℂ}

/-! ### Translation by a half-period -/

/-- Translating `σ` by the period `2 t` of a half-period `t ∉ Λ`. -/
private theorem reducedSigma_add_two_mul (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.reducedSigma (z + 2 * t) =
      -(exp ((ZLattice.sigmaSignData L.lattice).form t z) *
        exp ((ZLattice.sigmaSignData L.lattice).form t t)) ^ 2 * L.reducedSigma z := by
  have h := L.reducedSigma_add_coe_of_div_two_notMem z (l := ⟨2 * t, h2t⟩) (by simpa using ht)
  rw [h, ← exp_add, ← exp_natCast_mul]
  simp only [ZLattice.form_sigmaSignData_apply, map_mul, map_ofNat]
  congr 3
  push_cast
  ring

/-- `σ (z + t) = exp ((π / A) conj(t) z) σ (t) θ (z)` for `t ∉ Λ`. -/
private theorem reducedSigma_add_eq_mul_translatedTheta (ht : t ∉ L.lattice) (z : ℂ) :
    L.reducedSigma (z + t) = exp ((ZLattice.sigmaSignData L.lattice).form t z) *
      L.reducedSigma t * L.translatedTheta t z := by
  have hσ : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  rw [translatedTheta_def, exp_neg]
  field_simp

/-- `θ (z + t) = -exp ((π / A) conj(t) z) exp ((π / A) |t|²) σ (z) / σ (t)` at a half-period
`t ∉ Λ`. -/
private theorem translatedTheta_add_self (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.translatedTheta t (z + t) =
      -(exp ((ZLattice.sigmaSignData L.lattice).form t z) *
        exp ((ZLattice.sigmaSignData L.lattice).form t t) * L.reducedSigma z /
          L.reducedSigma t) := by
  have hσ : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  rw [translatedTheta_def, add_assoc, ← two_mul, L.reducedSigma_add_two_mul ht h2t, map_add,
    exp_neg, exp_add]
  field_simp

/-- **`c₀ T_t θ = -σ`.** At a half-period `t ∉ Λ`, the twisted translate by `t` of the translated
theta function is `-σ`, up to the factor `c₀ = (T_t σ) (0)`: indeed `c₀ T_t θ = T_t (T_t σ)` is
the twisted translate of `σ` by the period `2 t`, on which `σ` has the sign `-1`. -/
theorem smul_twistedTranslate_translatedTheta (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0 •
        (ZLattice.sigmaSignData L.lattice).twistedTranslate t (L.translatedTheta t) =
      -L.reducedSigma := by
  have hsign : (ZLattice.sigmaSignData L.lattice).semichar ⟨2 * t, h2t⟩ = -1 := by
    rw [ZLattice.semichar_sigmaSignData]
    exact ZLattice.sigmaSign_of_div_two_notMem (by simpa using ht)
  have h := AppellHumbertData.twistedTranslate_eq_smul_of_mem_thetaSpace
    L.reducedSigma_mem_thetaSpace_sigmaSignData ⟨2 * t, h2t⟩
  rw [hsign] at h
  rw [← map_smul, ← L.twistedTranslate_reducedSigma_eq_smul_translatedTheta ht,
    AppellHumbertData.twistedTranslate_twistedTranslate, AppellHumbertData.riemannForm_self,
    ← two_mul]
  simpa using h

/-- At a half-period `t ∉ Λ`,
`T_u σ = -((T_t σ) (0) * exp (-π i E (u, t))) • T_(u + t) θ` for all `u : ℂ`. -/
theorem twistedTranslate_reducedSigma (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (u : ℂ) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate u L.reducedSigma =
      -((ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0 *
          exp (-(Real.pi * I * (ZLattice.sigmaSignData L.lattice).riemannForm u t))) •
        (ZLattice.sigmaSignData L.lattice).twistedTranslate (u + t) (L.translatedTheta t) := by
  have h := congrArg ((ZLattice.sigmaSignData L.lattice).twistedTranslate u)
    (L.smul_twistedTranslate_translatedTheta ht h2t)
  rw [map_neg, map_smul, AppellHumbertData.twistedTranslate_twistedTranslate, smul_smul] at h
  rw [← neg_neg ((ZLattice.sigmaSignData L.lattice).twistedTranslate u L.reducedSigma), ← h,
    neg_smul]

/-! ### The squares of `θ` and `σ` -/

/-- **`θ² = (℘ - ℘ (t)) σ²`.** At a half-period `t ∉ Λ`, `θ (z)² = (℘ (z) - ℘ (t)) σ (z)²` for
every `z ∉ Λ`. This is the addition formula of `σ` at the pair `(z, t)`. -/
theorem translatedTheta_sq (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) {z : ℂ}
    (hz : z ∉ L.lattice) :
    L.translatedTheta t z ^ 2 = (℘[L] z - ℘[L] t) * L.reducedSigma z ^ 2 := by
  have hσ : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  have hadd := L.reducedSigma_add_mul_reducedSigma_sub hz ht
  have hshift := L.reducedSigma_add_two_mul ht h2t (z - t)
  rw [two_mul, sub_add_add_cancel, map_sub, exp_sub,
    div_mul_cancel₀ _ (exp_ne_zero _)] at hshift
  rw [translatedTheta_def, exp_neg]
  field_simp
  linear_combination L.reducedSigma (z + t) * hshift -
    exp ((ZLattice.sigmaSignData L.lattice).form t z) ^ 2 * hadd

/-- The relation `(℘ (z + t) - ℘ (t)) θ (z)² σ (t)⁴ = exp ((π / A) |t|²)² σ (z)²`, the square of
`θ` at `z + t` rewritten through the translation by `t`. -/
private theorem weierstrassP_add_sub_mul_translatedTheta_sq_mul (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    (℘[L] (z + t) - ℘[L] t) * L.translatedTheta t z ^ 2 * L.reducedSigma t ^ 4 =
      exp ((ZLattice.sigmaSignData L.lattice).form t t) ^ 2 * L.reducedSigma z ^ 2 := by
  have hσ : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  have h := L.translatedTheta_sq ht h2t hzt
  rw [L.translatedTheta_add_self ht h2t, L.reducedSigma_add_eq_mul_translatedTheta ht] at h
  field_simp at h
  linear_combination -h

/-- The constant `exp ((π / A) |t|²)²` is `(3 ℘ (t)² - g₂ / 4) σ (t)⁴`: evaluate the previous
relation at a second point of order two `u`, where `℘ (u + t)` is the third root of
`4 X³ - g₂ X - g₃`. -/
private theorem exp_form_self_sq (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) :
    exp ((ZLattice.sigmaSignData L.lattice).form t t) ^ 2 =
      (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma t ^ 4 := by
  obtain ⟨u, hu, h2u, hut⟩ := L.exists_notMem_two_mul_mem_sub_notMem t
  have hσu : L.reducedSigma u ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp hu
  have hut' : u + t ∉ L.lattice := L.add_notMem_lattice_of_sub_notMem h2t hut
  have htu : t - u ∉ L.lattice := fun h ↦ hut (by simpa using neg_mem h)
  have h2ut : 2 * (u + t) ∈ L.lattice := by rw [mul_add]; exact add_mem h2u h2t
  have h₁₃ : t - (u + t) ∉ L.lattice := fun h ↦ hu (by simpa using neg_mem h)
  have h₂₃ : u - (u + t) ∉ L.lattice := fun h ↦ ht (by simpa using neg_mem h)
  have hc := L.deriv_derivWeierstrassP_eq_mul ht hu hut' h2t h2u h2ut htu h₁₃ h₂₃
  rw [L.deriv_derivWeierstrassP ht] at hc
  have h := L.weierstrassP_add_sub_mul_translatedTheta_sq_mul ht h2t hut'
  rw [L.translatedTheta_sq ht h2t hu] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hσu)
  linear_combination -h - L.reducedSigma u ^ 2 * L.reducedSigma t ^ 4 * hc / 2

/-- **`c₀⁴ (3 ℘ (t)² - g₂ / 4) = 1`.** At a half-period `t ∉ Λ`, the fourth power of
`c₀ = (T_t σ) (0)` is the inverse of `3 ℘ (t)² - g₂ / 4 = ℘'' (t) / 2`. -/
theorem twistedTranslate_reducedSigma_zero_pow_four_mul_eq_one (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0 ^ 4 *
      (3 * ℘[L] t ^ 2 - L.g₂ / 4) = 1 := by
  have h := L.exp_form_self_sq ht h2t
  rw [← add_halves ((ZLattice.sigmaSignData L.lattice).form t t), exp_add] at h
  simp only [AppellHumbertData.twistedTranslate_apply, map_zero, zero_add, exp_neg]
  field_simp
  linear_combination -4 * h

/-- **`(℘ (z + t) - ℘ (t)) θ² = (3 ℘ (t)² - g₂ / 4) σ²`.** At a half-period `t ∉ Λ`, the
coordinate `x (z) = ℘ (z + t) - ℘ (t)` satisfies `x (z) θ (z)² = (3 ℘ (t)² - g₂ / 4) σ (z)²` for
every `z` with `z + t ∉ Λ`. -/
theorem weierstrassP_add_sub_mul_translatedTheta_sq (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice)
    {z : ℂ} (hzt : z + t ∉ L.lattice) :
    (℘[L] (z + t) - ℘[L] t) * L.translatedTheta t z ^ 2 =
      (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma z ^ 2 := by
  have hσ : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  apply mul_left_cancel₀ (pow_ne_zero 4 hσ)
  linear_combination L.weierstrassP_add_sub_mul_translatedTheta_sq_mul ht h2t hzt +
    L.reducedSigma z ^ 2 * L.exp_form_self_sq ht h2t

/-! ### Addition and duplication -/

/-- The addition formula off the exceptional sets, from the addition formula of `σ` at
`(z + t, w)`. -/
private theorem translatedTheta_add_mul_translatedTheta_sub_of_notMem (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) {z w : ℂ} (hzt : z + t ∉ L.lattice) (hw : w ∉ L.lattice) :
    L.translatedTheta t (z + w) * L.translatedTheta t (z - w) =
      L.translatedTheta t z ^ 2 * L.translatedTheta t w ^ 2 -
        (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma z ^ 2 * L.reducedSigma w ^ 2 := by
  have hσ : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  have hadd := L.reducedSigma_add_mul_reducedSigma_sub hzt hw
  rw [L.reducedSigma_add_eq_mul_translatedTheta ht] at hadd
  have hθw := L.translatedTheta_sq ht h2t hw
  have hx := L.weierstrassP_add_sub_mul_translatedTheta_sq ht h2t hzt
  rw [translatedTheta_def, translatedTheta_def, add_right_comm, sub_add_eq_add_sub, map_add,
    map_sub, exp_neg, exp_neg, exp_add, exp_sub]
  field_simp
  linear_combination 4 * hadd - 4 *
    exp ((ZLattice.sigmaSignData L.lattice).form t z) ^ 2 * L.reducedSigma t ^ 2 *
      (L.translatedTheta t z ^ 2 * hθw + L.reducedSigma w ^ 2 * hx)

/-- **The addition formula of the translated theta function.** At a half-period `t ∉ Λ`,
`θ (z + w) θ (z - w) = θ (z)² θ (w)² - (3 ℘ (t)² - g₂ / 4) σ (z)² σ (w)²` for all `z`, `w`. -/
theorem translatedTheta_add_mul_translatedTheta_sub (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) (z w : ℂ) :
    L.translatedTheta t (z + w) * L.translatedTheta t (z - w) =
      L.translatedTheta t z ^ 2 * L.translatedTheta t w ^ 2 -
        (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma z ^ 2 * L.reducedSigma w ^ 2 := by
  have hθ := (L.differentiable_translatedTheta t).continuous
  have hσ := L.differentiable_reducedSigma.continuous
  -- first for `z + t ∉ Λ` and all `w`, by continuity in `w`
  have hz {z : ℂ} (hzt : z + t ∉ L.lattice) (w : ℂ) :
      L.translatedTheta t (z + w) * L.translatedTheta t (z - w) =
        L.translatedTheta t z ^ 2 * L.translatedTheta t w ^ 2 -
          (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma z ^ 2 * L.reducedSigma w ^ 2 :=
    congrFun (L.eq_of_eqOn_compl_lattice (by fun_prop) (by fun_prop)
      fun _ hw ↦ L.translatedTheta_add_mul_translatedTheta_sub_of_notMem ht h2t hzt hw) w
  -- then for all `z`, by continuity in `z`
  have h := congrFun (L.eq_of_eqOn_compl_lattice
    (f := fun x ↦ L.translatedTheta t (x - t + w) * L.translatedTheta t (x - t - w))
    (g := fun x ↦ L.translatedTheta t (x - t) ^ 2 * L.translatedTheta t w ^ 2 -
      (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma (x - t) ^ 2 * L.reducedSigma w ^ 2)
    (by fun_prop) (by fun_prop) fun x hx ↦ hz (by simpa using hx) w) (z + t)
  simpa using h

/-- **The duplication formula of the translated theta function.** At a half-period `t ∉ Λ`,
`θ (2 z) = θ (z)⁴ - (3 ℘ (t)² - g₂ / 4) σ (z)⁴` for every `z`. -/
theorem translatedTheta_two_mul (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.translatedTheta t (2 * z) =
      L.translatedTheta t z ^ 4 - (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma z ^ 4 := by
  have h := L.translatedTheta_add_mul_translatedTheta_sub ht h2t z z
  rw [sub_self, L.translatedTheta_zero ht, mul_one, ← two_mul] at h
  linear_combination h

/-- **The duplication formula of `σ` in terms of `θ`.** At a half-period `t ∉ Λ`,
`σ (2 z)² = 4 θ (z)² σ (z)² (θ (z)⁴ + 3 ℘ (t) θ (z)² σ (z)² + (3 ℘ (t)² - g₂ / 4) σ (z)⁴)` for
every `z`. -/
theorem reducedSigma_two_mul_sq (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.reducedSigma (2 * z) ^ 2 =
      4 * L.translatedTheta t z ^ 2 * L.reducedSigma z ^ 2 *
        (L.translatedTheta t z ^ 4 + 3 * ℘[L] t * L.translatedTheta t z ^ 2 * L.reducedSigma z ^ 2 +
          (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma z ^ 4) := by
  rw [L.reducedSigma_two_mul]
  by_cases hz : z ∈ L.lattice
  · simp [L.reducedSigma_eq_zero_iff.mpr hz]
  have hθ := L.translatedTheta_sq ht h2t hz
  have hθ4 : L.translatedTheta t z ^ 4 = ((℘[L] z - ℘[L] t) * L.reducedSigma z ^ 2) ^ 2 := by
    rw [← hθ, ← pow_mul]
  rw [hθ4, hθ]
  linear_combination L.reducedSigma z ^ 8 * (L.derivWeierstrassP_sq z hz +
    L.weierstrassP_cubic_eq_zero ht h2t)

/-- **The duplication formula of `σ` in terms of `θ`.** At a half-period `t ∉ Λ`, with
`c₀ = (T_t σ) (0)`, `σ (2 z) = c₀⁴ ℘' (z + t) θ (z)⁴` for every `z`. -/
theorem reducedSigma_two_mul_eq_mul_translatedTheta_pow_four (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.reducedSigma (2 * z) =
      (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0 ^ 4 *
        ℘'[L] (z + t) * L.translatedTheta t z ^ 4 := by
  -- the transformation law of `σ` for the period `2 t`, at the point `2 z`
  have hper := L.reducedSigma_add_two_mul ht h2t (2 * z)
  have hF : (ZLattice.sigmaSignData L.lattice).form t (2 * z) =
      2 * (ZLattice.sigmaSignData L.lattice).form t z := by
    simp only [ZLattice.form_sigmaSignData_apply]
    ring
  rw [hF, two_mul ((ZLattice.sigmaSignData L.lattice).form t z), exp_add] at hper
  -- `exp (G)² = (3 ℘ (t)² - g₂ / 4) σ (t)⁴` and `c₀⁴ (3 ℘ (t)² - g₂ / 4) = 1`
  have hG := L.exp_form_self_sq ht h2t
  have hc := L.twistedTranslate_reducedSigma_zero_pow_four_mul_eq_one ht h2t
  -- the duplication formula of `σ` at `z + t`
  have hdup := L.reducedSigma_two_mul (z + t)
  rw [mul_add, hper, L.reducedSigma_add_eq_mul_translatedTheta ht z] at hdup
  set F := (ZLattice.sigmaSignData L.lattice).form t z
  set G := (ZLattice.sigmaSignData L.lattice).form t t
  set c₀ := (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 (exp_ne_zero F))
    (pow_ne_zero 2 (exp_ne_zero G)))
  linear_combination -hdup - exp F ^ 4 * ℘'[L] (z + t) * L.translatedTheta t z ^ 4 *
    (c₀ ^ 4 * hG + L.reducedSigma t ^ 4 * hc)

/-- **The duplication formula of `σ` without `c₀`.** At a half-period `t ∉ Λ`,
`(3 ℘ (t)² - g₂ / 4) σ (2 z) = ℘' (z + t) θ (z)⁴` for every `z`. -/
theorem mul_reducedSigma_two_mul (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma (2 * z) =
      ℘'[L] (z + t) * L.translatedTheta t z ^ 4 := by
  rw [L.reducedSigma_two_mul_eq_mul_translatedTheta_pow_four ht h2t]
  linear_combination ℘'[L] (z + t) * L.translatedTheta t z ^ 4 *
    L.twistedTranslate_reducedSigma_zero_pow_four_mul_eq_one ht h2t

end PeriodPair
