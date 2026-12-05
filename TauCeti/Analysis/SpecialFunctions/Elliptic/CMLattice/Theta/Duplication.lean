/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Addition
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod

/-!
# Addition and duplication of `θ` and `σ` for a normalised pointed lattice

Let `(Λ, t, a₁)` be a normalised pointed lattice (`PeriodPair.IsNormalizedPointed`): `t` is a
point of order two, `g₂ = 12 ℘ (t)² - 4` and `a₁² = 12 ℘ (t)`. The first normalisation says that
the constant `3 ℘ (t)² - g₂ / 4 = ℘'' (t) / 2` of the addition formulas of the translated theta
function `θ = L.translatedTheta t` is `1`
(`PeriodPair.IsNormalizedPointed.three_mul_weierstrassP_sq_sub_g₂_div_four`), and the second turns
`12 ℘ (t)` into `a₁²`. So, with `σ = L.reducedSigma`, `c₀ = (T_t σ) (0)` and
`x (z) = ℘ (z + t) - ℘ (t)`:

* `c₀⁴ = 1` (`PeriodPair.IsNormalizedPointed.twistedTranslate_reducedSigma_zero_pow_four`);
* `σ (z)² = x (z) θ (z)²` for `z + t ∉ Λ`
  (`PeriodPair.IsNormalizedPointed.reducedSigma_sq_eq_mul_translatedTheta_sq`);
* `θ (z + w) θ (z - w) = θ (z)² θ (w)² - σ (z)² σ (w)²`
  (`PeriodPair.IsNormalizedPointed.translatedTheta_add_mul_translatedTheta_sub`);
* `θ (2 z) = θ (z)⁴ - σ (z)⁴` (`PeriodPair.IsNormalizedPointed.translatedTheta_two_mul`);
* `σ (2 z)² = θ (z)² σ (z)² (4 θ (z)⁴ + a₁² θ (z)² σ (z)² + 4 σ (z)⁴)`
  (`PeriodPair.IsNormalizedPointed.reducedSigma_two_mul_sq`).

The last two say that doubling maps `(θ (z)², σ (z)²)` to `(θ (2 z)², σ (2 z)²)` through the
binary quartic forms `((w₀² - w₁²)², w₀ w₁ (4 w₀² + a₁² w₀ w₁ + 4 w₁²))`, the homogenised
duplication formulas of the curve `y² + a₁ x y = x³ + x`.

The file also defines the entire degree-three cubic section
`G (z) = σ (z) (σ' (z) θ (z) - σ (z) (θ' (z) + (a₁ / 2) θ (z)))` (`PeriodPair.cubicSection`),
proves that `G` is entire (`PeriodPair.differentiable_cubicSection`) and nonvanishing at `-t`
(`PeriodPair.cubicSection_neg_self_ne_zero`), identifies `G = y θ³` away from `z + t ∈ Λ`
(`PeriodPair.IsNormalizedPointed.cubicSection_eq_mul_translatedTheta_cube`), proves the homogeneous
curve equation `G² + a₁ σ² θ G = σ⁶ + σ² θ⁴` (`PeriodPair.IsNormalizedPointed.cubicSection_sq_add`),
and shows that `G` lies in the degree-three theta space of `θ`
(`PeriodPair.IsNormalizedPointed.cubicSection_mem_thetaSpace`).

## References

* The statements follow `New.CMLattice.twistedTranslate_t_sigma_zero_pow_four`,
  `New.CMLattice.theta_add_mul_theta_sub`, `New.CMLattice.theta_two_mul`,
  `New.CMLattice.sigma_two_mul_sq`, `New.CMLattice.translatedYThetaCube`,
  `New.CMLattice.translatedYThetaCube_eq_translatedY_mul_theta_cube`,
  `New.CMLattice.translatedYThetaCube_sq_add`, `New.CMLattice.monomialSection_mem`, and
  `New.CMLattice.monomialSection_neg_t_ne_zero` in `Lib/CM/Sigma/ThetaSections.lean` and
  `Lib/CM/Integrality/Doubling.lean` of the folder `grh` of https://github.com/lsernau/grh-lean at
  commit 72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace PeriodPair

namespace IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ}

/-- For a normalised pointed lattice, `c₀ = (T_t σ) (0)` satisfies `c₀⁴ = 1`. -/
theorem twistedTranslate_reducedSigma_zero_pow_four (h : L.IsNormalizedPointed t a₁) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0 ^ 4 = 1 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four] using
    L.twistedTranslate_reducedSigma_zero_pow_four_mul_eq_one h.notMem h.two_mul_mem

/-- For a normalised pointed lattice, `σ (z)² = (℘ (z + t) - ℘ (t)) θ (z)²` for `z + t ∉ Λ`. -/
theorem reducedSigma_sq_eq_mul_translatedTheta_sq (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    L.reducedSigma z ^ 2 = (℘[L] (z + t) - ℘[L] t) * L.translatedTheta t z ^ 2 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four] using
    (L.weierstrassP_add_sub_mul_translatedTheta_sq h.notMem h.two_mul_mem hzt).symm

/-- **Addition formula** for a normalised pointed lattice:
`θ (z + w) θ (z - w) = θ (z)² θ (w)² - σ (z)² σ (w)²`. -/
theorem translatedTheta_add_mul_translatedTheta_sub (h : L.IsNormalizedPointed t a₁) (z w : ℂ) :
    L.translatedTheta t (z + w) * L.translatedTheta t (z - w) =
      L.translatedTheta t z ^ 2 * L.translatedTheta t w ^ 2 -
        L.reducedSigma z ^ 2 * L.reducedSigma w ^ 2 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four, mul_assoc] using
    L.translatedTheta_add_mul_translatedTheta_sub h.notMem h.two_mul_mem z w

/-- **Duplication formula for `θ`** for a normalised pointed lattice:
`θ (2 z) = θ (z)⁴ - σ (z)⁴`. -/
theorem translatedTheta_two_mul (h : L.IsNormalizedPointed t a₁) (z : ℂ) :
    L.translatedTheta t (2 * z) = L.translatedTheta t z ^ 4 - L.reducedSigma z ^ 4 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four] using
    L.translatedTheta_two_mul h.notMem h.two_mul_mem z

/-- **Duplication formula for `σ`** for a normalised pointed lattice:
`σ (2 z)² = θ (z)² σ (z)² (4 θ (z)⁴ + a₁² θ (z)² σ (z)² + 4 σ (z)⁴)`. -/
theorem reducedSigma_two_mul_sq (h : L.IsNormalizedPointed t a₁) (z : ℂ) :
    L.reducedSigma (2 * z) ^ 2 =
      L.translatedTheta t z ^ 2 * L.reducedSigma z ^ 2 *
        (4 * L.translatedTheta t z ^ 4 + a₁ ^ 2 * L.translatedTheta t z ^ 2 * L.reducedSigma z ^ 2 +
          4 * L.reducedSigma z ^ 4) := by
  rw [L.reducedSigma_two_mul_sq h.notMem h.two_mul_mem z,
    h.three_mul_weierstrassP_sq_sub_g₂_div_four, h.a₁_sq]
  ring

end IsNormalizedPointed

/-! ### Cubic section -/

/-- The entire degree-three section
`G (z) = σ (z) (σ' (z) θ (z) - σ (z) (θ' (z) + (a₁ / 2) θ (z)))`, which equals `y (z) θ (z)³` away
from `z + t ∈ Λ` for a normalised pointed lattice. -/
noncomputable def cubicSection (L : PeriodPair) (t a₁ z : ℂ) : ℂ :=
  L.reducedSigma z *
    (deriv L.reducedSigma z * L.translatedTheta t z -
      L.reducedSigma z * (deriv (L.translatedTheta t) z + a₁ / 2 * L.translatedTheta t z))

/-- Unfolding `PeriodPair.cubicSection`. -/
@[simp]
theorem cubicSection_apply (L : PeriodPair) (t a₁ z : ℂ) :
    L.cubicSection t a₁ z = L.reducedSigma z *
      (deriv L.reducedSigma z * L.translatedTheta t z -
        L.reducedSigma z * (deriv (L.translatedTheta t) z + a₁ / 2 * L.translatedTheta t z)) := by
  rfl

/-- `PeriodPair.cubicSection` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_cubicSection (L : PeriodPair) (t a₁ : ℂ) :
    Differentiable ℂ (L.cubicSection t a₁) := by
  have : Differentiable ℂ (deriv L.reducedSigma) :=
    differentiableOn_univ.mp
      ((L.differentiable_reducedSigma.differentiableOn.analyticOnNhd
        isOpen_univ).deriv.differentiableOn)
  have : Differentiable ℂ (deriv (L.translatedTheta t)) :=
    differentiableOn_univ.mp
      (((L.differentiable_translatedTheta t).differentiableOn.analyticOnNhd
        isOpen_univ).deriv.differentiableOn)
  change Differentiable ℂ fun z ↦ L.reducedSigma z *
    (deriv L.reducedSigma z * L.translatedTheta t z -
      L.reducedSigma z * (deriv (L.translatedTheta t) z + a₁ / 2 * L.translatedTheta t z))
  fun_prop

/-- For `t ∉ Λ`, `PeriodPair.cubicSection L t a₁` does not vanish at `-t`. -/
theorem cubicSection_neg_self_ne_zero (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice) (a₁ : ℂ) :
    L.cubicSection t a₁ (-t) ≠ 0 := by
  have hσt : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  have hθnt : L.translatedTheta t (-t) = 0 :=
    (L.translatedTheta_eq_zero_iff ht).mpr (by simp)
  have hexp : HasDerivAt (fun w ↦ Complex.exp (-((ZLattice.sigmaSignData L.lattice).form t w)))
      (Complex.exp (-((ZLattice.sigmaSignData L.lattice).form t (-t))) *
        deriv (fun w ↦ -((ZLattice.sigmaSignData L.lattice).form t w)) (-t)) (-t) :=
    ((((ZLattice.sigmaSignData L.lattice).form t).differentiableAt.neg).hasDerivAt).cexp
  have hσd : HasDerivAt (fun w ↦ L.reducedSigma (w + t)) 1 (-t) :=
    (neg_add_cancel t ▸ L.hasDerivAt_reducedSigma_zero).comp_add_const (-t) t
  have hθd : HasDerivAt (L.translatedTheta t)
      (Complex.exp (-((ZLattice.sigmaSignData L.lattice).form t (-t))) / L.reducedSigma t)
      (-t) := by
    have hmul := (hexp.mul hσd).div_const (L.reducedSigma t)
    convert hmul using 1
    · exact funext fun w ↦ by rw [L.translatedTheta_def, Pi.mul_apply, mul_div_assoc]
    · simp [neg_add_cancel]
  rw [cubicSection_apply, hθnt, hθd.deriv]
  simp [hσt, Complex.exp_ne_zero]

namespace IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ}

/-- For `z + t ∉ Λ`, `G (z) = ((℘' (z + t) - a₁ (℘ (z + t) - ℘ (t))) / 2) θ (z)³`. -/
theorem cubicSection_eq_mul_translatedTheta_cube (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    L.cubicSection t a₁ z =
      ((℘'[L] (z + t) - a₁ * (℘[L] (z + t) - ℘[L] t)) / 2) * L.translatedTheta t z ^ 3 := by
  have hopen : IsOpen {w : ℂ | w + t ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
  have hdiff : deriv (fun w ↦ L.reducedSigma w ^ 2) z =
      deriv (fun w ↦ (℘[L] (w + t) - ℘[L] t) * L.translatedTheta t w ^ 2) z :=
    Filter.EventuallyEq.deriv_eq <| Filter.eventually_of_mem (hopen.mem_nhds hzt) fun w hw ↦
      h.reducedSigma_sq_eq_mul_translatedTheta_sq hw
  have hσd : HasDerivAt (fun w ↦ L.reducedSigma w ^ 2)
      (2 * L.reducedSigma z * deriv L.reducedSigma z) z := by
    simpa [mul_comm, mul_left_comm] using (L.differentiable_reducedSigma z).hasDerivAt.fun_pow 2
  have hxd : HasDerivAt (fun w ↦ ℘[L] (w + t) - ℘[L] t) (℘'[L] (z + t)) z :=
    ((L.hasDerivAt_weierstrassP hzt).comp_add_const z t).sub_const (℘[L] t)
  have hθd : HasDerivAt (fun w ↦ L.translatedTheta t w ^ 2)
      (2 * L.translatedTheta t z * deriv (L.translatedTheta t) z) z := by
    simpa [mul_comm, mul_left_comm] using
      ((L.differentiable_translatedTheta t) z).hasDerivAt.fun_pow 2
  rw [hσd.deriv, (hxd.fun_mul hθd).deriv] at hdiff
  rw [cubicSection_apply]
  linear_combination L.translatedTheta t z / 2 * hdiff -
    (deriv (L.translatedTheta t) z + a₁ / 2 * L.translatedTheta t z) *
      h.reducedSigma_sq_eq_mul_translatedTheta_sq hzt

/-- Everywhere on `ℂ`, `G = L.cubicSection t a₁` satisfies the homogeneous curve equation
`G² + a₁ σ² θ G = σ⁶ + σ² θ⁴`. -/
theorem cubicSection_sq_add (h : L.IsNormalizedPointed t a₁) (z : ℂ) :
    L.cubicSection t a₁ z ^ 2 +
        a₁ * L.reducedSigma z ^ 2 * L.translatedTheta t z * L.cubicSection t a₁ z =
      L.reducedSigma z ^ 6 + L.reducedSigma z ^ 2 * L.translatedTheta t z ^ 4 := by
  have hdense : Dense {w : ℂ | w + t ∉ L.lattice} :=
    (L.countable_lattice.preimage (add_left_injective t)).dense_compl ℝ
  have : Continuous (L.cubicSection t a₁) := (L.differentiable_cubicSection t a₁).continuous
  have : Continuous L.reducedSigma := L.differentiable_reducedSigma.continuous
  have : Continuous (L.translatedTheta t) := (L.differentiable_translatedTheta t).continuous
  have h1c : Continuous (fun w ↦ L.cubicSection t a₁ w ^ 2 +
      a₁ * L.reducedSigma w ^ 2 * L.translatedTheta t w * L.cubicSection t a₁ w) := by fun_prop
  have h2c : Continuous (fun w ↦ L.reducedSigma w ^ 6 +
      L.reducedSigma w ^ 2 * L.translatedTheta t w ^ 4) := by fun_prop
  refine congrFun (h1c.ext_on hdense h2c fun w hw ↦ ?_) z
  dsimp only
  have hcub : ((℘'[L] (w + t) - a₁ * (℘[L] (w + t) - ℘[L] t)) / 2) ^ 2 +
      a₁ * (℘[L] (w + t) - ℘[L] t) * ((℘'[L] (w + t) - a₁ * (℘[L] (w + t) - ℘[L] t)) / 2) =
      (℘[L] (w + t) - ℘[L] t) ^ 3 + (℘[L] (w + t) - ℘[L] t) := by
    linear_combination (L.derivWeierstrassP_sq (w + t) hw +
      L.weierstrassP_cubic_eq_zero h.notMem h.two_mul_mem -
      (℘[L] (w + t) - ℘[L] t) * h.g₂_eq - (℘[L] (w + t) - ℘[L] t) ^ 2 * h.a₁_sq) / 4
  rw [show L.reducedSigma w ^ 6 = (L.reducedSigma w ^ 2) ^ 3 by ring,
    h.reducedSigma_sq_eq_mul_translatedTheta_sq hw, h.cubicSection_eq_mul_translatedTheta_cube hw]
  linear_combination L.translatedTheta t w ^ 6 * hcub

/-- For a normalised pointed lattice, `G = L.cubicSection t a₁` lies in the degree-three theta
space of `θ = L.translatedTheta t`. -/
theorem cubicSection_mem_thetaSpace (h : L.IsNormalizedPointed t a₁) :
    L.cubicSection t a₁ ∈
      (3 • (ZLattice.sigmaSignData L.lattice +
        TauCeti.AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace := by
  set Dθ := ZLattice.sigmaSignData L.lattice +
    TauCeti.AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)
  refine (TauCeti.AppellHumbertData.mem_thetaSpace_iff _).mpr
    ⟨L.differentiable_cubicSection t a₁, fun l z ↦ ?_⟩
  have hdense : Dense {w : ℂ | w + t ∉ L.lattice} :=
    (L.countable_lattice.preimage (add_left_injective t)).dense_compl ℝ
  have : Continuous (L.cubicSection t a₁) := (L.differentiable_cubicSection t a₁).continuous
  have h1c : Continuous fun w ↦ L.cubicSection t a₁ (w + l) := by fun_prop
  have h2c : Continuous fun w ↦ (3 • Dθ).factor l w * L.cubicSection t a₁ w := by
    have : Continuous fun w ↦ (3 • Dθ).factor l w := by
      simp only [TauCeti.AppellHumbertData.factor_def]
      fun_prop
    fun_prop
  refine congrFun (h1c.ext_on hdense h2c fun w hw ↦ ?_) z
  dsimp only
  have hwl : w + l + t ∉ L.lattice := by
    rw [add_right_comm]
    exact fun hmem ↦ hw (by simpa using sub_mem hmem l.property)
  have hθ3 := TauCeti.AppellHumbertData.apply_add_of_mem_thetaSpace
    (TauCeti.AppellHumbertData.pow_mem_thetaSpace_nsmul (L.translatedTheta_mem_thetaSpace t) 3) l w
  rw [h.cubicSection_eq_mul_translatedTheta_cube hwl,
    h.cubicSection_eq_mul_translatedTheta_cube hw, add_right_comm w (l : ℂ) t,
    L.weierstrassP_add_coe, L.derivWeierstrassP_add_coe]
  simp only [Pi.pow_apply] at hθ3
  rw [hθ3]
  ring

end IsNormalizedPointed

end PeriodPair
