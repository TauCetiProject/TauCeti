/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Duplication
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod

/-!
# The cubic section `y θ³` for a normalised pointed lattice

Let `(Λ, t, a₁)` be a normalised pointed lattice (`PeriodPair.IsNormalizedPointed`), and write
`σ = L.reducedSigma`, `θ = L.translatedTheta t`, `x (z) = ℘ (z + t) - ℘ (t)` and
`y (z) = (℘' (z + t) - a₁ x (z)) / 2`, so that `(x (z), y (z))` lies on the curve
`y² + a₁ x y = x³ + x` for `z + t ∉ Λ`.

This file defines the entire degree-three section
`G (z) = σ (z) (σ' (z) θ (z) - σ (z) (θ' (z) + (a₁ / 2) θ (z)))` (`PeriodPair.cubicSection`) and
proves:

* `G` is entire (`PeriodPair.differentiable_cubicSection`) and does not vanish at `-t`
  (`PeriodPair.cubicSection_neg_self_ne_zero`);
* `G = y θ³` away from `z + t ∈ Λ`
  (`PeriodPair.IsNormalizedPointed.cubicSection_eq_mul_translatedTheta_cube`);
* the homogeneous curve equation `G² + a₁ σ² θ G = σ⁶ + σ² θ⁴` on all of `ℂ`
  (`PeriodPair.IsNormalizedPointed.cubicSection_sq_add`);
* `G` lies in the degree-three theta space of `θ`
  (`PeriodPair.IsNormalizedPointed.cubicSection_mem_thetaSpace`).

## References

* The statements follow `New.CMLattice.translatedYThetaCube`,
  `New.CMLattice.translatedYThetaCube_eq_translatedY_mul_theta_cube`,
  `New.CMLattice.translatedYThetaCube_sq_add`, `New.CMLattice.monomialSection_mem`, and
  `New.CMLattice.monomialSection_neg_t_ne_zero` in `Lib/CM/Sigma/ThetaSections.lean` of the folder
  `grh` of https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace PeriodPair

/-- The entire degree-three section
`G (z) = σ (z) (σ' (z) θ (z) - σ (z) (θ' (z) + (a₁ / 2) θ (z)))`, where `σ = L.reducedSigma` and
`θ = L.translatedTheta t`. For `L.IsNormalizedPointed t a₁` it equals
`((℘' (z + t) - a₁ (℘ (z + t) - ℘ (t))) / 2) θ (z)³` for `z + t ∉ Λ`. -/
noncomputable def cubicSection (L : PeriodPair) (t a₁ z : ℂ) : ℂ :=
  L.reducedSigma z *
    (deriv L.reducedSigma z * L.translatedTheta t z -
      L.reducedSigma z * (deriv (L.translatedTheta t) z + a₁ / 2 * L.translatedTheta t z))

/-- Unfolding `PeriodPair.cubicSection`. -/
theorem cubicSection_def (L : PeriodPair) (t a₁ z : ℂ) :
    L.cubicSection t a₁ z = L.reducedSigma z *
      (deriv L.reducedSigma z * L.translatedTheta t z -
        L.reducedSigma z * (deriv (L.translatedTheta t) z + a₁ / 2 * L.translatedTheta t z)) :=
  (rfl)

/-- `PeriodPair.cubicSection` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_cubicSection (L : PeriodPair) (t a₁ : ℂ) :
    Differentiable ℂ (L.cubicSection t a₁) := by
  unfold cubicSection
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
  rw [cubicSection_def, hθnt, hθd.deriv]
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
  rw [cubicSection_def]
  linear_combination L.translatedTheta t z / 2 * hdiff -
    (deriv (L.translatedTheta t) z + a₁ / 2 * L.translatedTheta t z) *
      h.reducedSigma_sq_eq_mul_translatedTheta_sq hzt

/-- Everywhere on `ℂ`, `G = L.cubicSection t a₁` satisfies the homogeneous curve equation
`G² + a₁ σ² θ G = σ⁶ + σ² θ⁴`. -/
theorem cubicSection_sq_add (h : L.IsNormalizedPointed t a₁) (z : ℂ) :
    L.cubicSection t a₁ z ^ 2 +
        a₁ * L.reducedSigma z ^ 2 * L.translatedTheta t z * L.cubicSection t a₁ z =
      L.reducedSigma z ^ 6 + L.reducedSigma z ^ 2 * L.translatedTheta t z ^ 4 := by
  have : Continuous (L.cubicSection t a₁) := (L.differentiable_cubicSection t a₁).continuous
  have : Continuous L.reducedSigma := L.differentiable_reducedSigma.continuous
  have : Continuous (L.translatedTheta t) := (L.differentiable_translatedTheta t).continuous
  refine congrFun (L.eq_of_eqOn_add_notMem_lattice t
    (f := fun w ↦ L.cubicSection t a₁ w ^ 2 +
      a₁ * L.reducedSigma w ^ 2 * L.translatedTheta t w * L.cubicSection t a₁ w)
    (g := fun w ↦ L.reducedSigma w ^ 6 + L.reducedSigma w ^ 2 * L.translatedTheta t w ^ 4)
    (by fun_prop) (by fun_prop) fun w (hw : w + t ∉ L.lattice) ↦ ?_) z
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
  have : Continuous (L.cubicSection t a₁) := (L.differentiable_cubicSection t a₁).continuous
  have : Continuous fun w ↦ (3 • Dθ).factor l w := by
    simp only [TauCeti.AppellHumbertData.factor_def]
    fun_prop
  refine congrFun (L.eq_of_eqOn_add_notMem_lattice t
    (f := fun w ↦ L.cubicSection t a₁ (w + l))
    (g := fun w ↦ (3 • Dθ).factor l w * L.cubicSection t a₁ w) (by fun_prop) (by fun_prop)
    fun w (hw : w + t ∉ L.lattice) ↦ ?_) z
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
