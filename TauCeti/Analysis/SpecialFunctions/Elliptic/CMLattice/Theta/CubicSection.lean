/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Duplication
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedCoordinates
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Division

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
* `G` lies in the degree-three theta space of `θ` whenever `2 * t ∈ Λ`
  (`PeriodPair.cubicSection_mem_thetaSpace`);
* the monomial sections `θ^a (σ²)^b G^c` (`PeriodPair.monomialSection`) are entire, nonvanishing
  at `-t` when `a = 0` (`PeriodPair.monomialSection_zero_neg_self_ne_zero`), lie in degree
  `a + 2 b + 3 c` whenever `2 * t ∈ Λ` (`PeriodPair.monomialSection_mem_thetaSpace`), satisfy
  `θ^a (σ²)^b G^c = θ^(a + 2 b + 3 c) x^b y^c` off `-t + Λ`
  (`PeriodPair.IsNormalizedPointed.monomialSection_eq_mul_translatedTheta_pow`), have Taylor
  series `θ^(a + 2 b + 3 c) x^b y^c` at `0`
  (`PeriodPair.IsNormalizedPointed.taylorSeries_monomialSection`), and expand
  `θ^m y^e P(x)`
  (`PeriodPair.IsNormalizedPointed.translatedTheta_pow_mul_translatedY_pow_mul_eval_eq_sum`);
* the theta space of degree `m` of `θ` is spanned by the monomial sections with `c ≤ 1` and
  `a + 2 b + 3 c = m` (`PeriodPair.IsNormalizedPointed.thetaSpace_eq_span_monomialSection`), by
  induction on `m` from the constants in degree `0` and the line `ℂ θ` in degree `1`
  (`PeriodPair.thetaSpace_eq_span_translatedTheta`): subtract a multiple of the monomial without
  `θ`, then divide by `θ` and use that multiplication by `θ` raises the degree
  (`PeriodPair.mul_translatedTheta_mem_span_monomialSection`).

## References

* The statements follow `New.CMLattice.translatedYThetaCube`,
  `New.CMLattice.translatedYThetaCube_eq_translatedY_mul_theta_cube`,
  `New.CMLattice.translatedYThetaCube_sq_add`, `New.CMLattice.monomialSection`,
  `New.CMLattice.monomialSection_mem`, `New.CMLattice.monomialSection_eq`,
  `New.CMLattice.monomialSection_neg_t_ne_zero`, `New.CMLattice.sections_zero_le_const`,
  `New.CMLattice.mul_theta_mem_span_monomialSection`,
  `New.CMLattice.sections_le_span_monomialSection`, and
  `New.CMLattice.taylorAtZero_monomialSection_eq` in `Lib/CM/Sigma/ThetaSections.lean`, and
  `New.CMLattice.theta_pow_mul_eval_eq_sum` in `Lib/CM/Integrality/IntegralSections.lean`, of the
  folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0, Copyright 2026 Anthropic, PBC).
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
  rw [cubicSection_def, hθnt, (L.hasDerivAt_translatedTheta_neg_self t).deriv]
  simp [hσt, Complex.exp_ne_zero]

/-- For any half-period `t` (`2 * t ∈ Λ`), `G = L.cubicSection t a₁` lies in the degree-three
theta space of `θ = L.translatedTheta t`. -/
theorem cubicSection_mem_thetaSpace (L : PeriodPair) {t : ℂ} (ht : 2 * t ∈ L.lattice) (a₁ : ℂ) :
    L.cubicSection t a₁ ∈
      (3 • (ZLattice.sigmaSignData L.lattice +
        TauCeti.AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace := by
  set D := ZLattice.sigmaSignData L.lattice
  set Dθ := D + TauCeti.AppellHumbertData.ofAddChar (D.riemannChar t)
  refine (TauCeti.AppellHumbertData.mem_thetaSpace_iff _).mpr
    ⟨L.differentiable_cubicSection t a₁, fun l z ↦ ?_⟩
  set c : ℂ := ((D.riemannChar t l : Circle) : ℂ)
  have hFdiff : Differentiable ℂ fun w ↦ D.factor l w := by
    simp only [TauCeti.AppellHumbertData.factor_def]
    fun_prop
  have hσ_eq : ∀ w, L.reducedSigma (w + l) = D.factor l w * L.reducedSigma w :=
    TauCeti.AppellHumbertData.apply_add_of_mem_thetaSpace
      L.reducedSigma_mem_thetaSpace_sigmaSignData l
  have hθ_eq : ∀ w, L.translatedTheta t (w + l) = D.factor l w * c * L.translatedTheta t w := by
    intro w
    rw [TauCeti.AppellHumbertData.apply_add_of_mem_thetaSpace (L.translatedTheta_mem_thetaSpace t),
      TauCeti.AppellHumbertData.factor_add, TauCeti.AppellHumbertData.factor_ofAddChar]
  have hσd : deriv L.reducedSigma (z + l) =
      deriv (D.factor l) z * L.reducedSigma z + D.factor l z * deriv L.reducedSigma z := by
    have h1 : HasDerivAt (fun w ↦ L.reducedSigma (w + l)) (deriv L.reducedSigma (z + l)) z := by
      simpa using (L.differentiable_reducedSigma (z + l)).hasDerivAt.comp_add_const z (l : ℂ)
    have h2 : HasDerivAt (fun w ↦ D.factor l w * L.reducedSigma w)
        (deriv (D.factor l) z * L.reducedSigma z + D.factor l z * deriv L.reducedSigma z) z :=
      (hFdiff z).hasDerivAt.mul (L.differentiable_reducedSigma z).hasDerivAt
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ (hσ_eq w).symm)).unique h2
  have hθd : deriv (L.translatedTheta t) (z + l) =
      deriv (D.factor l) z * c * L.translatedTheta t z +
        D.factor l z * c * deriv (L.translatedTheta t) z := by
    have h1 : HasDerivAt (fun w ↦ L.translatedTheta t (w + l))
        (deriv (L.translatedTheta t) (z + l)) z := by
      simpa using ((L.differentiable_translatedTheta t) (z + l)).hasDerivAt.comp_add_const z (l : ℂ)
    have h2 : HasDerivAt (fun w ↦ D.factor l w * c * L.translatedTheta t w)
        (deriv (D.factor l) z * c * L.translatedTheta t z +
          D.factor l z * c * deriv (L.translatedTheta t) z) z :=
      ((hFdiff z).hasDerivAt.mul_const c).mul ((L.differentiable_translatedTheta t) z).hasDerivAt
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ (hθ_eq w).symm)).unique h2
  have hsq : Dθ.factor l z ^ 2 = D.factor l z ^ 2 := by
    have h2D := L.two_nsmul_sigmaSignData_add_ofAddChar_riemannChar ht
    simpa only [TauCeti.AppellHumbertData.factor_nsmul] using
      congrArg (fun E : TauCeti.AppellHumbertData L.lattice ↦ E.factor l z) h2D
  have hfac : (3 • Dθ).factor l z = D.factor l z ^ 2 * (D.factor l z * c) := by
    rw [TauCeti.AppellHumbertData.factor_nsmul, pow_succ, hsq, TauCeti.AppellHumbertData.factor_add,
      TauCeti.AppellHumbertData.factor_ofAddChar]
  rw [cubicSection_def, cubicSection_def, hσ_eq z, hθ_eq z, hσd, hθd, hfac]
  ring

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
  rw [pow_mul (L.reducedSigma w) 2 3,
    h.reducedSigma_sq_eq_mul_translatedTheta_sq hw, h.cubicSection_eq_mul_translatedTheta_cube hw]
  linear_combination L.translatedTheta t w ^ 6 * hcub

end IsNormalizedPointed

/-! ### Monomial sections `θ^a (σ²)^b G^c` -/

/-- The monomial section `θ^a (σ²)^b G^c` of degree `a + 2 b + 3 c`, where
`θ = L.translatedTheta t`, `σ = L.reducedSigma`, and `G = L.cubicSection t a₁`. -/
noncomputable def monomialSection (L : PeriodPair) (t a₁ : ℂ) (a b c : ℕ) (z : ℂ) : ℂ :=
  L.translatedTheta t z ^ a * (L.reducedSigma z ^ 2) ^ b * L.cubicSection t a₁ z ^ c

/-- Entry formula for `PeriodPair.monomialSection`. -/
@[simp]
theorem monomialSection_apply (L : PeriodPair) (t a₁ : ℂ) (a b c : ℕ) (z : ℂ) :
    L.monomialSection t a₁ a b c z =
      L.translatedTheta t z ^ a * (L.reducedSigma z ^ 2) ^ b * L.cubicSection t a₁ z ^ c := by
  -- definitional unfolding of `monomialSection`
  rfl

/-- `PeriodPair.monomialSection` as a product of powers of functions. -/
theorem monomialSection_eq_mul_pow (L : PeriodPair) (t a₁ : ℂ) (a b c : ℕ) :
    L.monomialSection t a₁ a b c =
      L.translatedTheta t ^ a * (L.reducedSigma ^ 2) ^ b * L.cubicSection t a₁ ^ c := by
  funext z
  simp [Pi.pow_apply]

/-- Every `PeriodPair.monomialSection` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_monomialSection (L : PeriodPair) (t a₁ : ℂ) (a b c : ℕ) :
    Differentiable ℂ (L.monomialSection t a₁ a b c) := by
  unfold monomialSection
  fun_prop

/-- For `t ∉ Λ`, every monomial section with `a = 0` (`(σ²)^b G^c`) is nonzero at `-t`. -/
theorem monomialSection_zero_neg_self_ne_zero (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice)
    (a₁ : ℂ) (b c : ℕ) : L.monomialSection t a₁ 0 b c (-t) ≠ 0 := by
  have hσ : L.reducedSigma (-t) ≠ 0 :=
    mt L.reducedSigma_eq_zero_iff.mp (fun h ↦ ht (by simpa using neg_mem h))
  rw [monomialSection_apply, pow_zero, one_mul]
  exact mul_ne_zero (pow_ne_zero b (pow_ne_zero 2 hσ))
    (pow_ne_zero c (L.cubicSection_neg_self_ne_zero ht a₁))

/-- Multiplication by `θ = L.translatedTheta t` maps the span of the monomial sections with
`c ≤ 1` and `a + 2 b + 3 c = m` into the span of those with `a + 2 b + 3 c = m + 1`. -/
theorem mul_translatedTheta_mem_span_monomialSection (L : PeriodPair) {t a₁ : ℂ} {m : ℕ}
    {q : ℂ → ℂ} (hq : q ∈ Submodule.span ℂ {f | ∃ a b c : ℕ, c ≤ 1 ∧ a + 2 * b + 3 * c = m ∧
      L.monomialSection t a₁ a b c = f}) :
    q * L.translatedTheta t ∈ Submodule.span ℂ {f | ∃ a b c : ℕ, c ≤ 1 ∧
      a + 2 * b + 3 * c = m + 1 ∧ L.monomialSection t a₁ a b c = f} := by
  refine (Submodule.map_span_le (LinearMap.mulRight ℂ (L.translatedTheta t)) _ _).2 ?_
    (Submodule.mem_map_of_mem hq)
  rintro _ ⟨a, b, c, hc, rfl, rfl⟩
  refine Submodule.subset_span ⟨a + 1, b, c, hc, by ring, ?_⟩
  simp only [LinearMap.mulRight_apply, monomialSection_eq_mul_pow, pow_succ]
  ring

/-- For any half-period `t` (`2 * t ∈ Λ`), every monomial section `θ^a (σ²)^b G^c` lies in the
theta space of degree `a + 2 b + 3 c` for `θ = L.translatedTheta t`. -/
theorem monomialSection_mem_thetaSpace (L : PeriodPair) {t : ℂ} (ht : 2 * t ∈ L.lattice) (a₁ : ℂ)
    (a b c : ℕ) :
    L.monomialSection t a₁ a b c ∈
      ((a + 2 * b + 3 * c) • (ZLattice.sigmaSignData L.lattice +
        TauCeti.AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace := by
  set D := ZLattice.sigmaSignData L.lattice
  set Dθ := D + TauCeti.AppellHumbertData.ofAddChar (D.riemannChar t)
  have h2D : 2 • Dθ = 2 • D :=
    L.two_nsmul_sigmaSignData_add_ofAddChar_riemannChar ht
  have hσ2 : L.reducedSigma ^ 2 ∈ (2 • Dθ).thetaSpace := by
    rw [h2D]
    exact TauCeti.AppellHumbertData.pow_mem_thetaSpace_nsmul
      L.reducedSigma_mem_thetaSpace_sigmaSignData 2
  have ha := TauCeti.AppellHumbertData.pow_mem_thetaSpace_nsmul
    (L.translatedTheta_mem_thetaSpace t) a
  have hb := TauCeti.AppellHumbertData.pow_mem_thetaSpace_nsmul hσ2 b
  have hc := TauCeti.AppellHumbertData.pow_mem_thetaSpace_nsmul
    (L.cubicSection_mem_thetaSpace ht a₁) c
  have hmul := TauCeti.AppellHumbertData.mul_mem_thetaSpace_add
    (TauCeti.AppellHumbertData.mul_mem_thetaSpace_add ha hb) hc
  have hdeg : a • Dθ + b • (2 • Dθ) + c • (3 • Dθ) = (a + 2 * b + 3 * c) • Dθ := by
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  rw [monomialSection_eq_mul_pow]
  exact hdeg ▸ hmul

namespace IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ}

/-- For `z + t ∉ Λ`, `θ^a (σ²)^b G^c = θ^(a + 2 b + 3 c) x^b y^c`. -/
theorem monomialSection_eq_mul_translatedTheta_pow (h : L.IsNormalizedPointed t a₁)
    (a b c : ℕ) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    L.monomialSection t a₁ a b c z =
      L.translatedTheta t z ^ (a + 2 * b + 3 * c) *
        (L.translatedX t z ^ b * L.translatedY t a₁ z ^ c) := by
  rw [monomialSection_apply, h.reducedSigma_sq_eq_mul_translatedTheta_sq hzt,
    h.cubicSection_eq_mul_translatedTheta_cube hzt, ← translatedX_apply, ← translatedY_apply]
  ring

/-- The Taylor series at `0` of the monomial section `θ^a (σ²)^b G^c` is
`θ^(a + 2 b + 3 c) x^b y^c`, computed from the Taylor series of `θ`, `x` and `y` at `0`. -/
theorem taylorSeries_monomialSection (h : L.IsNormalizedPointed t a₁) (a b c : ℕ) :
    TauCeti.taylorSeries (L.monomialSection t a₁ a b c) 0 =
      TauCeti.taylorSeries (L.translatedTheta t) 0 ^ (a + 2 * b + 3 * c) *
        (TauCeti.taylorSeries (L.translatedX t) 0 ^ b *
          TauCeti.taylorSeries (L.translatedY t a₁) 0 ^ c) := by
  have h0 : (0 : ℂ) + t ∉ L.lattice := by simpa using h.notMem
  have hθ := (L.differentiable_translatedTheta t).analyticAt (0 : ℂ)
  have hx := L.analyticAt_translatedX h0
  have hy := L.analyticAt_translatedY a₁ h0
  -- near `0` we have `z + t ∉ Λ`, where the monomial section factors as `θ^m x^b y^c`
  have heq : L.monomialSection t a₁ a b c =ᶠ[nhds 0] L.translatedTheta t ^ (a + 2 * b + 3 * c) *
      (L.translatedX t ^ b * L.translatedY t a₁ ^ c) :=
    Filter.Eventually.mono ((L.isOpen_setOf_add_notMem_lattice t).mem_nhds h0) fun z hz ↦
      h.monomialSection_eq_mul_translatedTheta_pow a b c hz
  rw [TauCeti.taylorSeries_congr heq, TauCeti.taylorSeries_mul (hθ.pow _) ((hx.pow b).mul
    (hy.pow c)), TauCeti.taylorSeries_mul (hx.pow b) (hy.pow c), TauCeti.taylorSeries_pow hθ,
    TauCeti.taylorSeries_pow hx, TauCeti.taylorSeries_pow hy]

/-- For a polynomial `P` whose supported exponents `i` satisfy `2 i + 3 e ≤ m`,
`θ(z)^m y(z)^e P(x(z))` expands as
`∑ i ∈ P.support, P.coeff i * monomialSection (m - 2i - 3e) i e z` off `-t + Λ`. -/
theorem translatedTheta_pow_mul_translatedY_pow_mul_eval_eq_sum
    (h : L.IsNormalizedPointed t a₁) {P : Polynomial ℂ} {m e : ℕ}
    (hP : ∀ i : ℕ, P.coeff i ≠ 0 → 2 * i + 3 * e ≤ m) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    L.translatedTheta t z ^ m * (L.translatedY t a₁ z ^ e * P.eval (L.translatedX t z)) =
      ∑ i ∈ P.support, P.coeff i * L.monomialSection t a₁ (m - 2 * i - 3 * e) i e z := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hdeg : m - 2 * i - 3 * e + 2 * i + 3 * e = m := by
    have := hP i (Polynomial.mem_support_iff.mp hi); omega
  rw [h.monomialSection_eq_mul_translatedTheta_pow _ i e hzt, hdeg]
  ring

/-- **Spanning by monomials.** The theta space of degree `m` of `θ = L.translatedTheta t` is spanned
by the monomial sections `θ^a (σ²)^b G^c` with `c ≤ 1` and `a + 2 b + 3 c = m`. -/
theorem thetaSpace_eq_span_monomialSection (h : L.IsNormalizedPointed t a₁) (m : ℕ) :
    (m • (ZLattice.sigmaSignData L.lattice + TauCeti.AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace =
      Submodule.span ℂ {f | ∃ a b c : ℕ, c ≤ 1 ∧ a + 2 * b + 3 * c = m ∧
        L.monomialSection t a₁ a b c = f} := by
  set Dθ := ZLattice.sigmaSignData L.lattice +
    TauCeti.AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  swap
  · rintro _ ⟨a, b, c, -, rfl, rfl⟩
    exact L.monomialSection_mem_thetaSpace h.two_mul_mem a₁ a b c
  induction m using Nat.twoStepInduction with
  | zero =>
    intro f hf
    rw [zero_smul] at hf
    rw [show f = f 0 • L.monomialSection t a₁ 0 0 0 by
      funext z
      simp [TauCeti.AppellHumbertData.eq_const_of_mem_thetaSpace_zero hf z]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 0, 0, zero_le_one, rfl, rfl⟩)
  | one =>
    rw [one_smul, L.thetaSpace_eq_span_translatedTheta h.notMem,
      Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ⟨1, 0, 0, zero_le_one, rfl, ?_⟩
    funext z
    simp
  | more m _ ih =>
    intro f hf
    -- the monomial `e₀` of degree `m + 2` without the factor `θ` is nonzero at `-t`, so `f` minus a
    -- multiple of it vanishes at `-t` and is divisible by `θ`
    set b₀ := m / 2 + 1 - m % 2
    set c₀ := m % 2
    have hdeg : 0 + 2 * b₀ + 3 * c₀ = m + 2 := by omega
    have hne := L.monomialSection_zero_neg_self_ne_zero h.notMem a₁ b₀ c₀
    set k := f (-t) / L.monomialSection t a₁ 0 b₀ c₀ (-t)
    set g := f - k • L.monomialSection t a₁ 0 b₀ c₀
    have hg : g ∈ ((m + 2) • Dθ).thetaSpace :=
      sub_mem hf (Submodule.smul_mem _ k
        (hdeg ▸ L.monomialSection_mem_thetaSpace h.two_mul_mem a₁ 0 b₀ c₀))
    have hg0 : g (-t) = 0 := by
      simp only [g, k, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hne, sub_self]
    obtain ⟨q, hq, hqg⟩ := L.exists_mul_translatedTheta_eq_of_mem_thetaSpace h.notMem hg hg0
    rw [show (m + 2) • Dθ - Dθ = (m + 1) • Dθ by rw [succ_nsmul, add_sub_cancel_right]] at hq
    rw [show f = q * L.translatedTheta t + k • L.monomialSection t a₁ 0 b₀ c₀ by
      rw [hqg, sub_add_cancel]]
    exact add_mem (L.mul_translatedTheta_mem_span_monomialSection (ih hq))
      (Submodule.smul_mem _ k (Submodule.subset_span ⟨0, b₀, c₀, by omega, hdeg, rfl⟩))

end IsNormalizedPointed

end PeriodPair
