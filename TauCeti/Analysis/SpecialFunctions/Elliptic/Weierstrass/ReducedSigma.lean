/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.Complex.AppellHumbert.ComplexLattice
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Legendre
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Covolume
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Addition

/-!
# Reduced sigma functions of complex lattices

The reduced sigma function is the Weierstrass product multiplied by `exp (-s₂ z² / 2)`,
where `s₂` removes the complex-linear part of the quasi-period map. The two functions coincide
exactly when `s₂ = 0` (`PeriodPair.reducedSigma_eq_weierstrassSigma_iff`). The reduced sigma
transformation law involves only the Hermitian form `π conj(l) z / area(ℂ/Λ)` and a sign that is
`1` exactly on `2Λ` and `-1` otherwise. The function is entire and odd, with derivative one at zero
and simple zeros exactly on the lattice. Both the correction and the function depend only on the
lattice.

In the language of Appell–Humbert data, reduced sigma is a theta function of degree one for the
datum `(H, ε)` of the lattice (`PeriodPair.reducedSigma_mem_thetaSpace_sigmaSignData`); it is the
sigma function `σ_Λ` of the lattice, the only such theta function with derivative `1` at `0`
(proved in the file `TauCeti/Analysis/Complex/AppellHumbert/LatticeSigma.lean`). From the
formulas for the Weierstrass product it inherits the addition formula
`σ(u + v) σ(u - v) = (℘(v) - ℘(u)) σ(u)² σ(v)²`
(`PeriodPair.reducedSigma_add_mul_reducedSigma_sub`), the duplication formula
`σ(2 z) = -℘'(z) σ(z)⁴` (`PeriodPair.reducedSigma_two_mul`), and lattice-homothety scaling
`σ_{c • Λ}(c z) = c σ_Λ(z)` (`PeriodPair.reducedSigma_smul`,
`PeriodPair.twistedTranslate_reducedSigma_smul`), with the Hermitian form of the datum invariant
under `(u, z) ↦ (c u, c z)` (`PeriodPair.form_sigmaSignData_smul`). Off the
lattice its logarithmic derivative is `ζ(z) - s₂ z` (`PeriodPair.logDeriv_reducedSigma`), whose
derivative is `-℘(z) - s₂` (`PeriodPair.hasDerivAt_logDeriv_reducedSigma`).

## References

* A. Weil, *Elliptic Functions according to Eisenstein and Kronecker* (1976).
* J. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, I.5.

-/

public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace PeriodPair

variable (L : PeriodPair)

/-- The reduced sigma function of a complex lattice: the Weierstrass product with its
quadratic exponential correction. -/
def reducedSigma (z : ℂ) : ℂ :=
  exp (-(L.sigmaCorrection * z ^ 2 / 2)) * L.weierstrassSigma z

/-- The relation between reduced sigma and the Weierstrass product. -/
theorem reducedSigma_def (z : ℂ) :
    L.reducedSigma z = exp (-(L.sigmaCorrection * z ^ 2 / 2)) * L.weierstrassSigma z := (rfl)

/-- Reduced sigma as the pointwise product of the correction factor and the Weierstrass product. -/
theorem reducedSigma_eq_mul :
    L.reducedSigma =
      (fun z : ℂ ↦ exp (-(L.sigmaCorrection * z ^ 2 / 2))) * L.weierstrassSigma :=
  funext fun z ↦ L.reducedSigma_def z

/-- The reduced sigma function is entire. -/
@[fun_prop]
theorem differentiable_reducedSigma : Differentiable ℂ L.reducedSigma := by
  rw [reducedSigma_eq_mul]
  exact Differentiable.mul (by fun_prop) L.differentiable_weierstrassSigma

/-- The reduced sigma function is odd. -/
@[simp]
theorem reducedSigma_neg (z : ℂ) : L.reducedSigma (-z) = -L.reducedSigma z := by
  simp [reducedSigma_def]

/-- Reduced sigma vanishes exactly on the period lattice. -/
@[simp]
theorem reducedSigma_eq_zero_iff {z : ℂ} : L.reducedSigma z = 0 ↔ z ∈ L.lattice := by
  simp [reducedSigma_def, L.weierstrassSigma_eq_zero_iff]

/-- Reduced sigma vanishes at every lattice point. -/
@[simp]
theorem reducedSigma_coe (l : L.lattice) : L.reducedSigma l = 0 :=
  L.reducedSigma_eq_zero_iff.mpr l.property

/-- Reduced sigma vanishes at the origin. -/
@[simp]
theorem reducedSigma_zero : L.reducedSigma 0 = 0 :=
  L.reducedSigma_eq_zero_iff.mpr (zero_mem _)

/-- Reduced sigma has derivative one at the origin. -/
theorem hasDerivAt_reducedSigma_zero : HasDerivAt L.reducedSigma 1 0 := by
  have he : DifferentiableAt ℂ (fun z : ℂ ↦ exp (-(L.sigmaCorrection * z ^ 2 / 2))) 0 := by
    fun_prop
  rw [reducedSigma_eq_mul]
  simpa using he.hasDerivAt.mul L.hasDerivAt_weierstrassSigma_zero

@[simp]
theorem deriv_reducedSigma_zero : deriv L.reducedSigma 0 = 1 :=
  L.hasDerivAt_reducedSigma_zero.deriv

/-- Reduced sigma is not identically zero. -/
theorem reducedSigma_ne_zero : L.reducedSigma ≠ 0 := by
  intro h
  have h1 := L.deriv_reducedSigma_zero
  rw [h, Pi.zero_def, deriv_const] at h1
  exact zero_ne_one h1

/-- The constant Taylor coefficient of `L.reducedSigma` at `0` is `0`. -/
theorem constantCoeff_taylorSeries_reducedSigma :
    PowerSeries.constantCoeff (TauCeti.taylorSeries L.reducedSigma 0) = 0 := by
  rw [TauCeti.constantCoeff_taylorSeries, L.reducedSigma_zero]

/-- The linear Taylor coefficient of `L.reducedSigma` at `0` is `1`. -/
theorem coeff_one_taylorSeries_reducedSigma :
    PowerSeries.coeff 1 (TauCeti.taylorSeries L.reducedSigma 0) = 1 := by
  simp only [TauCeti.coeff_taylorSeries, Function.iterate_one, dslope_same,
    L.deriv_reducedSigma_zero]

/-- The quadratic Taylor coefficient of `L.reducedSigma ^ 2` at `0` is `1`. -/
theorem coeff_two_taylorSeries_reducedSigma_sq :
    PowerSeries.coeff 2 (TauCeti.taylorSeries (L.reducedSigma ^ 2) 0) = 1 := by
  rw [TauCeti.taylorSeries_pow (L.differentiable_reducedSigma.analyticAt 0) 2, sq,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    PowerSeries.coeff_zero_eq_constantCoeff, L.constantCoeff_taylorSeries_reducedSigma,
    L.coeff_one_taylorSeries_reducedSigma, mul_zero, zero_mul, mul_one, add_zero, zero_add]

/-- The reduced sigma function depends only on the lattice. -/
theorem reducedSigma_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    L.reducedSigma = L'.reducedSigma := by
  ext z
  rw [reducedSigma_def, reducedSigma_def, sigmaCorrection_eq_of_lattice_eq h,
    weierstrassSigma_eq_of_lattice_eq h]

/-- The Hermitian transformation law of reduced sigma. The multiplier is a sign times an
exponential; the sign is `1` exactly when `l` is twice a lattice vector and `-1` otherwise. -/
theorem reducedSigma_add_coe (z : ℂ) (l : L.lattice)
    [Decidable ((l : ℂ) / 2 ∈ L.lattice)] :
    L.reducedSigma (z + l) =
      (if (l : ℂ) / 2 ∈ L.lattice then (1 : ℂ) else -1) *
        exp ((Real.pi / ZLattice.covolume L.lattice : ℝ) * conj (l : ℂ) * (z + l / 2)) *
          L.reducedSigma z := by
  have hW : L.weierstrassSigma (z + l) =
      (if (l : ℂ) / 2 ∈ L.lattice then (1 : ℂ) else -1) *
        exp (L.quasiPeriod l * (z + l / 2)) * L.weierstrassSigma z := by
    split_ifs with hl
    · simpa using L.weierstrassSigma_add_coe_of_div_two_mem z hl
    · simpa using L.weierstrassSigma_add_coe_of_div_two_notMem z hl
  have he : exp (-(L.sigmaCorrection * (z + l) ^ 2 / 2)) *
        exp (L.quasiPeriod l * (z + l / 2)) =
      exp ((Real.pi / ZLattice.covolume L.lattice : ℝ) * conj (l : ℂ) * (z + l / 2)) *
        exp (-(L.sigmaCorrection * z ^ 2 / 2)) := by
    rw [← exp_add, ← exp_add, ← L.quasiPeriod_sub_sigmaCorrection_mul l]
    congr 1
    ring
  rw [reducedSigma_def, hW, reducedSigma_def]
  linear_combination L.weierstrassSigma z *
    (if (l : ℂ) / 2 ∈ L.lattice then (1 : ℂ) else -1) * he

/-- The Hermitian transformation law for a period in twice the lattice. -/
theorem reducedSigma_add_coe_of_div_two_mem (z : ℂ) {l : L.lattice}
    (hl : (l : ℂ) / 2 ∈ L.lattice) :
    L.reducedSigma (z + l) =
      exp ((Real.pi / ZLattice.covolume L.lattice : ℝ) * conj (l : ℂ) * (z + l / 2)) *
        L.reducedSigma z := by
  classical
  simpa [hl] using L.reducedSigma_add_coe z l

/-- The Hermitian transformation law for a period outside twice the lattice. -/
theorem reducedSigma_add_coe_of_div_two_notMem (z : ℂ) {l : L.lattice}
    (hl : (l : ℂ) / 2 ∉ L.lattice) :
    L.reducedSigma (z + l) =
      -exp ((Real.pi / ZLattice.covolume L.lattice : ℝ) * conj (l : ℂ) * (z + l / 2)) *
        L.reducedSigma z := by
  classical
  simpa [hl] using L.reducedSigma_add_coe z l

/-- Every zero of reduced sigma is simple. -/
@[simp]
theorem analyticOrderAt_reducedSigma_coe (l : L.lattice) :
    analyticOrderAt L.reducedSigma l = 1 := by
  have he : AnalyticAt ℂ (fun z : ℂ ↦ exp (-(L.sigmaCorrection * z ^ 2 / 2))) l := by
    fun_prop
  rw [reducedSigma_eq_mul, analyticOrderAt_mul he (L.differentiable_weierstrassSigma.analyticAt l),
    he.analyticOrderAt_eq_zero.mpr (exp_ne_zero _), L.analyticOrderAt_weierstrassSigma_coe,
    zero_add]

/-! ### Reduced sigma as a theta function; addition and duplication -/

/-- **Reduced sigma is a theta function of degree one for the sign `ε`**: it lies in the theta
space of the Appell–Humbert datum `(H, ε)` of the lattice (`ZLattice.sigmaSignData`), whose factor
of automorphy is `ε (l) exp (π (z conj(l) + |l|² / 2) / A)`. This is the transformation law
`PeriodPair.reducedSigma_add_coe` in the language of Appell–Humbert data. -/
theorem reducedSigma_mem_thetaSpace_sigmaSignData :
    L.reducedSigma ∈ (ZLattice.sigmaSignData L.lattice).thetaSpace := by
  refine (TauCeti.AppellHumbertData.mem_thetaSpace_iff _).mpr
    ⟨L.differentiable_reducedSigma, fun l z ↦ ?_⟩
  have h_exp : exp ((Real.pi / ZLattice.covolume L.lattice : ℝ) * conj (l : ℂ) * (z + l / 2)) =
      exp (Real.pi * (z * conj (l : ℂ) + ‖(l : ℂ)‖ ^ 2 / 2) / ZLattice.covolume L.lattice) := by
    rw [← mul_conj']
    congr 1
    push_cast
    ring
  rw [ZLattice.factor_sigmaSignData, ← h_exp]
  by_cases hl : (l : ℂ) / 2 ∈ L.lattice
  · simp [L.reducedSigma_add_coe_of_div_two_mem z hl, ZLattice.sigmaSign_of_div_two_mem hl]
  · simp [L.reducedSigma_add_coe_of_div_two_notMem z hl, ZLattice.sigmaSign_of_div_two_notMem hl]

/-- The Gaussian factor `g (z) = exp (-s₂ z² / 2)` of reduced sigma satisfies
`g (u + v) g (u - v) = g (u)² g (v)²`. -/
theorem exp_sigmaCorrection_add_mul_exp_sigmaCorrection_sub (u v : ℂ) :
    exp (-(L.sigmaCorrection * (u + v) ^ 2 / 2)) * exp (-(L.sigmaCorrection * (u - v) ^ 2 / 2)) =
      exp (-(L.sigmaCorrection * u ^ 2 / 2)) ^ 2 * exp (-(L.sigmaCorrection * v ^ 2 / 2)) ^ 2 := by
  rw [← exp_add, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
  congr 1
  push_cast
  ring

/-- **The addition formula of reduced sigma**: for `u, v ∉ Λ`,
`σ(u + v) σ(u - v) = (℘(v) - ℘(u)) σ(u)² σ(v)²`. The Gaussian factors on both sides are
`exp (-s₂ (u² + v²))`, so this is `PeriodPair.weierstrassSigma_add_mul_weierstrassSigma_sub`. -/
theorem reducedSigma_add_mul_reducedSigma_sub {u v : ℂ} (hu : u ∉ L.lattice)
    (hv : v ∉ L.lattice) :
    L.reducedSigma (u + v) * L.reducedSigma (u - v) =
      (℘[L] v - ℘[L] u) * L.reducedSigma u ^ 2 * L.reducedSigma v ^ 2 := by
  have he := L.exp_sigmaCorrection_add_mul_exp_sigmaCorrection_sub u v
  simp only [reducedSigma_def]
  linear_combination L.weierstrassSigma (u + v) * L.weierstrassSigma (u - v) * he +
    exp (-(L.sigmaCorrection * u ^ 2 / 2)) ^ 2 * exp (-(L.sigmaCorrection * v ^ 2 / 2)) ^ 2 *
      L.weierstrassSigma_add_mul_weierstrassSigma_sub hu hv

/-- **The duplication formula of reduced sigma**: `σ(2 z) = -℘′(z) σ(z)⁴` for every `z`. The
Gaussian factors on both sides are `exp (-2 s₂ z²)`, so this is
`PeriodPair.weierstrassSigma_two_mul`. -/
theorem reducedSigma_two_mul (z : ℂ) :
    L.reducedSigma (2 * z) = -℘'[L] z * L.reducedSigma z ^ 4 := by
  have he : exp (-(L.sigmaCorrection * (2 * z) ^ 2 / 2)) =
      exp (-(L.sigmaCorrection * z ^ 2 / 2)) ^ 4 := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [reducedSigma_def]
  linear_combination L.weierstrassSigma (2 * z) * he +
    exp (-(L.sigmaCorrection * z ^ 2 / 2)) ^ 4 * L.weierstrassSigma_two_mul z

/-- Off the lattice, the logarithmic derivative of `L.reducedSigma` is
`L.weierstrassZeta z - L.sigmaCorrection * z`. -/
theorem logDeriv_reducedSigma {z : ℂ} (hz : z ∉ L.lattice) :
    logDeriv L.reducedSigma z = L.weierstrassZeta z - L.sigmaCorrection * z := by
  have hq : HasDerivAt (fun w : ℂ ↦ -(L.sigmaCorrection * w ^ 2 / 2))
      (-(L.sigmaCorrection * z)) z := by
    convert ((((hasDerivAt_id' z).pow 2).const_mul L.sigmaCorrection).div_const 2).neg using 1
    ring
  rw [L.reducedSigma_eq_mul, Pi.mul_def, TauCeti.logDeriv_cexp_mul (L.weierstrassSigma_ne_zero hz)
    (L.differentiable_weierstrassSigma z) hq.differentiableAt, hq.deriv,
    L.logDeriv_weierstrassSigma hz]
  ring

/-- Off the lattice, the second logarithmic derivative of `L.reducedSigma` is
`-℘[L] z - L.sigmaCorrection`. -/
theorem hasDerivAt_logDeriv_reducedSigma {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (logDeriv L.reducedSigma) (-℘[L] z - L.sigmaCorrection) z := by
  have h1 : HasDerivAt (fun w ↦ L.weierstrassZeta w - L.sigmaCorrection * w)
      (-℘[L] z - L.sigmaCorrection) z := by
    simpa only [mul_one] using
      (L.hasDerivAt_weierstrassZeta hz).fun_sub ((hasDerivAt_id' z).const_mul L.sigmaCorrection)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw using
    L.logDeriv_reducedSigma hw

/-- The reduced sigma function equals the Weierstrass product exactly when its sigma correction
vanishes. -/
@[simp]
theorem reducedSigma_eq_weierstrassSigma_iff :
    L.reducedSigma = L.weierstrassSigma ↔ L.sigmaCorrection = 0 := by
  constructor
  · intro h
    have hReduced := L.hasDerivAt_logDeriv_reducedSigma L.ω₁_div_two_notMem_lattice
    rw [h] at hReduced
    exact sub_eq_self.mp
      (hReduced.unique (L.hasDerivAt_logDeriv_weierstrassSigma L.ω₁_div_two_notMem_lattice))
  · intro h
    funext z
    simp only [L.reducedSigma_def, h, zero_mul, zero_div, neg_zero, exp_zero, one_mul]

/-! ### Scaling under lattice homotheties -/

/-- **Homothety scaling of reduced sigma**: `(c • L).reducedSigma (c * z) = c * L.reducedSigma z`
for every `c : ℂˣ` and `z : ℂ`. -/
@[simp]
theorem reducedSigma_smul (c : ℂˣ) (z : ℂ) :
    (c • L).reducedSigma ((c : ℂ) * z) = (c : ℂ) * L.reducedSigma z := by
  simp only [reducedSigma_def, L.sigmaCorrection_smul c, L.weierstrassSigma_smul c]
  have harg : -((c : ℂ)⁻¹ ^ 2 * L.sigmaCorrection * ((c : ℂ) * z) ^ 2 / 2) =
      -(L.sigmaCorrection * z ^ 2 / 2) := by
    field_simp [c.ne_zero]
  rw [harg]
  ring

/-- The Hermitian form of `ZLattice.sigmaSignData` satisfies
`form_{c • L}(c u, c z) = form_L(u, z)` for `c : ℂˣ`, i.e. it is invariant under
`(L, u, z) ↦ (c • L, c u, c z)`. -/
theorem form_sigmaSignData_smul (c : ℂˣ) (u z : ℂ) :
    (ZLattice.sigmaSignData (c • L).lattice).form ((c : ℂ) * u) ((c : ℂ) * z) =
      (ZLattice.sigmaSignData L.lattice).form u z := by
  have hcov : (ZLattice.covolume (c • L).lattice : ℂ) =
      (c : ℂ) * conj (c : ℂ) * (ZLattice.covolume L.lattice : ℂ) := by
    rw [L.covolume_lattice_smul c, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [ZLattice.form_sigmaSignData_apply, map_mul, hcov]
  have hc : (c : ℂ) ≠ 0 := c.ne_zero
  have hcc : conj (c : ℂ) ≠ 0 := (map_ne_zero conj).mpr hc
  field_simp [hc, hcc]

/-- **Homothety scaling of twisted translates of reduced sigma**: for every `c : ℂˣ` and
`u, z : ℂ`, `(T_{c u} σ_{c • L})(c z) = c * (T_u σ_L)(z)`. -/
theorem twistedTranslate_reducedSigma_smul (c : ℂˣ) (u z : ℂ) :
    (ZLattice.sigmaSignData (c • L).lattice).twistedTranslate ((c : ℂ) * u)
        (c • L).reducedSigma ((c : ℂ) * z) =
      (c : ℂ) * (ZLattice.sigmaSignData L.lattice).twistedTranslate u L.reducedSigma z := by
  simp only [TauCeti.AppellHumbertData.twistedTranslate_apply, L.form_sigmaSignData_smul c,
    ← mul_add, L.reducedSigma_smul c]
  ring

end PeriodPair
