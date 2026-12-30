/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.InformationTheory.DifferentialEntropy.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.DifferentialEntropy.Convolution
import TauCeti.InformationTheory.DifferentialEntropy.DeBruijn
import TauCeti.InformationTheory.DifferentialEntropy.Gaussian
import TauCeti.InformationTheory.DifferentialEntropy.HeatFlow
import TauCeti.InformationTheory.FisherInformation.Convolution
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Group.Convolution.Integrable

/-!
# The entropy power inequality

The entropy power of a measure `μ` on `EuclideanSpace ℝ ι`, of dimension `d`, is
`N(μ) = exp (2 h(μ) / d) / (2πe)` in `[0, ∞]`, with `h` the differential entropy
(`TauCeti.entropyPower`). It is normalized so that a nondegenerate Gaussian law with covariance
matrix `S` has entropy power `(det S)^(1/d)`; in particular `N(m, v • 1)` has entropy power `v`.
In positive dimension it is `0` exactly when `h(μ) = ⊥`, for instance when `μ` has no density.

The **entropy power inequality** of Shannon and Stam says that, in positive dimension,

`N(μ) + N(ν) ≤ N(μ ∗ ν)`

for probability measures `μ` and `ν` with finite second moments: for independent random vectors
`X` and `Y`, the entropy power of `X + Y` is at least the sum of the entropy powers
(`TauCeti.entropyPower_add_le`). In dimension `0` every measure has entropy power `1 / (2πe)`
and the inequality fails.

It is deduced from Lieb's form, which holds in every dimension: for `0 ≤ l ≤ 1`,

`l h(X) + (1 - l) h(Y) ≤ h(√l X + √(1 - l) Y)`

(`TauCeti.le_differentialEntropy_conv_map_sqrt`). Following Stam, run the heat flow from the laws of
`X`, `Y` and `√l X + √(1 - l) Y` for the same time `t`. By de Bruijn's identity
(`TauCeti.hasDerivAt_differentialEntropy_conv`) the difference of the two sides has as derivative
half the corresponding difference of Fisher informations, which is nonpositive by Stam's inequality
(`TauCeti.locationFisherInformation_smoothedDensity_conv_map_sqrt_le`). The difference tends to `0`
as `t → ∞` (`TauCeti.tendsto_differentialEntropy_conv_sub_atTop`), so it is nonnegative at every
`t > 0`, and letting `t → 0⁺` gives the claim
(`TauCeti.tendsto_differentialEntropy_conv_nhdsGT_zero`).

For the entropy power inequality with both entropies finite, apply Lieb's form with weight
`l = N(μ) / (N(μ) + N(ν))` to `X / √l` and `Y / √(1 - l)`, whose entropies are equal.

## Main definitions

* `TauCeti.entropyPower`: the entropy power `exp (2 h(μ) / d) / (2πe)`.

## Main statements

* `TauCeti.entropyPower_map_add_right`: the entropy power is translation invariant.
* `TauCeti.entropyPower_map_smul`: the entropy power of the law of `a X` is `a² N(X)`.
* `TauCeti.entropyPower_cond`: the entropy power of the uniform law on a set of volume `v` is
  `v^(2/d) / (2πe)`.
* `TauCeti.entropyPower_multivariateGaussian`: the entropy power of a Gaussian law.
* `TauCeti.le_differentialEntropy_conv_map_sqrt`: Lieb's form of the entropy power inequality.
* `TauCeti.entropyPower_add_le`: the entropy power inequality.

## References

* A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and
  Shannon*, Information and Control **2** (1959), 101–112.
* O. Rioul, *Information theoretic proofs of entropy power inequalities*, IEEE Trans. Inform.
  Theory **57** (2011), 33–55, arXiv:0704.1751v2, Proposition 2, (8a) and (8c), and §II-E1.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2024, §3.8, Theorem 3.16 and (3.36).
* M. Madiman, J. Melbourne and P. Xu, *Forward and reverse entropy power inequalities in convex
  geometry*, in Convexity and Concentration, Springer, 2017, Theorem 2.5.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] {μ ν : Measure (EuclideanSpace ℝ ι)}

/-! ### The entropy power -/

/-- The entropy power `exp (2 h(μ) / d) / (2πe)` of a measure `μ` on `EuclideanSpace ℝ ι`, with
values in `[0, ∞]`, where `h` is the differential entropy and `d` the dimension. It is meant for
`d ≥ 1`; for `d = 0` its value is `1 / (2πe)`. (Polyanskiy–Wu, §3.8) -/
noncomputable def entropyPower (μ : Measure (EuclideanSpace ℝ ι)) : ℝ≥0∞ :=
  EReal.exp (((2 / Fintype.card ι : ℝ) : EReal) * differentialEntropy μ) /
    ENNReal.ofReal (2 * π * exp 1)

/-- The defining formula of the entropy power. -/
theorem entropyPower_def (μ : Measure (EuclideanSpace ℝ ι)) :
    entropyPower μ = EReal.exp (((2 / Fintype.card ι : ℝ) : EReal) * differentialEntropy μ) /
      ENNReal.ofReal (2 * π * exp 1) := (rfl)

/-- The entropy power of a measure whose differential entropy is a real number `a`. -/
theorem entropyPower_eq_ofReal {a : ℝ} (h : differentialEntropy μ = a) :
    entropyPower μ = ENNReal.ofReal (exp (2 / Fintype.card ι * a) / (2 * π * exp 1)) := by
  rw [entropyPower_def, h, ← EReal.coe_mul, EReal.exp_coe,
    ENNReal.ofReal_div_of_pos (by positivity)]

/-- **Translation invariance of the entropy power.** The laws of `X` and `X + a` have the same
entropy power, in every dimension. -/
theorem entropyPower_map_add_right (a : EuclideanSpace ℝ ι) (μ : Measure (EuclideanSpace ℝ ι)) :
    entropyPower (μ.map (· + a)) = entropyPower μ := by
  rw [entropyPower_def, differentialEntropy_map_add_right, entropyPower_def]

/-- The uniform law `volume[|s]` on a set `s` of finite positive volume has entropy power
`(volume s)^(2/d) / (2πe)`, where `d` is the dimension. -/
theorem entropyPower_cond {s : Set (EuclideanSpace ℝ ι)} (h0 : volume s ≠ 0)
    (htop : volume s ≠ ∞) :
    entropyPower (volume[|s]) =
      ENNReal.ofReal (volume.real s ^ (2 / Fintype.card ι : ℝ) / (2 * π * exp 1)) := by
  have hpos : 0 < volume.real s := ENNReal.toReal_pos h0 htop
  rw [entropyPower_eq_ofReal (differentialEntropy_cond s), Real.rpow_def_of_pos hpos,
    mul_comm (Real.log _)]

section Nonempty

variable [Nonempty ι]

/-- In positive dimension the entropy power is a strictly increasing function of the differential
entropy. -/
@[simp]
theorem entropyPower_le_entropyPower_iff :
    entropyPower μ ≤ entropyPower ν ↔ differentialEntropy μ ≤ differentialEntropy ν := by
  have hd : (0 : ℝ) < Fintype.card ι / 2 := by positivity
  have h : StrictMono fun x : EReal ↦ ((2 / Fintype.card ι : ℝ) : EReal) * x := by
    convert EReal.strictMono_div_right_of_pos (EReal.coe_pos.2 hd) (EReal.coe_ne_top _) using 2
      with x
    rw [EReal.div_eq_inv_mul, ← EReal.coe_inv, inv_div]
  rw [entropyPower_def, entropyPower_def,
    ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top,
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top,
    EReal.exp_le_exp_iff, h.le_iff_le]

/-- In positive dimension the entropy power vanishes exactly when the differential entropy is
`⊥`. -/
@[simp]
theorem entropyPower_eq_zero_iff : entropyPower μ = 0 ↔ differentialEntropy μ = ⊥ := by
  have h0 : (0 : ℝ) < 2 / Fintype.card ι := by positivity
  induction h : differentialEntropy μ using EReal.rec with
  | bot => simp [entropyPower_def, h, EReal.coe_mul_bot_of_pos h0]
  | top => simp [entropyPower_def, h, EReal.coe_mul_top_of_pos h0, ENNReal.top_div]
  | coe a =>
    rw [entropyPower_eq_ofReal h]
    simp only [EReal.coe_ne_bot, iff_false]
    positivity

/-- In positive dimension the entropy power is infinite exactly when the differential entropy is
`⊤`. -/
@[simp]
theorem entropyPower_eq_top_iff : entropyPower μ = ∞ ↔ differentialEntropy μ = ⊤ := by
  have h0 : (0 : ℝ) < 2 / Fintype.card ι := by positivity
  induction h : differentialEntropy μ using EReal.rec with
  | bot => simp [entropyPower_def, h, EReal.coe_mul_bot_of_pos h0]
  | top => simp [entropyPower_def, h, EReal.coe_mul_top_of_pos h0, ENNReal.top_div]
  | coe a => simp [entropyPower_eq_ofReal h]

/-- In positive dimension a measure that is not absolutely continuous with respect to Lebesgue
measure, for instance a point mass, has entropy power `0`. -/
theorem entropyPower_of_not_absolutelyContinuous [SFinite μ] (h : ¬ μ ≪ volume) :
    entropyPower μ = 0 :=
  entropyPower_eq_zero_iff.2 (differentialEntropy_of_not_absolutelyContinuous h)

/-- In positive dimension a point mass has entropy power `0`. -/
@[simp]
theorem entropyPower_dirac (a : EuclideanSpace ℝ ι) : entropyPower (Measure.dirac a) = 0 :=
  entropyPower_eq_zero_iff.2 (differentialEntropy_dirac a)

/-- **Scaling the entropy power.** In positive dimension the image of a probability measure `μ`
under `x ↦ a • x` has entropy power `a² N(μ)`. For `a = 0` the image is a point mass and both sides
are `0`. -/
theorem entropyPower_map_smul [IsProbabilityMeasure μ] (a : ℝ) :
    entropyPower (μ.map (a • ·)) = ENNReal.ofReal (a ^ 2) * entropyPower μ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have h0 : (0 : ℝ) ≤ 2 / Fintype.card ι := by positivity
    have hlog : 2 / Fintype.card ι * (Fintype.card ι * Real.log |a|) = Real.log (a ^ 2) := by
      rw [← sq_abs a, Real.log_pow, Nat.cast_ofNat]
      field_simp
    have hentropy : differentialEntropy (μ.map (a • ·)) =
        differentialEntropy μ + ((Fintype.card ι * Real.log |a| : ℝ) : EReal) := by
      simpa using differentialEntropy_map_smul μ ha
    have hexp : EReal.exp (((2 / Fintype.card ι : ℝ) : EReal) *
          differentialEntropy (μ.map (a • ·))) =
        ENNReal.ofReal (a ^ 2) *
          EReal.exp (((2 / Fintype.card ι : ℝ) : EReal) * differentialEntropy μ) := by
      rw [hentropy, EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 h0)
        (EReal.coe_ne_top _), EReal.exp_add, ← EReal.coe_mul, hlog, EReal.exp_coe,
        Real.exp_log (by positivity), mul_comm (ENNReal.ofReal _)]
    rw [entropyPower_def, entropyPower_def, hexp, mul_div_assoc]

/-- In positive dimension `d` a nondegenerate Gaussian law `N(m, S)` has entropy power
`(det S)^(1/d)`; for `S = v • 1` this is the variance `v`. -/
theorem entropyPower_multivariateGaussian [DecidableEq ι] (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    entropyPower (multivariateGaussian m S) =
      ENNReal.ofReal (S.det ^ (1 / Fintype.card ι : ℝ)) := by
  have hS' := hS.det_pos
  rw [entropyPower_eq_ofReal (differentialEntropy_multivariateGaussian hS m)]
  congr 1
  rw [Real.log_mul (by positivity) hS'.ne', Real.log_pow, Real.rpow_def_of_pos hS',
    div_eq_iff (by positivity)]
  conv_rhs => rw [← Real.exp_log (show 0 < 2 * π * exp 1 by positivity), ← Real.exp_add]
  congr 1
  field_simp
  ring

end Nonempty

/-! ### Lieb's form of the entropy power inequality -/

section Lieb

variable [DecidableEq ι]

/-- At positive times of the heat flow the differential entropy is a real number. -/
private theorem coe_toReal_differentialEntropy_conv [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {t : ℝ} (ht : 0 < t) :
    ((differentialEntropy (μ ∗ multivariateGaussian 0 (t • 1))).toReal : EReal) =
      differentialEntropy (μ ∗ multivariateGaussian 0 (t • 1)) := by
  rw [differentialEntropy_conv_multivariateGaussian hμ ht, EReal.toReal_coe]

/-- The real form of the asymptotics of the entropy for large times along the heat flow. -/
private theorem tendsto_toReal_differentialEntropy_conv_sub_atTop [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    Tendsto (fun t : ℝ ↦ (differentialEntropy (μ ∗ multivariateGaussian 0 (t • 1))).toReal -
      Fintype.card ι / 2 * Real.log (2 * π * exp 1 * t)) atTop (𝓝 0) := by
  rw [← EReal.tendsto_coe]
  refine (tendsto_differentialEntropy_conv_sub_atTop hμ).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [EReal.coe_sub, coe_toReal_differentialEntropy_conv hμ ht]

/-- Lieb's form of the entropy power inequality at a positive time `t` of the heat flow. -/
private theorem toReal_differentialEntropy_conv_map_sqrt_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) {l t : ℝ} (hl₀ : 0 ≤ l)
    (hl₁ : l ≤ 1) (ht : 0 < t) :
    l * (differentialEntropy (μ ∗ multivariateGaussian 0 (t • 1))).toReal +
        (1 - l) * (differentialEntropy (ν ∗ multivariateGaussian 0 (t • 1))).toReal ≤
      (differentialEntropy (((μ.map (√l • ·)) ∗ (ν.map (√(1 - l) • ·))) ∗
        multivariateGaussian 0 (t • 1))).toReal := by
  set ρ := (μ.map (√l • ·)) ∗ (ν.map (√(1 - l) • ·))
  have hρ : MemLp id 2 ρ :=
    Measure.memLp_id_conv (hμ.id_map_const_smul _) (hν.id_map_const_smul _)
  let H (σ : Measure (EuclideanSpace ℝ ι)) (u : ℝ) : ℝ :=
    (differentialEntropy (σ ∗ multivariateGaussian 0 (u • 1))).toReal
  let f (u : ℝ) : ℝ := H ρ u - (l * H μ u + (1 - l) * H ν u)
  have hf {u : ℝ} (hu : 0 < u) := (hasDerivAt_differentialEntropy_conv hρ hu).sub
    (((hasDerivAt_differentialEntropy_conv hμ hu).const_mul l).add
      ((hasDerivAt_differentialEntropy_conv hν hu).const_mul (1 - l)))
  have hanti : AntitoneOn f (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun u hu ↦ (hf hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hf (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    have hu : 0 < u := interior_subset hu
    refine (hf hu).deriv.trans_le ?_
    have hJ (σ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure σ] :
        locationFisherInformation (smoothedDensity σ 1 √u) ≠ ∞ :=
      locationFisherInformation_smoothedDensity_ne_top (Real.sqrt_ne_zero'.2 hu)
    have h := ENNReal.toReal_mono (by finiteness [hJ μ, hJ ν])
      (locationFisherInformation_smoothedDensity_conv_map_sqrt_le (μ := μ) (ν := ν) hl₀ hl₁ hu)
    rw [ENNReal.toReal_add (by finiteness [hJ μ]) (by finiteness [hJ ν]), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hl₀, ENNReal.toReal_ofReal (sub_nonneg.2 hl₁)] at h
    linarith
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h := (tendsto_toReal_differentialEntropy_conv_sub_atTop hρ).sub
      (((tendsto_toReal_differentialEntropy_conv_sub_atTop hμ).const_mul l).add
        ((tendsto_toReal_differentialEntropy_conv_sub_atTop hν).const_mul (1 - l)))
    simp only [mul_zero, add_zero, sub_zero] at h
    exact h.congr fun u ↦ by simp only [f, H]; ring
  have h0 : 0 ≤ f t := le_of_tendsto hlim <| by
    filter_upwards [eventually_ge_atTop t] with u hu using hanti ht (ht.trans_le hu) hu
  exact sub_nonneg.1 h0

omit [DecidableEq ι] in
/-- **Lieb's form of the entropy power inequality.** For probability measures `μ` and `ν` with
finite second moments and `0 ≤ l ≤ 1`,
`l h(μ) + (1 - l) h(ν) ≤ h(√l X + √(1 - l) Y)` in `EReal`, where `X ∼ μ` and `Y ∼ ν` are
independent (Rioul, Proposition 2, (8c); Polyanskiy–Wu, (3.36)). -/
theorem le_differentialEntropy_conv_map_sqrt [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) {l : ℝ} (hl₀ : 0 ≤ l)
    (hl₁ : l ≤ 1) :
    (l : EReal) * differentialEntropy μ + ((1 - l : ℝ) : EReal) * differentialEntropy ν ≤
      differentialEntropy ((μ.map (√l • ·)) ∗ (ν.map (√(1 - l) • ·))) := by
  classical
  have hρ : MemLp id 2 ((μ.map (√l • ·)) ∗ (ν.map (√(1 - l) • ·))) :=
    Measure.memLp_id_conv (hμ.id_map_const_smul _) (hν.id_map_const_smul _)
  refine ge_of_tendsto (tendsto_differentialEntropy_conv_nhdsGT_zero hρ) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  -- The heat flow raises the entropies of `μ` and `ν` and makes all three entropies finite.
  calc (l : EReal) * differentialEntropy μ + ((1 - l : ℝ) : EReal) * differentialEntropy ν
    _ ≤ (l : EReal) * differentialEntropy (μ ∗ multivariateGaussian 0 (t • 1)) +
          ((1 - l : ℝ) : EReal) * differentialEntropy (ν ∗ multivariateGaussian 0 (t • 1)) := by
      have : (0 : EReal) ≤ l := by exact_mod_cast hl₀
      have : (0 : EReal) ≤ (1 - l : ℝ) := by exact_mod_cast sub_nonneg.2 hl₁
      gcongr
      · exact differentialEntropy_le_conv_left hμ IsGaussian.memLp_two_id
      · exact differentialEntropy_le_conv_left hν IsGaussian.memLp_two_id
    _ ≤ _ := by
      rw [← coe_toReal_differentialEntropy_conv hμ ht, ← coe_toReal_differentialEntropy_conv hν ht,
        ← coe_toReal_differentialEntropy_conv hρ ht]
      exact_mod_cast toReal_differentialEntropy_conv_map_sqrt_le hμ hν hl₀ hl₁ ht

end Lieb

/-! ### The entropy power inequality -/

section EntropyPowerInequality

variable [Nonempty ι]

/-- If `l` is the ratio of `exp (2 h(μ) / d)` to `s`, then the law of `X / √l`, for `X ∼ μ`, has
differential entropy `(d / 2) log s`. -/
private theorem differentialEntropy_map_sqrt_inv_smul [IsProbabilityMeasure μ] {a l s : ℝ}
    (hl : 0 < l) (ha : differentialEntropy μ = a) (hs : 0 < s)
    (h : l = exp (2 / Fintype.card ι * a) / s) :
    differentialEntropy (μ.map ((√l)⁻¹ • ·)) = (Fintype.card ι / 2 * Real.log s : ℝ) := by
  rw [differentialEntropy_map_smul μ (inv_ne_zero (Real.sqrt_ne_zero'.2 hl)), ha, probReal_univ,
    ← EReal.coe_add, abs_of_pos (by positivity), Real.log_inv, Real.log_sqrt hl.le, h,
    Real.log_div (exp_pos _).ne' hs.ne', Real.log_exp, finrank_euclideanSpace]
  congr 1
  field_simp
  ring

/-- The entropy power inequality on a logarithmic scale, for measures with real differential
entropies `a` and `b`. -/
private theorem log_exp_add_exp_le_differentialEntropy_conv [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) {a b : ℝ}
    (ha : differentialEntropy μ = a) (hb : differentialEntropy ν = b) :
    ((Fintype.card ι / 2 * Real.log (exp (2 / Fintype.card ι * a) +
      exp (2 / Fintype.card ι * b)) : ℝ) : EReal) ≤ differentialEntropy (μ ∗ ν) := by
  set x := exp (2 / Fintype.card ι * a)
  set y := exp (2 / Fintype.card ι * b)
  have hx0 : 0 < x := exp_pos _
  have hy0 : 0 < y := exp_pos _
  have hxy : 0 < x + y := by positivity
  set l := x / (x + y) with hl
  have hl' : 1 - l = y / (x + y) := by rw [hl]; field_simp; ring
  have hl₀ : 0 < l := by positivity
  have hl₁ : 0 < 1 - l := by rw [hl']; positivity
  -- Scaling by `√w` undoes scaling by `(√w)⁻¹`.
  have hid (ρ : Measure (EuclideanSpace ℝ ι)) {w : ℝ} (hw : 0 < w) :
      (ρ.map ((√w)⁻¹ • ·)).map (√w • ·) = ρ := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    convert Measure.map_id
    ext1 z
    simp [smul_inv_smul₀ (Real.sqrt_ne_zero'.2 hw)]
  have h := le_differentialEntropy_conv_map_sqrt (l := l)
    (hμ.id_map_const_smul (√l)⁻¹) (hν.id_map_const_smul (√(1 - l))⁻¹) hl₀.le (sub_pos.1 hl₁).le
  rw [hid μ hl₀, hid ν hl₁, differentialEntropy_map_sqrt_inv_smul hl₀ ha hxy hl,
    differentialEntropy_map_sqrt_inv_smul hl₁ hb hxy hl', ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, ← add_mul, add_sub_cancel, one_mul] at h
  exact h

/-- **The entropy power inequality** of Shannon and Stam. In positive dimension, probability
measures `μ` and `ν` with finite second moments satisfy `N(μ) + N(ν) ≤ N(μ ∗ ν)`: the entropy power
of a sum of independent random vectors is at least the sum of their entropy powers
(Rioul, Proposition 2, (8a); Polyanskiy–Wu, Theorem 3.16; Madiman–Melbourne–Xu, Theorem 2.5). -/
theorem entropyPower_add_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    entropyPower μ + entropyPower ν ≤ entropyPower (μ ∗ ν) := by
  -- If one of the entropies is `⊥`, the inequality is the monotonicity of the entropy.
  induction ha : differentialEntropy μ using EReal.rec with
  | bot =>
    rw [entropyPower_eq_zero_iff.2 ha, zero_add, entropyPower_le_entropyPower_iff]
    exact differentialEntropy_le_conv_right hμ hν
  | top => exact absurd ha (differentialEntropy_ne_top hμ)
  | coe a =>
  induction hb : differentialEntropy ν using EReal.rec with
  | bot =>
    rw [entropyPower_eq_zero_iff.2 hb, add_zero, entropyPower_le_entropyPower_iff]
    exact differentialEntropy_le_conv_left hμ hν
  | top => exact absurd hb (differentialEntropy_ne_top hν)
  | coe b =>
  have hle := log_exp_add_exp_le_differentialEntropy_conv hμ hν ha hb
  induction hc : differentialEntropy (μ ∗ ν) using EReal.rec with
  | bot => exact absurd (le_bot_iff.1 (hc ▸ hle)) (EReal.coe_ne_bot _)
  | top => simp [entropyPower_eq_top_iff.2 hc]
  | coe c =>
    rw [hc, EReal.coe_le_coe_iff] at hle
    rw [entropyPower_eq_ofReal ha, entropyPower_eq_ofReal hb, entropyPower_eq_ofReal hc,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
    gcongr
    rw [← Real.log_le_iff_le_exp (by positivity)]
    calc _ = 2 / Fintype.card ι * (Fintype.card ι / 2 * Real.log
          (exp (2 / Fintype.card ι * a) + exp (2 / Fintype.card ι * b))) := by field_simp
      _ ≤ _ := by gcongr

end EntropyPowerInequality

end TauCeti
