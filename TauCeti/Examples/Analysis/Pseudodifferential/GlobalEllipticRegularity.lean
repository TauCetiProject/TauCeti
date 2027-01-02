/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.GlobalEllipticRegularity
import TauCeti.Analysis.Distribution.WaveFrontSet.Tempered
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Ellipticity on compact sets does not give the global elliptic estimate

The global elliptic estimate `TauCeti.Symbol.IsUniformlyEllipticAbove.exists_norm_le`,

`‖u‖_{H^s} ≤ C (‖T u‖_{H^{s - m}} + ‖u‖_{H^r})` on all of `H^s(ℝⁿ)`, for `r ≤ s`,

asks for a symbol `a` that is elliptic above a radius *uniformly in the position*:
`‖a(x, ξ)⁻¹‖ ≤ C ⟨ξ⟩^(-m)` with one constant `C` for all `x`. Ellipticity above a radius on each
compact set of positions (`TauCeti.Symbol.IsEllipticAbove`) is enough for the interior estimates
and the local parametrices, whose constants depend on a spatial cutoff, but not for the global
estimate, even when the symbol satisfies its estimates uniformly in the position. This file gives
the example.

On `ℝⁿ`, `n ≠ 0`, the weight `w(x) = (1 + ‖x‖²)⁻¹` is the symbol `decaySymbol n` of order `0`. It
satisfies the symbol estimates uniformly in the position (`isUniform_decaySymbol`) and is elliptic
above every radius on each compact set (`isEllipticAbove_decaySymbol`), since `w` is positive and
bounded below on compact sets. Its quantization is multiplication by `w`
(`quantizeUniformCLM_decaySymbol_apply`). For no `r < 0` and no constant `C` does the estimate

`‖u‖_{L²} ≤ C (‖w u‖_{L²} + ‖u‖_{H^r})`

hold for all Schwartz functions `u` (`not_exists_norm_le`), and so it fails on all of
`H^0 = L²` for the bounded extension `T` of `Op(w)` (`not_exists_norm_le_inclusion`). Consequently
`decaySymbol n` is not uniformly elliptic above any radius
(`not_isUniformlyEllipticAbove_decaySymbol`).

The test functions are modulated translates `u(x) = φ(x - (t + 2) e) e^{-2πi ⟪x - (t + 2) e, t e⟫}`
of a bump `φ` supported in the ball of radius `2`, for a unit vector `e` and `t ≥ 0`. Their `L²`
norm does not depend on `t`. Multiplication by `w` shrinks this norm at least by the factor
`(1 + t²)⁻¹`, since they are supported where `‖x‖ ≥ t`, and their `H^r` norm is at most a constant
times `(1 + t²)^(r / 2)`, since the absolute value of their Fourier transform at `ξ` is that of the
Fourier transform of `φ` at `ξ + t e`. For `r < 0` both bounds tend to `0` as `t → ∞`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (4.1)–(4.11).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Filter MeasureTheory Set TestFunction TopologicalSpace TauCeti.Symbol
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff Distributions Topology

namespace TauCeti.GlobalEllipticRegularityExample

variable {n : ℕ}

/-! ### The decaying weight -/

/-- The weight `w(x) = (1 + ‖x‖²)⁻¹` on `ℝⁿ`, times the identity of `ℂ`. -/
def decayWeight (n : ℕ) (x : CoordinateSpace n) : ℂ →L[ℂ] ℂ :=
  (((1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ

@[simp]
theorem decayWeight_apply (x : CoordinateSpace n) (z : ℂ) :
    decayWeight n x z = (((1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) * z := (rfl)

theorem contDiff_decayWeight : ContDiff ℝ ∞ (decayWeight n) :=
  (contDiff_ofReal_one_add_norm_sq_rpow (-1)).smul contDiff_const

/-- The symbol `a(x, ξ) = (1 + ‖x‖²)⁻¹` of order `0`, the symbol of multiplication by the
weight `decayWeight n`. -/
def decaySymbol (n : ℕ) : Symbol n ℂ ℂ 0 :=
  ofSpatial (decayWeight n) contDiff_decayWeight

@[simp]
theorem coefficient_decaySymbol (p : CoordinateSpace n × CoordinateSpace n) :
    (decaySymbol n).coefficient p = decayWeight n p.1 :=
  coefficient_ofSpatial _ _ p

/-- The weight `(1 + ‖x‖²)⁻¹` has bounded derivatives of every order, so its symbol satisfies the
estimates of order `0` uniformly in the position. -/
theorem isUniform_decaySymbol : (decaySymbol n).IsUniform := by
  refine (isUniform_ofSpatial_iff contDiff_decayWeight).2 fun α ↦ ?_
  set L : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
    Complex.ofRealCLM.smulRight (ContinuousLinearMap.id ℂ ℂ)
  have hL : decayWeight n = L ∘ fun x ↦ (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by
    ext x : 1
    simp only [decayWeight, L, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
      Complex.ofRealCLM_apply]
  obtain ⟨C, hC⟩ :=
    exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := CoordinateSpace n) (-1) α.length
  refine ⟨‖L‖ * |C|, fun x ↦ ?_⟩
  rw [hL, L.coordinateDeriv_comp_left α (contDiff_one_add_norm_sq_rpow (-1))]
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  refine (norm_coordinateDeriv_le α (contDiff_one_add_norm_sq_rpow (-1)).contDiffAt).trans
    ((hC x).trans ?_)
  have h1 : (1 + ‖x‖ ^ 2) ^ ((-1 : ℝ) - α.length / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [norm_nonneg x]) (by
      have : (0 : ℝ) ≤ α.length / 2 := by positivity
      linarith)
  calc C * (1 + ‖x‖ ^ 2) ^ ((-1 : ℝ) - α.length / 2)
      ≤ |C| * (1 + ‖x‖ ^ 2) ^ ((-1 : ℝ) - α.length / 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| := mul_le_of_le_one_right (abs_nonneg C) h1

/-- The symbol `(1 + ‖x‖²)⁻¹` is elliptic above every radius on each compact set of positions:
there its inverse `1 + ‖x‖²` is bounded. -/
theorem isEllipticAbove_decaySymbol (R : ℝ) : (decaySymbol n).IsEllipticAbove R := by
  refine isEllipticAbove_iff.2 fun K hK ↦ ?_
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  refine ⟨1 + M ^ 2, fun x hx ξ _ ↦ ?_⟩
  have hpos : 0 < (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  -- The inverse of multiplication by `(1 + ‖x‖²)⁻¹` has norm `1 + ‖x‖²`.
  have hnorm : ‖(decayWeight n x).inverse‖ = 1 + ‖x‖ ^ 2 := by
    simpa [decayWeight, ContinuousLinearMap.inverse_smul, norm_smul, Real.rpow_neg_one] using
      Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2)
  have hbound : 1 + ‖x‖ ^ 2 ≤ 1 + M ^ 2 := by
    gcongr
    exact hM x hx
  rw [coefficient_decaySymbol]
  -- At order `0` the frequency factor `(1 + ‖ξ‖²)^(-0 / 2)` is `1`.
  refine ⟨?_, by simpa [hnorm] using hbound⟩
  rw [decayWeight]
  exact ContinuousLinearMap.isInvertible_smul_id_iff.2 (Complex.ofReal_ne_zero.2 hpos.ne')

/-- The quantization of `decaySymbol n` is multiplication by the weight `(1 + ‖x‖²)⁻¹`. -/
theorem quantizeUniformCLM_decaySymbol_apply (u : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) :
    quantizeUniformCLM (decaySymbol n) isUniform_decaySymbol u x =
      (((1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) * u x :=
  quantizeUniformCLM_ofSpatial_apply contDiff_decayWeight isUniform_decaySymbol u x

/-! ### Modulated translates of a bump -/

/-- A fixed smooth bump on `ℝⁿ`, equal to `1` on the unit ball and supported in the ball of
radius `2`. -/
private def bump (n : ℕ) : ContDiffBump (0 : CoordinateSpace n) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump as a complex test function on `ℝⁿ`. -/
private def bumpTest (n : ℕ) : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) where
  toFun x := (bump n x : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp (bump n).contDiff
  hasCompactSupport' := (bump n).hasCompactSupport.comp_left Complex.ofReal_zero
  tsupport_subset' := subset_univ _

private theorem bumpTest_apply (x : CoordinateSpace n) : bumpTest n x = (bump n x : ℂ) := (rfl)

/-- The bump `φ` modulated by the frequency `t e` and translated by `(t + 2) e`:
`x ↦ φ(x - (t + 2) e) e^{-2πi ⟪x - (t + 2) e, t e⟫}`. -/
private def testFamily (e : CoordinateSpace n) (t : ℝ) : 𝓢(CoordinateSpace n, ℂ) :=
  ((bumpTest n).fourierAtomMulSchwartzMap (t • e)).compSubConstCLM ℂ ((t + 2) • e)

/-- The `L²` norm of the modulated translates does not depend on the modulation and translation. -/
private theorem norm_toBesselPotentialSpaceCLM_zero_testFamily (e : CoordinateSpace n) (t : ℝ) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (testFamily e t)‖ =
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (toSchwartzMapCLM ℂ (bumpTest n))‖ := by
  rw [testFamily, SchwartzMap.norm_toBesselPotentialSpaceCLM_compSubConstCLM,
    SchwartzMap.norm_toBesselPotentialSpaceCLM_zero,
    SchwartzMap.norm_toBesselPotentialSpaceCLM_zero]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (SchwartzMap.continuous _).aestronglyMeasurable (SchwartzMap.continuous _).aestronglyMeasurable
    (.of_forall fun x ↦ ?_))
  rw [fourierAtomMulSchwartzMap_apply, toSchwartzMapCLM_apply, norm_mul, norm_fourierAtom, mul_one]

/-- The bump is a nonzero Schwartz function, so its `L²` norm is positive. -/
private theorem norm_toBesselPotentialSpaceCLM_bumpTest_pos :
    0 < ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (toSchwartzMapCLM ℂ (bumpTest n))‖ := by
  refine norm_pos_iff.2 fun h ↦ ?_
  have h0 := congrArg (· 0) (SchwartzMap.toBesselPotentialSpaceCLM_injective 0 2
    (h.trans (map_zero _).symm))
  simp only [toSchwartzMapCLM_apply, bumpTest_apply, zero_apply,
    (bump n).one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), Complex.ofReal_one,
    one_ne_zero] at h0

/-- For a unit vector `e`, the `H^r` norm of the modulated translates is at most a constant times
`(1 + t²)^(r / 2)`: the absolute value of their Fourier transform at `ξ` is that of the Fourier
transform of the bump at `ξ + t e`. -/
private theorem exists_norm_toBesselPotentialSpaceCLM_testFamily_le (r : ℝ)
    {e : CoordinateSpace n} (he : ‖e‖ = 1) :
    ∃ C, ∀ t, ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (testFamily e t)‖ ≤
      C * (1 + t ^ 2) ^ (r / 2) := by
  obtain ⟨C, -, hC⟩ :=
    (bumpTest n).exists_norm_toBesselPotentialSpaceCLM_fourierAtomMulSchwartzMap_le (-r)
  rw [neg_neg] at hC
  refine ⟨C, fun t ↦ ?_⟩
  simpa [testFamily, SchwartzMap.norm_toBesselPotentialSpaceCLM_compSubConstCLM, norm_smul,
    he] using hC (t • e)

/-- For a unit vector `e` and `t ≥ 0`, the modulated translate by `(t + 2) e` vanishes where
`‖x‖ ≤ t`, so multiplication by the weight `(1 + ‖x‖²)⁻¹` shrinks its `L²` norm at least by the
factor `(1 + t²)⁻¹`. -/
private theorem norm_toBesselPotentialSpaceCLM_zero_quantizeUniformCLM_testFamily_le
    {e : CoordinateSpace n} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
        (quantizeUniformCLM (decaySymbol n) isUniform_decaySymbol (testFamily e t))‖ ≤
      (1 + t ^ 2) ^ (-1 : ℝ) *
        ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (testFamily e t)‖ := by
  have hc : 0 ≤ (1 + t ^ 2) ^ (-1 : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM_zero,
    SchwartzMap.norm_toBesselPotentialSpaceCLM_zero, ← ENNReal.toReal_ofReal hc,
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((testFamily e t).memLp 2 two_ne_zero).eLpNorm_ne_top) (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (SchwartzMap.continuous _).aestronglyMeasurable (.of_forall fun x ↦ ?_) 2)
  have hw : 0 < (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rw [quantizeUniformCLM_decaySymbol_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hw.le]
  rcases eq_or_ne (testFamily e t x) 0 with h0 | h0
  · rw [h0, norm_zero, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  -- On the support, `x - (t + 2) e` lies in the ball of radius `2`, so `t ≤ ‖x‖`.
  have hb : bump n (x - (t + 2) • e) ≠ 0 := by
    intro hb
    apply h0
    rw [testFamily, SchwartzMap.compSubConstCLM_apply, fourierAtomMulSchwartzMap_apply,
      bumpTest_apply, hb, Complex.ofReal_zero, zero_mul]
  have hx : x - (t + 2) • e ∈ Metric.ball (0 : CoordinateSpace n) 2 :=
    (bump n).support_eq ▸ Function.mem_support.2 hb
  rw [mem_ball_zero_iff] at hx
  have hnorm : ‖(t + 2) • e‖ = t + 2 := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
  have htx : t ≤ ‖x‖ := by
    have := norm_sub_norm_le ((t + 2) • e) x
    rw [hnorm, norm_sub_rev] at this
    linarith
  rw [Real.rpow_neg_one, Real.rpow_neg_one]
  exact inv_anti₀ (by positivity) (by nlinarith)

/-! ### The global estimate fails -/

/-- **Ellipticity on compact sets does not give the global elliptic estimate.** On `ℝⁿ`,
`n ≠ 0`, multiplication by `w(x) = (1 + ‖x‖²)⁻¹`, the quantization of the uniform symbol
`decaySymbol n`, which is elliptic above every radius on each compact set, satisfies no estimate

`‖u‖_{L²} ≤ C (‖w u‖_{L²} + ‖u‖_{H^r})`

on Schwartz functions, for any `r < 0`. -/
theorem not_exists_norm_le (hn : n ≠ 0) {r : ℝ} (hr : r < 0) :
    ¬∃ C, ∀ u : 𝓢(CoordinateSpace n, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ ≤
        C * (‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
            (quantizeUniformCLM (decaySymbol n) isUniform_decaySymbol u)‖ +
          ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 u‖) := by
  rintro ⟨K, hK⟩
  set e : CoordinateSpace n := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  set N := ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (toSchwartzMapCLM ℂ (bumpTest n))‖
  have hN : 0 < N := norm_toBesselPotentialSpaceCLM_bumpTest_pos
  obtain ⟨C, hC⟩ := exists_norm_toBesselPotentialSpaceCLM_testFamily_le r he
  have hK0 : 0 ≤ K := by
    by_contra hK0
    have h := hK (testFamily e 0)
    rw [norm_toBesselPotentialSpaceCLM_zero_testFamily] at h
    nlinarith [norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM 0 2
      (quantizeUniformCLM (decaySymbol n) isUniform_decaySymbol (testFamily e 0))),
      norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM r 2 (testFamily e 0))]
  -- Along the modulated translates, the right side is at most a function of `t` tending to `0`.
  have hle : ∀ t ≥ (0 : ℝ),
      N ≤ K * ((1 + t ^ 2) ^ (-1 : ℝ) * N + C * (1 + t ^ 2) ^ (r / 2)) := fun t ht ↦ by
    have h := hK (testFamily e t)
    have hq := norm_toBesselPotentialSpaceCLM_zero_quantizeUniformCLM_testFamily_le he ht
    rw [norm_toBesselPotentialSpaceCLM_zero_testFamily] at h hq
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hq (hC t)) hK0)
  have h1 : Tendsto (fun t : ℝ ↦ 1 + t ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
  have ha : Tendsto (fun t : ℝ ↦ (1 + t ^ 2) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp h1
  have hb : Tendsto (fun t : ℝ ↦ (1 + t ^ 2) ^ (r / 2)) atTop (𝓝 0) := by
    simpa only [neg_div, neg_neg, Function.comp_def] using
      (tendsto_rpow_neg_atTop (y := -r / 2) (by linarith)).comp h1
  have hlim : Tendsto (fun t : ℝ ↦ K * ((1 + t ^ 2) ^ (-1 : ℝ) * N + C * (1 + t ^ 2) ^ (r / 2)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((ha.mul_const N).add (hb.const_mul C))
  exact hN.not_ge (ge_of_tendsto hlim (eventually_atTop.2 ⟨0, hle⟩))

/-- **The global elliptic estimate fails for `decaySymbol n`.** On `ℝⁿ`, `n ≠ 0`, let
`T : H^0 → H^0` be the bounded extension of multiplication by `(1 + ‖x‖²)⁻¹`, the quantization of
the uniform symbol `decaySymbol n`, which is elliptic above every radius on each compact set. For
`r < 0` there is no constant `C` with `‖u‖_{H^0} ≤ C (‖T u‖_{H^0} + ‖u‖_{H^r})` for all
`u ∈ H^0`: the conclusion of `TauCeti.Symbol.IsUniformlyEllipticAbove.exists_norm_le` fails. -/
theorem not_exists_norm_le_inclusion (hn : n ≠ 0) {r : ℝ} (hr : r < 0)
    {T : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{(0 : ℝ) - 0}(CoordinateSpace n, ℂ)}
    (hT : T ∘L SchwartzMap.toBesselPotentialSpaceCLM 0 2 =
      SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℝ) - 0) 2 ∘L
        quantizeUniformCLM (decaySymbol n) isUniform_decaySymbol) :
    ¬∃ C, ∀ u : H^{0}(CoordinateSpace n, ℂ),
      ‖u‖ ≤ C * (‖T u‖ + ‖BesselPotentialSpace.inclusion hr.le u‖) := by
  rintro ⟨C, hC⟩
  refine not_exists_norm_le hn hr ⟨C, fun u ↦ ?_⟩
  have h := hC (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)
  rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM, ← ContinuousLinearMap.comp_apply,
    hT, ContinuousLinearMap.comp_apply, sub_self] at h
  exact h

/-- The symbol `decaySymbol n` of `(1 + ‖x‖²)⁻¹` on `ℝⁿ`, `n ≠ 0`, is not uniformly elliptic above
any radius, although it is elliptic above every radius on each compact set: otherwise the global
elliptic estimate `TauCeti.Symbol.IsUniformlyEllipticAbove.exists_norm_le` would hold for it. -/
theorem not_isUniformlyEllipticAbove_decaySymbol (hn : n ≠ 0) (R : ℝ) :
    ¬(decaySymbol n).IsUniformlyEllipticAbove R := fun h ↦
  let ⟨_, hT⟩ := SchwartzMap.hasSobolevExtension_iff.1
    (hasSobolevExtension_quantizeUniformCLM (decaySymbol n) isUniform_decaySymbol 0)
  not_exists_norm_le_inclusion hn (r := -1) (by norm_num) hT
    (h.exists_norm_le isUniform_decaySymbol (by norm_num) hT)

end TauCeti.GlobalEllipticRegularityExample
