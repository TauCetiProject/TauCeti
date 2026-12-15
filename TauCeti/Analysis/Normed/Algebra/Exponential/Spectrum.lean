/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.PowerSeries
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Spectrum
import TauCeti.Analysis.Normed.Algebra.LeftRegularNorm

/-!
# The spectrum of the exponential and exponential decay in a complex Banach algebra

In a complex Banach algebra the spectrum of `exp a` is the image of the spectrum of `a` under
the exponential (`spectrum.map_exp`), by the spectral mapping theorem of the holomorphic
functional calculus applied to the exponential series.

Consequently, if every point of the spectrum of `a` has real part below `c`, then
`‖exp (t a)‖ ≤ K * exp ((c - α) t)` for all `t ≥ 0`, with constants `K, α > 0`
(`TauCeti.exists_norm_exp_smul_le_of_re_lt`); the case `c = 0` is the exponential decay of a
stable element (`TauCeti.exists_norm_exp_smul_le_of_re_neg`). The spectrum is compact, so its
real parts stay below `-β` for some `β > 0`; the spectrum of `exp (a + β)` then lies in the open
unit disc, Gelfand's formula bounds its powers, and `exp (t a) = exp (-β t) exp (t (a + β))`.
The norm of the unit is normalized by passing to the left regular renorming
`TauCeti.LeftRegularNorm`.

Conversely, if `exp (t a) → 0` as `t → ∞`, then every point `μ` of the spectrum of `a` has
negative real part (`TauCeti.re_neg_of_tendsto_exp_smul`): `exp (t μ)` lies in the spectrum of
`exp (t a)`, so its norm `exp (t re μ)` is at most `‖exp (t a)‖`. Together, `exp (t a) → 0` exactly
when the spectrum of `a` lies in the open left half-plane
(`TauCeti.tendsto_exp_smul_nhds_zero_iff`).

## Main results

* `spectrum.map_exp`: `spectrum ℂ (exp a) = exp '' spectrum ℂ a`.
* `TauCeti.norm_exp_add_algebraMap`: `‖exp (x + z)‖ = exp (re z) * ‖exp x‖` for a scalar `z`.
* `TauCeti.exists_norm_exp_smul_le_of_re_neg`: if `re μ < 0` on the spectrum of `a`, then
  `‖exp (t a)‖ ≤ K * exp (-α t)` for `t ≥ 0`, with `K, α > 0`.
* `TauCeti.tendsto_exp_smul_iff_forall_re_neg`: `exp (t a) → 0` as `t → +∞` if and only if
  every spectral value of `a` has negative real part.
* `TauCeti.exists_norm_exp_smul_le_of_re_lt`: if `re μ < c` on the spectrum of `a`, then
  `‖exp (t a)‖ ≤ K * exp ((c - α) t)` for `t ≥ 0`, with `K, α > 0`.
* `TauCeti.tendsto_exp_smul_nhds_zero_iff`: `exp (t a) → 0` as `t → ∞` if and only if `re μ < 0`
  on the spectrum of `a`.

## References

* J. B. Conway, *A Course in Functional Analysis*, second edition, VII.4, Theorem 4.10
  (spectral mapping theorem).

The decay bound is adapted from B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>),
file `NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean`
(`exists_norm_exp_smul_le_of_spectrum_re_neg`), generalized from matrices to complex Banach
algebras.
-/

public section

open Filter NormedSpace Set Topology

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- **Spectral mapping theorem for the exponential.** In a complex Banach algebra the spectrum of
`exp a` is the image of the spectrum of `a` under the exponential. -/
theorem spectrum.map_exp (a : 𝔸) : spectrum ℂ (exp a) = exp '' spectrum ℂ a := by
  have hr : spectrum ℂ a ⊆ Metric.eball 0
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((n.factorial : ℂ)⁻¹)).radius := by
    rw [← expSeries_eq_ofScalars, expSeries_radius_eq_top, Metric.eball_top]
    exact subset_univ _
  have h := TauCeti.holomorphicCalculus_ofScalarsSum _ 0 hr
  rw [map_zero, sub_zero] at h
  rw [exp_eq_ofScalarsSum ℂ, ← h, TauCeti.spectrum_holomorphicCalculus_ofFun]
  congr 1
  funext z
  rw [sub_zero, exp_eq_ofScalarsSum ℂ]

namespace TauCeti

/-- **Shifting by a scalar.** Adding the scalar `z` to `x` multiplies the norm of `exp x` by
`exp (re z)`. -/
theorem norm_exp_add_algebraMap (x : 𝔸) (z : ℂ) :
    ‖exp (x + algebraMap ℂ 𝔸 z)‖ = Real.exp z.re * ‖exp x‖ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ _
  rw [exp_add_of_commute (Algebra.commute_algebraMap_right _ _), ← algebraMap_exp_comm]
  simp [Algebra.algebraMap_eq_smul_one, norm_smul, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp]

/-- The decay bound for an algebra whose unit has norm at most one. -/
private theorem exists_norm_exp_smul_le_of_re_neg_of_norm_one_le [Nontrivial 𝔸]
    (h_one : ‖(1 : 𝔸)‖ ≤ 1) (a : 𝔸) (ha : ∀ μ ∈ spectrum ℂ a, μ.re < 0) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • a)‖ ≤ K * Real.exp (-α * t) := by
  -- The spectrum is compact, so its real parts stay below some `-β < 0`.
  obtain ⟨β, hβ, hβa⟩ : ∃ β : ℝ, 0 < β ∧ ∀ μ ∈ spectrum ℂ a, μ.re < -β := by
    obtain ⟨μ₀, hμ₀, hmax⟩ := (spectrum.isCompact ℂ a).exists_isMaxOn (spectrum.nonempty a)
      Complex.continuous_re.continuousOn
    have := ha μ₀ hμ₀
    refine ⟨-μ₀.re / 2, by linarith, fun μ hμ ↦ ?_⟩
    have hμμ₀ : μ.re ≤ μ₀.re := isMaxOn_iff.1 hmax μ hμ
    linarith
  -- The spectrum of `exp N` for `N = a + β` lies in the open unit disc.
  set N : 𝔸 := a + algebraMap ℂ 𝔸 β with hN
  have hspec : ∀ z ∈ spectrum ℂ (exp N), ‖z‖₊ < 1 := by
    intro z hz
    rw [spectrum.map_exp, hN, ← spectrum.add_singleton_eq] at hz
    obtain ⟨_, ⟨μ, hμ, _, rfl, rfl⟩, rfl⟩ := hz
    have hre : μ.re + β < 0 := by linarith [hβa μ hμ]
    simpa [← NNReal.coe_lt_coe, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp] using hre
  -- By Gelfand's formula the powers of `exp N` are bounded.
  have hρ := spectrum.spectralRadius_lt_of_forall_lt _ (r := 1) fun z hz ↦ by
    simpa [eNorm_eq_nnNorm] using ENNReal.coe_lt_coe.2 (hspec z hz)
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.coe_one, ENNReal.ofReal_lt_one] at hρ
  obtain ⟨C, hC0, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt _ hρ
  simp only [one_pow, mul_one] at hC
  refine ⟨C * Real.exp ‖N‖, β, by positivity, hβ, fun t ht ↦ ?_⟩
  -- Undo the shift: `exp (t • a) = exp (t • N) * exp (-β t)`.
  have haN : (t : ℂ) • a = (t : ℂ) • N + algebraMap ℂ 𝔸 (-((t : ℂ) * β)) := by
    rw [hN, smul_add, map_neg, map_mul, ← Algebra.smul_def, add_neg_cancel_right]
  have hre : (-((t : ℂ) * β)).re = -β * t := by simp [mul_comm]
  rw [haN, norm_exp_add_algebraMap, hre, mul_comm]
  gcongr
  exact norm_exp_smul_le_mul_exp_norm_of_norm_exp_pow_le h_one hC ht

/-- **Exponential decay of a stable element.** If every point of the spectrum of an element `a`
of a complex Banach algebra has negative real part, then `‖exp (t a)‖ ≤ K * exp (-α t)` for all
`t ≥ 0`, with constants `K, α > 0`. -/
theorem exists_norm_exp_smul_le_of_re_neg (a : 𝔸) (ha : ∀ μ ∈ spectrum ℂ a, μ.re < 0) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • a)‖ ≤ K * Real.exp (-α * t) := by
  rcases subsingleton_or_nontrivial 𝔸 with h𝔸 | h𝔸
  · refine ⟨1, 1, one_pos, one_pos, fun t _ ↦ ?_⟩
    rw [Subsingleton.elim (exp ((t : ℂ) • a)) 0, norm_zero]
    positivity
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ _
  -- Pass to the left regular renorming, where the unit has norm at most one.
  set e := LeftRegularNorm.equiv ℂ 𝔸
  let +nondep : NormedAlgebra ℚ (LeftRegularNorm ℂ 𝔸) := .restrictScalars ℚ ℂ _
  have : Nontrivial (LeftRegularNorm ℂ 𝔸) := e.injective.nontrivial
  have h_one : ‖(1 : LeftRegularNorm ℂ 𝔸)‖ ≤ 1 := by
    rw [← map_one e, LeftRegularNorm.norm_equiv]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  obtain ⟨K, α, hK, hα, h⟩ := exists_norm_exp_smul_le_of_re_neg_of_norm_one_le h_one (e a)
    (by rwa [AlgEquiv.spectrum_eq])
  refine ⟨K * ‖(1 : 𝔸)‖, α, mul_pos hK (norm_pos_iff.2 one_ne_zero), hα, fun t ht ↦ ?_⟩
  calc ‖exp ((t : ℂ) • a)‖ ≤ ‖e (exp ((t : ℂ) • a))‖ * ‖(1 : 𝔸)‖ :=
        LeftRegularNorm.norm_le_norm_equiv_mul_norm_one ℂ 𝔸 _
    _ ≤ K * Real.exp (-α * t) * ‖(1 : 𝔸)‖ := by
        rw [← ContinuousAlgEquiv.coe_toAlgEquiv, map_exp _ e.continuous, map_smul]
        gcongr
        exact h t ht
    _ = K * ‖(1 : 𝔸)‖ * Real.exp (-α * t) := by ring

open Filter Topology in
/-- In a complex Banach algebra, `exp (t a)` tends to zero as `t → +∞` if and only if the
spectrum of `a` lies in the open left half-plane. -/
theorem tendsto_exp_smul_iff_forall_re_neg (a : 𝔸) :
    Tendsto (fun t : ℝ ↦ exp ((t : ℂ) • a)) atTop (𝓝 0) ↔ ∀ μ ∈ spectrum ℂ a, μ.re < 0 := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  constructor
  · intro h μ hμ
    -- At just one positive time with norm below one, every spectral value has shrunk.
    obtain ⟨t, ht, hlt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (h.eventually (gt_mem_nhds one_pos))).exists
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hs : (t : ℂ) * μ ∈ spectrum ℂ ((t : ℂ) • a) := by
      simpa [Units.smul_mk0] using (spectrum.smul_mem_smul_iff (r := Units.mk0 _ ht')).2 hμ
    have he : exp ((t : ℂ) * μ) ∈ spectrum ℂ (exp ((t : ℂ) • a)) := by
      rw [spectrum.map_exp]
      exact ⟨_, hs, rfl⟩
    have hneg : t * μ.re < 0 := by
      simpa [← Complex.exp_eq_exp_ℂ, Complex.norm_exp] using
        (spectrum.norm_le_norm_of_mem he).trans_lt hlt
    exact neg_of_mul_neg_right hneg ht.le
  · intro ha
    obtain ⟨K, α, _, hα, hb⟩ := exists_norm_exp_smul_le_of_re_neg a ha
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 0).mono hb) ?_
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul K

/-- **Exponential bound from a spectral half-plane.** If every point of the spectrum of an
element `a` of a complex Banach algebra has real part less than `c`, then
`‖exp (t a)‖ ≤ K * exp ((c - α) t)` for all `t ≥ 0`, with constants `K, α > 0`. -/
theorem exists_norm_exp_smul_le_of_re_lt (a : 𝔸) {c : ℝ} (ha : ∀ μ ∈ spectrum ℂ a, μ.re < c) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      ‖exp ((t : ℂ) • a)‖ ≤ K * Real.exp ((c - α) * t) := by
  obtain ⟨K, α, hK, hα, h⟩ := exists_norm_exp_smul_le_of_re_neg (a - algebraMap ℂ 𝔸 c)
    fun μ hμ ↦ by
      rw [← spectrum.sub_singleton_eq] at hμ
      obtain ⟨μ, hμ, _, rfl, rfl⟩ := hμ
      rw [Complex.sub_re, Complex.ofReal_re, sub_neg]
      exact ha μ hμ
  refine ⟨K, α, hK, hα, fun t ht ↦ ?_⟩
  -- Undo the shift: `exp (t • a) = exp (c t) * exp (t • (a - c))`.
  have hac : (t : ℂ) • a = (t : ℂ) • (a - algebraMap ℂ 𝔸 c) + algebraMap ℂ 𝔸 ((t : ℂ) * c) := by
    rw [smul_sub, map_mul, ← Algebra.smul_def, sub_add_cancel]
  rw [hac, norm_exp_add_algebraMap, ← Complex.ofReal_mul, Complex.ofReal_re]
  calc _ ≤ Real.exp (t * c) * (K * Real.exp (-α * t)) := by gcongr; exact h t ht
    _ = K * Real.exp (t * c + -α * t) := by rw [Real.exp_add]; ring
    _ = K * Real.exp ((c - α) * t) := by ring_nf

/-- **Stability from decay.** If `exp (t a)` tends to `0` as `t → ∞`, then every point of the
spectrum of `a` has negative real part. -/
theorem re_neg_of_tendsto_exp_smul (a : 𝔸)
    (h : Tendsto (fun t : ℝ ↦ exp ((t : ℂ) • a)) atTop (𝓝 0)) :
    ∀ μ ∈ spectrum ℂ a, μ.re < 0 := by
  intro μ hμ
  -- The norm of `exp (t a)` is below `1` at some time `t ≥ 1`.
  obtain ⟨t, hnorm, ht⟩ := ((NormedAddGroup.tendsto_nhds_zero.1 h 1 one_pos).and
    (eventually_ge_atTop 1)).exists
  -- `exp (t μ)` is in the spectrum of `exp (t a)`, so its norm `exp (t re μ)` is below `1`.
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hmem : Complex.exp ((t : ℂ) * μ) ∈ spectrum ℂ (exp ((t : ℂ) • a)) := by
    rw [spectrum.map_exp]
    refine ⟨(t : ℂ) * μ, ?_, by rw [Complex.exp_eq_exp_ℂ]⟩
    simpa [Units.smul_def] using (spectrum.smul_mem_smul_iff (r := Units.mk0 (t : ℂ) ht0)).2 hμ
  have hlt := (spectrum.norm_le_norm_of_mem hmem).trans_lt hnorm
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Real.exp_lt_one_iff] at hlt
  exact neg_of_mul_neg_right hlt (by positivity)

/-- **Stability and decay.** In a complex Banach algebra, `exp (t a)` tends to `0` as `t → ∞` if
and only if every point of the spectrum of `a` has negative real part. -/
theorem tendsto_exp_smul_nhds_zero_iff (a : 𝔸) :
    Tendsto (fun t : ℝ ↦ exp ((t : ℂ) • a)) atTop (𝓝 0) ↔ ∀ μ ∈ spectrum ℂ a, μ.re < 0 := by
  refine ⟨re_neg_of_tendsto_exp_smul a, fun ha ↦ ?_⟩
  obtain ⟨K, α, -, hα, h⟩ := exists_norm_exp_smul_le_of_re_neg a ha
  have hlim : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα))).const_mul K
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht using h t ht

end TauCeti
