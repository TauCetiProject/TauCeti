/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.Silverstein.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Complex.OneAddOfRealMul.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Function.DeLaValleePoussin
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Boundary values of the solution of Silverstein's equation

For a probability measure `ν` on the real line and `y > 0`, let `s(z)` be the solution with
`Im s(z) > 0` of Silverstein's equation `z = -s⁻¹ + y ∫ t / (1 + t s) dν` for `Im z > 0`. This file
proves that `s` extends continuously to the real axis without `0`. If `ν` is concentrated on
`[0, ∞)`, it also determines the behaviour at `0`: the limit is finite, and is then a positive real
number, exactly when `y (1 - ν {0}) > 1`.

With the kernel `g(t) = t s / (1 + t s)` the equation reads `y ∫ g dν = 1 + z s`, and in the open
upper half-plane its solutions satisfy `y ∫ |g|² dν < 1`. We call `s` a *boundary value* at a point
`z` if `Im s ≥ 0`, the equation holds and `y ∫ |g|² dν ≤ 1`. The proof has two parts.

* **Limits.** If `zₙ → z` and `s(zₙ) → s`, then the kernels are bounded in `L²(ν)`, so `ν` has no
  mass at the pole of the limiting kernel and the integrals converge. So `s` is a boundary value.
  By the Cauchy–Schwarz inequality `|1 + z s| ≤ √y`, so `s(zₙ)` stays bounded unless `z = 0`.
* **Uniqueness.** If `s₁ ≠ s₂` are boundary values at `z` with kernels `g₁` and `g₂`, subtracting
  the equations gives `y ∫ g₁ g₂ dν = 1`, so `y ∫ |g₁ - conj g₂|² dν ≤ 1 + 1 - 2 = 0`. Hence
  `s₁ = conj s₂`, and since both imaginary parts are nonnegative, `s₁ = s₂`.

## Main definitions

* `TauCeti.Probability.IsSilversteinBoundaryValue ν y z s`: `s` is a boundary value at `z`.

## Main results

* `TauCeti.Probability.isSilversteinBoundaryValue_iff`: in the open upper half-plane, the boundary
  values are the solutions of Silverstein's equation.
* `TauCeti.Probability.IsSilversteinBoundaryValue.eq_neg_inv_add_mul_integral`: boundary values
  satisfy Silverstein's equation, also on the real axis.
* `TauCeti.Probability.IsSilversteinBoundaryValue.unique`: uniqueness of boundary values.
* `TauCeti.Probability.exists_isSilversteinBoundaryValue_tendsto`: the solution tends to a boundary
  value at every `x ≠ 0` with `Im x ≥ 0`, and also at `0` if `y (1 - ν {0}) > 1`.
* `TauCeti.Probability.IsSilversteinBoundaryValue.exists_pos_eq_of_zero` and
  `TauCeti.Probability.tendsto_norm_atTop_of_isSilversteinSolution`: for `ν` on `[0, ∞)`, a
  boundary value at `0` is a positive real number, and the solution tends to infinity at `0` if
  `y (1 - ν {0}) ≤ 1`.

## References

* J. W. Silverstein, S.-I. Choi, *Analysis of the limiting spectral distribution of large
  dimensional random matrices*, J. Multivariate Anal. 54 (1995), 295–309, Theorem 1.1.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace TauCeti.Probability

variable {ν : Measure ℝ} {y : ℝ≥0} {z s s₁ s₂ : ℂ}

/-- `s` is a *boundary value* at `z` of the solution of Silverstein's equation with population law
`ν` and ratio `y`: it lies in the closed upper half-plane, the kernel `g(t) = t s / (1 + t s)`
satisfies `y ∫ g dν = 1 + z s`, which is Silverstein's equation multiplied by `s`, and
`y ∫ |g|² dν ≤ 1`. The last condition selects the limits of solutions in the open upper half-plane.
-/
structure IsSilversteinBoundaryValue (ν : Measure ℝ) (y : ℝ≥0) (z s : ℂ) : Prop where
  /-- The boundary value lies in the closed upper half-plane. -/
  im_nonneg : 0 ≤ s.im
  /-- The kernel `t s / (1 + t s)` has no pole on a set of positive measure. -/
  ae_one_add_mul_ne_zero : ∀ᵐ t : ℝ ∂ν, 1 + (t : ℂ) * s ≠ 0
  /-- The kernel is square integrable. -/
  memLp : MemLp (fun t : ℝ ↦ (t : ℂ) * s / (1 + t * s)) 2 ν
  /-- The bound for the second moment of the kernel. -/
  mul_integral_sq_norm_le_one : y * ∫ t, ‖(t : ℂ) * s / (1 + t * s)‖ ^ 2 ∂ν ≤ 1
  /-- Silverstein's equation, multiplied by `s`. -/
  mul_integral_eq : (y : ℂ) * ∫ t, (t : ℂ) * s / (1 + t * s) ∂ν = 1 + z * s

/-! ### Uniqueness -/

namespace IsSilversteinBoundaryValue

/-- A boundary value of the solution of Silverstein's equation is nonzero. -/
theorem ne_zero (h : IsSilversteinBoundaryValue ν y z s) : s ≠ 0 := by
  rintro rfl
  simpa using h.mul_integral_eq

/-- A boundary value satisfies Silverstein's equation. -/
theorem eq_neg_inv_add_mul_integral (h : IsSilversteinBoundaryValue ν y z s) :
    z = -s⁻¹ + y * ∫ t, (t : ℂ) / (1 + t * s) ∂ν := by
  have hker (t : ℝ) : (t : ℂ) * s / (1 + t * s) = s * (t / (1 + t * s)) := by ring
  have h1 := h.mul_integral_eq
  simp_rw [hker, integral_const_mul] at h1
  refine mul_left_cancel₀ h.ne_zero ?_
  linear_combination -h1 + mul_inv_cancel₀ h.ne_zero

/-- If there were two boundary values `s₁ ≠ s₂` at `z`, with kernels `g₁` and `g₂`, then
`y ∫ g₁ g₂ dν = 1`. -/
private lemma mul_integral_mul_eq_one [IsFiniteMeasure ν] (h₁ : IsSilversteinBoundaryValue ν y z s₁)
    (h₂ : IsSilversteinBoundaryValue ν y z s₂) (hne : s₁ ≠ s₂) :
    (y : ℂ) * ∫ t, (t : ℂ) * s₁ / (1 + t * s₁) * ((t : ℂ) * s₂ / (1 + t * s₂)) ∂ν = 1 := by
  have hI₁ := h₁.memLp.integrable one_le_two
  have hI₂ := h₂.memLp.integrable one_le_two
  have hae : ∀ᵐ t : ℝ ∂ν, s₂ * ((t : ℂ) * s₁ / (1 + t * s₁)) - s₁ * ((t : ℂ) * s₂ / (1 + t * s₂)) =
      (s₂ - s₁) * ((t : ℂ) * s₁ / (1 + t * s₁) * ((t : ℂ) * s₂ / (1 + t * s₂))) := by
    filter_upwards [h₁.ae_one_add_mul_ne_zero, h₂.ae_one_add_mul_ne_zero] with t ht₁ ht₂
    rw [← mul_div_assoc, ← mul_div_assoc, div_sub_div _ _ ht₁ ht₂, div_mul_div_comm,
      ← mul_div_assoc]
    congr 1
    ring
  have h := integral_congr_ae hae
  rw [integral_sub (hI₁.const_mul _) (hI₂.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  refine mul_left_cancel₀ (sub_ne_zero.2 hne.symm) ?_
  linear_combination -(y : ℂ) * h + s₂ * h₁.mul_integral_eq - s₁ * h₂.mul_integral_eq

/-- If `y ∫ g₁ g₂ dν = 1` for the kernels `g₁` and `g₂` of two boundary values, then `g₁ = conj g₂`
almost everywhere, since `y ∫ |g₁ - conj g₂|² dν ≤ 1 + 1 - 2`. -/
private lemma ae_eq_conj_of_mul_integral_mul_eq_one (h₁ : IsSilversteinBoundaryValue ν y z s₁)
    (h₂ : IsSilversteinBoundaryValue ν y z s₂) (hone : (y : ℂ) * ∫ t : ℝ,
      (t : ℂ) * s₁ / (1 + t * s₁) * ((t : ℂ) * s₂ / (1 + t * s₂)) ∂ν = 1) :
    ∀ᵐ t : ℝ ∂ν, (t : ℂ) * s₁ / (1 + t * s₁) = conj ((t : ℂ) * s₂ / (1 + t * s₂)) := by
  set g₁ := fun t : ℝ ↦ (t : ℂ) * s₁ / (1 + t * s₁)
  set g₂ := fun t : ℝ ↦ (t : ℂ) * s₂ / (1 + t * s₂)
  have hint : Integrable (fun t ↦ g₁ t * g₂ t) ν := h₁.memLp.integrable_mul h₂.memLp
  have hy : (0 : ℝ) < y := by
    refine y.coe_nonneg.lt_of_ne fun h0 ↦ ?_
    rw [← h0, ofReal_zero, zero_mul] at hone
    exact zero_ne_one hone
  have hsq (t : ℝ) : ‖g₁ t - conj (g₂ t)‖ ^ 2 =
      ‖g₁ t‖ ^ 2 + ‖g₂ t‖ ^ 2 - 2 * (g₁ t * g₂ t).re := by
    rw [← normSq_eq_norm_sq, normSq_sub, conj_conj, normSq_conj, normSq_eq_norm_sq,
      normSq_eq_norm_sq]
  have hre : ∫ t, (g₁ t * g₂ t).re ∂ν = (y : ℝ)⁻¹ := by
    have h : ∫ t, g₁ t * g₂ t ∂ν = ((y : ℝ)⁻¹ : ℝ) := by
      rw [ofReal_inv]
      exact eq_inv_of_mul_eq_one_right hone
    have := integral_re hint
    simp only [RCLike.re_eq_complex_re] at this
    rw [this, h, ofReal_re]
  have hi₁ : Integrable (fun t ↦ ‖g₁ t‖ ^ 2) ν := h₁.memLp.integrable_norm_pow two_ne_zero
  have hi₂ : Integrable (fun t ↦ ‖g₂ t‖ ^ 2) ν := h₂.memLp.integrable_norm_pow two_ne_zero
  have hi₃ : Integrable (fun t ↦ 2 * (g₁ t * g₂ t).re) ν := hint.re.const_mul 2
  have hD : Integrable (fun t ↦ ‖g₁ t - conj (g₂ t)‖ ^ 2) ν := by
    simp_rw [hsq]
    exact (hi₁.add hi₂).sub hi₃
  have hle : ∫ t, ‖g₁ t - conj (g₂ t)‖ ^ 2 ∂ν ≤ 0 := by
    simp_rw [hsq]
    rw [integral_sub (f := fun t ↦ ‖g₁ t‖ ^ 2 + ‖g₂ t‖ ^ 2) (hi₁.add hi₂) hi₃,
      integral_add hi₁ hi₂, integral_const_mul, hre]
    have e₁ := (le_div_iff₀' hy).2 h₁.mul_integral_sq_norm_le_one
    have e₂ := (le_div_iff₀' hy).2 h₂.mul_integral_sq_norm_le_one
    rw [one_div] at e₁ e₂
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hD).1
    (hle.antisymm (integral_nonneg fun _ ↦ sq_nonneg _))] with t ht
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ht))

/-- **Uniqueness of the boundary value.** At each point there is at most one boundary value of the
solution of Silverstein's equation. -/
theorem unique [IsFiniteMeasure ν] (h₁ : IsSilversteinBoundaryValue ν y z s₁)
    (h₂ : IsSilversteinBoundaryValue ν y z s₂) : s₁ = s₂ := by
  by_contra hne
  have hone := mul_integral_mul_eq_one h₁ h₂ hne
  have hts : ∀ᵐ t : ℝ ∂ν, (t : ℂ) * s₁ = t * conj s₂ := by
    filter_upwards [ae_eq_conj_of_mul_integral_mul_eq_one h₁ h₂ hone, h₁.ae_one_add_mul_ne_zero,
      h₂.ae_one_add_mul_ne_zero] with t h ht₁ ht₂
    have ht₂' : 1 + (t : ℂ) * conj s₂ ≠ 0 := by
      simpa using (map_ne_zero (starRingEnd ℂ)).2 ht₂
    simp only [map_div₀, map_mul, map_add, map_one, conj_ofReal] at h
    rw [div_eq_div_iff ht₁ ht₂'] at h
    linear_combination h
  have hex : ∃ t : ℝ, (t : ℂ) ≠ 0 ∧ (t : ℂ) * s₁ = t * conj s₂ := by
    by_contra! hcon
    have h0 : ∀ᵐ t : ℝ ∂ν,
        (t : ℂ) * s₁ / (1 + t * s₁) * ((t : ℂ) * s₂ / (1 + t * s₂)) = 0 := hts.mono fun t ht ↦ by
      have : (t : ℂ) = 0 := by_contra fun h ↦ hcon t h ht
      simp [this]
    rw [integral_congr_ae h0] at hone
    simp at hone
  obtain ⟨t, ht, h⟩ := hex
  have hconj := mul_left_cancel₀ ht h
  have him : s₁.im = -s₂.im := by rw [hconj, conj_im]
  have h0 : s₂.im = 0 := by linarith [h₁.im_nonneg, h₂.im_nonneg]
  exact hne (hconj.trans (conj_eq_iff_im.2 h0))

end IsSilversteinBoundaryValue

section Finite

variable [IsFiniteMeasure ν]

/-- In the open upper half-plane, a solution of Silverstein's equation is a boundary value. -/
theorem IsSilversteinSolution.isSilversteinBoundaryValue (h : IsSilversteinSolution ν y z s)
    (hz : 0 < z.im) : IsSilversteinBoundaryValue ν y z s := by
  have hker (t : ℝ) : (t : ℂ) * s / (1 + t * s) = s * (t / (1 + t * s)) := by ring
  refine ⟨h.im_pos.le, .of_forall fun t ↦
    slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane h.im_pos.ne' t), ?_, ?_, ?_⟩
  · simp_rw [hker]
    exact MemLp.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (‖s‖ * |s.im|⁻¹)
      (.of_forall fun t ↦ by
        rw [norm_mul]
        gcongr
        exact norm_ofReal_div_one_add_ofReal_mul_le h.im_pos.ne' t)
  · simp_rw [hker, norm_mul, mul_pow, integral_const_mul]
    rw [← mul_assoc]
    exact (h.mul_sq_norm_mul_integral_lt_one hz).le
  · simp_rw [hker, integral_const_mul]
    linear_combination -s * h.eq_neg_inv_add_mul_integral + mul_inv_cancel₀ h.ne_zero

/-- In the open upper half-plane, the boundary values are the solutions of Silverstein's
equation. -/
theorem isSilversteinBoundaryValue_iff (hz : 0 < z.im) :
    IsSilversteinBoundaryValue ν y z s ↔ IsSilversteinSolution ν y z s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isSilversteinBoundaryValue hz⟩
  -- A real boundary value would make the left side of the equation real, but not the right side.
  have him : s.im ≠ 0 := fun him ↦ by
    have hs : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have h1 := h.mul_integral_eq
    have hreal (t : ℝ) : (t : ℂ) * s / (1 + t * s) = ((t * s.re / (1 + t * s.re) : ℝ) : ℂ) := by
      rw [hs]
      push_cast
      rfl
    simp only [hreal, integral_complex_ofReal] at h1
    have h2 := congrArg Complex.im h1
    rw [im_ofReal_mul, ofReal_im, mul_zero, add_im, one_im, zero_add, mul_im, him, mul_zero,
      zero_add] at h2
    refine h.ne_zero (Complex.ext ?_ him)
    exact (mul_eq_zero.1 h2.symm).resolve_left hz.ne'
  exact ⟨h.im_nonneg.lt_of_ne' him, h.eq_neg_inv_add_mul_integral⟩

variable {zs ss : ℕ → ℂ}

omit [IsFiniteMeasure ν] in
/-- The `L²` seminorms of the kernels at solutions of Silverstein's equation are at most
`y^{-1/2}`. -/
private lemma eLpNorm_kernel_le (hy : y ≠ 0) (h : IsSilversteinBoundaryValue ν y z s) :
    eLpNorm (fun t : ℝ ↦ (t : ℂ) * s / (1 + t * s)) 2 ν ≤ ENNReal.ofReal (1 * √(y : ℝ)⁻¹) := by
  refine h.memLp.eLpNorm_two_le_ofReal_mul_sqrt zero_le_one ?_
  have hy' : (0 : ℝ) < y := by positivity
  rw [one_pow, one_mul, ← one_div, le_div_iff₀' hy']
  exact h.mul_integral_sq_norm_le_one

omit [IsFiniteMeasure ν] in
/-- Lower semicontinuity of the `L²` bound: if the kernels at boundary values tend almost everywhere
to `g`, then `g` is square integrable and `y ∫ |g|² dν ≤ 1`. -/
private lemma memLp_and_mul_integral_sq_norm_le_one_of_tendsto (hy : y ≠ 0)
    (hb : ∀ n, IsSilversteinBoundaryValue ν y (zs n) (ss n)) {g : ℝ → ℂ}
    (hlim : ∀ᵐ t : ℝ ∂ν, Tendsto (fun n ↦ (t : ℂ) * ss n / (1 + t * ss n)) atTop (𝓝 (g t))) :
    MemLp g 2 ν ∧ y * ∫ t, ‖g t‖ ^ 2 ∂ν ≤ 1 := by
  have hy' : (0 : ℝ) < y := by positivity
  have hmeas (n : ℕ) := (hb n).memLp.aestronglyMeasurable
  have hle := Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun n ↦ eLpNorm_kernel_le hy (hb n)) hmeas
    (aestronglyMeasurable_of_tendsto_ae _ hmeas hlim) hlim
  have hmem : MemLp g 2 ν :=
    (memLp_iff_eLpNorm_of_pos two_pos).2 (hle.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hmem, ?_⟩
  rwa [hmem.eLpNorm_two_eq_ofReal_sqrt_integral, one_mul,
    ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _),
    Real.sqrt_le_sqrt_iff (inv_nonneg.2 hy'.le), ← one_div, le_div_iff₀' hy'] at hle

/-- If `sₙ → s` and the kernels at `sₙ` are bounded in `L²(ν)`, then `ν` has no mass at a pole of
the kernel at `s`. -/
private lemma ae_one_add_mul_ne_zero_of_tendsto {C : ℝ} (hss : ∀ n, 0 < (ss n).im)
    (hmem : ∀ n, MemLp (fun t : ℝ ↦ (t : ℂ) * ss n / (1 + t * ss n)) 2 ν)
    (hC : ∀ n, ∫ t, ‖(t : ℂ) * ss n / (1 + t * ss n)‖ ^ 2 ∂ν ≤ C)
    (hs : Tendsto ss atTop (𝓝 s)) : ∀ᵐ t : ℝ ∂ν, 1 + (t : ℂ) * s ≠ 0 := by
  -- There is at most one pole `t₀`; the kernels at `sₙ` tend to infinity there.
  by_cases hex : ∃ t₀ : ℝ, 1 + (t₀ : ℂ) * s = 0
  swap
  · exact .of_forall fun t ht ↦ hex ⟨t, ht⟩
  obtain ⟨t₀, ht₀⟩ := hex
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at ht₀
  have hν : ν.real {t₀} = 0 := by
    by_contra hne
    have hpos : 0 < ν.real {t₀} := measureReal_nonneg.lt_of_ne' hne
    have hden : Tendsto (fun n ↦ 1 + (t₀ : ℂ) * ss n) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨ht₀ ▸ (hs.const_mul _).const_add 1, .of_forall fun n ↦
        slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane (hss n).ne' t₀)⟩
    have hnum : Tendsto (fun n ↦ ‖(t₀ : ℂ) * ss n‖) atTop (𝓝 1) := by
      have h := (hs.const_mul (t₀ : ℂ)).norm
      rwa [show (t₀ : ℂ) * s = -1 by linear_combination ht₀, norm_neg, norm_one] at h
    have htop : Tendsto (fun n ↦ ‖(t₀ : ℂ) * ss n / (1 + t₀ * ss n)‖ ^ 2) atTop atTop := by
      refine (tendsto_pow_atTop two_ne_zero).comp ?_
      simp_rw [div_eq_mul_inv, norm_mul _ (_)⁻¹]
      exact hnum.pos_mul_atTop one_pos (tendsto_norm_inv_nhdsNE_zero_atTop.comp hden)
    obtain ⟨n, hn⟩ := (htop.eventually_gt_atTop (C / ν.real {t₀})).exists
    have hle : ν.real {t₀} * ‖(t₀ : ℂ) * ss n / (1 + t₀ * ss n)‖ ^ 2 ≤ C := by
      refine le_trans ?_ (hC n)
      have h := setIntegral_le_integral (s := {t₀}) ((hmem n).integrable_norm_pow two_ne_zero)
        (.of_forall fun _ ↦ sq_nonneg _)
      rwa [integral_singleton, smul_eq_mul] at h
    rw [div_lt_iff₀' hpos] at hn
    exact hle.not_gt hn
  have h0 : ν {t₀} = 0 := (measureReal_eq_zero_iff).1 hν
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with t ht h
  refine ht (ofReal_injective (mul_right_cancel₀ hs0 ?_))
  linear_combination h - ht₀

/-- **Limits of solutions are boundary values.** -/
theorem isSilversteinBoundaryValue_of_tendsto (hy : y ≠ 0) (hzs : ∀ n, 0 < (zs n).im)
    (h : ∀ n, IsSilversteinSolution ν y (zs n) (ss n)) (hz : Tendsto zs atTop (𝓝 z))
    (hs : Tendsto ss atTop (𝓝 s)) : IsSilversteinBoundaryValue ν y z s := by
  have hb (n : ℕ) := (h n).isSilversteinBoundaryValue (hzs n)
  have hy' : (0 : ℝ) < y := by positivity
  have hle (n : ℕ) := (le_div_iff₀' hy').2 (hb n).mul_integral_sq_norm_le_one
  have hne := ae_one_add_mul_ne_zero_of_tendsto (fun n ↦ (h n).im_pos) (fun n ↦ (hb n).memLp)
    hle hs
  have hlim : ∀ᵐ t : ℝ ∂ν, Tendsto (fun n ↦ (t : ℂ) * ss n / (1 + t * ss n)) atTop
      (𝓝 ((t : ℂ) * s / (1 + t * s))) := hne.mono fun t ht ↦
    (hs.const_mul _).div ((hs.const_mul _).const_add _) ht
  obtain ⟨hmem, hsq⟩ := memLp_and_mul_integral_sq_norm_le_one_of_tendsto hy hb hlim
  refine ⟨ge_of_tendsto' ((continuous_im.tendsto s).comp hs) fun n ↦ (h n).im_pos.le, hne, hmem,
    hsq, ?_⟩
  have hint := (tendsto_integral_of_integral_norm_sq_le (.of_forall fun n ↦ (hb n).memLp)
    (.of_forall hle) (tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (hb n).memLp.aestronglyMeasurable) hlim)).const_mul (y : ℂ)
  simp_rw [(hb _).mul_integral_eq] at hint
  exact tendsto_nhds_unique hint ((hz.mul hs).const_add 1)

end Finite

section Limits

variable [IsProbabilityMeasure ν]

/-- A boundary value `s` at `z` satisfies `|1 + z s| ≤ √y`. -/
theorem IsSilversteinBoundaryValue.norm_one_add_mul_le (h : IsSilversteinBoundaryValue ν y z s) :
    ‖1 + z * s‖ ≤ √y := by
  refine Real.le_sqrt_of_sq_le ?_
  have hJ : ‖∫ t, (t : ℂ) * s / (1 + t * s) ∂ν‖ ^ 2 ≤ ∫ t, ‖(t : ℂ) * s / (1 + t * s)‖ ^ 2 ∂ν := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
    exact ConvexOn.map_integral_le (even_two.convexOn_pow (𝕜 := ℝ)) (continuous_pow 2).continuousOn
      isClosed_univ (.of_forall fun _ ↦ mem_univ _) (h.memLp.integrable one_le_two).norm
      (h.memLp.integrable_norm_pow two_ne_zero)
  rw [← h.mul_integral_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg y.coe_nonneg, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left hJ (sq_nonneg (y : ℝ)),
    mul_le_mul_of_nonneg_left h.mul_integral_sq_norm_le_one y.coe_nonneg]

/-- A boundary value `s` at `z ≠ 0` satisfies `|s| ≤ (1 + √y) / |z|`. -/
theorem IsSilversteinBoundaryValue.norm_le (h : IsSilversteinBoundaryValue ν y z s) (hz : z ≠ 0) :
    ‖s‖ ≤ (1 + √y) / ‖z‖ := by
  rw [le_div_iff₀' (norm_pos_iff.2 hz), ← norm_mul]
  calc ‖z * s‖ = ‖(1 + z * s) - 1‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖1 + z * s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + √y := by rw [norm_one, add_comm]; gcongr; exact h.norm_one_add_mul_le

variable {zs ss : ℕ → ℂ}

/-- If solutions `sₙ` of Silverstein's equation at `zₙ → z` tend to infinity, then `z = 0` and
`y (1 - ν {0}) ≤ 1`. -/
private lemma eq_zero_and_le_of_tendsto_atTop (hy : y ≠ 0) (hzs : ∀ n, 0 < (zs n).im)
    (h : ∀ n, IsSilversteinSolution ν y (zs n) (ss n)) (hz : Tendsto zs atTop (𝓝 z))
    (hs : Tendsto (fun n ↦ ‖ss n‖) atTop atTop) : z = 0 ∧ y * (1 - ν.real {0}) ≤ 1 := by
  have hb (n : ℕ) := (h n).isSilversteinBoundaryValue (hzs n)
  constructor
  · by_contra hz0
    have hprod : Tendsto (fun n ↦ ‖zs n‖ * ‖ss n‖) atTop atTop :=
      hz.norm.pos_mul_atTop (norm_pos_iff.2 hz0) hs
    obtain ⟨n, hn⟩ := (hprod.eventually_gt_atTop (1 + √y)).exists
    have h0 := ne_zero_of_im_pos (hzs n)
    exact hn.not_ge ((le_div_iff₀' (norm_pos_iff.2 h0)).1 ((hb n).norm_le h0))
  -- The kernels tend to the indicator function of the complement of `{0}`.
  have hlim : ∀ᵐ t : ℝ ∂ν, Tendsto (fun n ↦ (t : ℂ) * ss n / (1 + t * ss n)) atTop
      (𝓝 (({0}ᶜ : Set ℝ).indicator (fun _ ↦ (1 : ℂ)) t)) := by
    refine .of_forall fun t ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    have hne (n : ℕ) : 1 + (t : ℂ) * ss n ≠ 0 :=
      slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane (h n).im_pos.ne' t)
    have hinf : Tendsto (fun n ↦ ‖1 + (t : ℂ) * ss n‖) atTop atTop := by
      refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_atTop_add_const_right _ (-1)
        (hs.const_mul_atTop (abs_pos.2 ht)))
      have := norm_sub_norm_le ((t : ℂ) * ss n) (-1)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, norm_one, sub_neg_eq_add,
        add_comm _ (1 : ℂ)] at this
      linarith
    have h0 : Tendsto (fun n ↦ (1 + (t : ℂ) * ss n)⁻¹) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ (norm_inv _).le) hinf.inv_tendsto_atTop
    rw [Set.indicator_of_mem (by simpa using ht)]
    refine (sub_zero (1 : ℂ) ▸ h0.const_sub 1).congr fun n ↦ ?_
    field_simp [hne n]
    ring
  have hle := (memLp_and_mul_integral_sq_norm_le_one_of_tendsto hy hb hlim).2
  have hind (t : ℝ) : ‖({0}ᶜ : Set ℝ).indicator (fun _ ↦ (1 : ℂ)) t‖ ^ 2 =
      ({0}ᶜ : Set ℝ).indicator 1 t := by
    by_cases ht : t ∈ ({0}ᶜ : Set ℝ) <;> simp [ht]
  simp_rw [hind] at hle
  rwa [integral_indicator_one (measurableSet_singleton _).compl,
    probReal_compl_eq_one_sub (measurableSet_singleton _)] at hle

section Extension

variable {S : ℂ → ℂ} (hy : y ≠ 0) (hS : ∀ z, 0 < z.im → IsSilversteinSolution ν y z (S z))
include hy hS

/-- If the solutions `S (uₙ)` at points `uₙ → x` of the upper half-plane do not tend to infinity,
then a subsequence tends to a boundary value at `x`. -/
private lemma exists_tendsto_subseq {x : ℂ} {u : ℕ → ℂ}
    (hu : Tendsto u atTop (𝓝[{z | 0 < z.im}] x))
    (hinf : ¬ Tendsto (fun n ↦ ‖S (u n)‖) atTop atTop) :
    ∃ s, IsSilversteinBoundaryValue ν y x s ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ S (u (φ n))) atTop (𝓝 s) := by
  obtain ⟨hux, hupos⟩ := tendsto_nhdsWithin_iff.1 hu
  obtain ⟨R, hR⟩ : ∃ R, ∃ᶠ n in atTop, S (u n) ∈ Metric.ball (0 : ℂ) R := by
    simp only [tendsto_atTop, not_forall, not_eventually, not_le] at hinf
    simpa using hinf
  obtain ⟨φ, hφ, hφR⟩ := extraction_of_frequently_atTop (hR.and_eventually hupos)
  obtain ⟨s, -, ψ, hψ, hs⟩ := tendsto_subseq_of_bounded Metric.isBounded_ball fun n ↦ (hφR n).1
  exact ⟨s, isSilversteinBoundaryValue_of_tendsto hy (fun n ↦ (hφR (ψ n)).2)
    (fun n ↦ hS _ (hφR (ψ n)).2) (hux.comp (hφ.comp hψ).tendsto_atTop) hs, φ ∘ ψ, hφ.comp hψ, hs⟩

/-- **Continuous extension of the solution of Silverstein's equation.** At every `x ≠ 0` with
`Im x ≥ 0`, and also at `x = 0` if `y (1 - ν {0}) > 1`, the solution has a limit from the open
upper half-plane, and the limit is a boundary value. -/
theorem exists_isSilversteinBoundaryValue_tendsto {x : ℂ} (hx : 0 ≤ x.im)
    (hx₀ : x ≠ 0 ∨ 1 < y * (1 - ν.real {0})) :
    ∃ s, IsSilversteinBoundaryValue ν y x s ∧ Tendsto S (𝓝[{z | 0 < z.im}] x) (𝓝 s) := by
  have hsub {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝[{z | 0 < z.im}] x)) :=
    exists_tendsto_subseq hy hS hu fun hinf ↦ by
      obtain ⟨hux, hupos⟩ := tendsto_nhdsWithin_iff.1 hu
      obtain ⟨N, hN⟩ := eventually_atTop.1 hupos
      have h := eq_zero_and_le_of_tendsto_atTop hy (fun n ↦ hN (n + N) (Nat.le_add_left N n))
        (fun n ↦ hS _ (hN (n + N) (Nat.le_add_left N n)))
        (hux.comp (tendsto_add_atTop_nat N)) (hinf.comp (tendsto_add_atTop_nat N))
      exact hx₀.elim (fun h' ↦ h' h.1) fun h' ↦ h'.not_ge h.2
  have hne : (𝓝[{z : ℂ | 0 < z.im}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    rw [Complex.closure_setOfPred_lt_im]
    exact hx
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[{z : ℂ | 0 < z.im}] x)
  obtain ⟨s, hs, -⟩ := hsub hu
  refine ⟨s, hs, tendsto_of_subseq_tendsto fun v hv ↦ ?_⟩
  obtain ⟨s', hs', φ, -, hφ⟩ := hsub hv
  exact ⟨φ, hs.unique hs' ▸ hφ⟩

end Extension

end Limits

section Zero

namespace IsSilversteinBoundaryValue

private lemma coe_pos_of_zero (h : IsSilversteinBoundaryValue ν y 0 s) : (0 : ℝ) < y := by
  refine y.coe_nonneg.lt_of_ne' fun h0 ↦ ?_
  have h1 := h.mul_integral_eq
  rw [h0, ofReal_zero, zero_mul, zero_mul, add_zero] at h1
  exact zero_ne_one h1

/-- For a finite measure `ν` on `[0, ∞)`, a boundary value at `0` is a positive real number. -/
theorem exists_pos_eq_of_zero [IsFiniteMeasure ν] (h : IsSilversteinBoundaryValue ν y 0 s)
    (hν : ∀ᵐ t ∂ν, 0 ≤ t) : ∃ r : ℝ, 0 < r ∧ s = r := by
  have hs := h.ne_zero
  have hy : (0 : ℝ) < y := h.coe_pos_of_zero
  -- The kernel `g` satisfies `g - |g|² = s k` with `k ≥ 0`.
  set g := fun t : ℝ ↦ (t : ℂ) * s / (1 + t * s)
  set k := fun t : ℝ ↦ t / ‖1 + (t : ℂ) * s‖ ^ 2
  have hgi : Integrable g ν := h.memLp.integrable one_le_two
  have hgi₂ : Integrable (fun t ↦ ((‖g t‖ ^ 2 : ℝ) : ℂ)) ν :=
    (h.memLp.integrable_norm_pow two_ne_zero).ofReal
  have hgk : ∀ᵐ t : ℝ ∂ν, g t - ((‖g t‖ ^ 2 : ℝ) : ℂ) = s * (k t : ℂ) :=
    .of_forall fun t ↦ ofReal_mul_div_one_add_ofReal_mul_sub_sq_norm s t
  have hki : Integrable k ν := by
    have hc : Integrable (fun t ↦ (k t : ℂ)) ν := by
      refine ((hgi.sub hgi₂).const_mul s⁻¹).congr (hgk.mono fun t ht ↦ ?_)
      simp only [Pi.sub_apply]
      rw [ht, inv_mul_cancel_left₀ hs]
    simpa using hc.re
  have hint : (y : ℂ) * (s * ((∫ t, k t ∂ν : ℝ) : ℂ)) =
      ((1 - y * ∫ t, ‖g t‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    have h1 := integral_congr_ae hgk
    rw [integral_sub hgi hgi₂, integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal] at h1
    have h2 := h.mul_integral_eq
    push_cast
    linear_combination -(y : ℂ) * h1 + h2
  have hk0 : 0 ≤ᵐ[ν] k := hν.mono fun t ht ↦ div_nonneg ht (sq_nonneg _)
  have hK : 0 < ∫ t, k t ∂ν := by
    refine (integral_nonneg_of_ae hk0).lt_of_ne' fun h0 ↦ ?_
    have hz : ∀ᵐ t : ℝ ∂ν, g t = 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hk0 hki).1 h0,
        h.ae_one_add_mul_ne_zero] with t ht ht₁
      have h2 : ‖1 + (t : ℂ) * s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ht₁)
      have h3 : t = 0 := (div_eq_zero_iff.1 ht).resolve_right h2
      simp [g, h3]
    have h1 := h.mul_integral_eq
    rw [integral_congr_ae hz] at h1
    simp at h1
  have hyK : (0 : ℝ) < y * ∫ t, k t ∂ν := mul_pos hy hK
  have hs' : s = ((1 - y * ∫ t, ‖g t‖ ^ 2 ∂ν) / (y * ∫ t, k t ∂ν) : ℝ) := by
    rw [ofReal_div, eq_div_iff (ofReal_ne_zero.2 hyK.ne'), ← hint]
    push_cast
    ring
  refine ⟨_, (div_nonneg (sub_nonneg.2 h.mul_integral_sq_norm_le_one) hyK.le).lt_of_ne' ?_, hs'⟩
  intro h0
  exact hs (by rw [hs', h0, ofReal_zero])

variable [IsProbabilityMeasure ν]

/-- For a law `ν` on `[0, ∞)`, a boundary value at `0` exists only if `y (1 - ν {0}) > 1`. -/
theorem one_lt_mul_one_sub_of_zero (h : IsSilversteinBoundaryValue ν y 0 s) (hν : ∀ᵐ t ∂ν, 0 ≤ t) :
    1 < y * (1 - ν.real {0}) := by
  obtain ⟨r, hr, rfl⟩ := h.exists_pos_eq_of_zero hν
  by_contra! hle
  have hy : (0 : ℝ) < y := h.coe_pos_of_zero
  set g := fun t : ℝ ↦ t * r / (1 + t * r)
  have hgc (t : ℝ) : (t : ℂ) * r / (1 + t * r) = (g t : ℂ) := by
    simp only [g]
    push_cast
    rfl
  have hgi : Integrable g ν := by
    have := (h.memLp.integrable one_le_two).re
    simpa only [hgc, RCLike.re_eq_complex_re, ofReal_re] using this
  have hg1 : y * ∫ t, g t ∂ν = 1 := by
    have := h.mul_integral_eq
    simp only [hgc, integral_complex_ofReal, zero_mul, add_zero] at this
    exact_mod_cast this
  -- The kernel is at most the indicator function of `{0}ᶜ`, strictly so off `0`.
  have hi : Integrable (({0}ᶜ : Set ℝ).indicator (1 : ℝ → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton _).compl
  have hle' : 0 ≤ᵐ[ν] ({0}ᶜ : Set ℝ).indicator (1 : ℝ → ℝ) - g := by
    filter_upwards [hν] with t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [g]
    · have : (0 : ℝ) < 1 + t * r := by positivity
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.one_apply, g,
        indicator_of_mem (show t ∈ ({0}ᶜ : Set ℝ) from ht0), sub_nonneg]
      rw [div_le_one this]
      linarith
  have hint : ∫ t, (({0}ᶜ : Set ℝ).indicator (1 : ℝ → ℝ) - g) t ∂ν ≤ 0 := by
    rw [integral_sub' hi hgi, integral_indicator_one (measurableSet_singleton _).compl,
      probReal_compl_eq_one_sub (measurableSet_singleton _), sub_nonpos]
    refine le_of_mul_le_mul_left ?_ hy
    rwa [hg1]
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hle' (hi.sub hgi)).1
    (hint.antisymm (integral_nonneg_of_ae hle'))
  have hg0 : g =ᵐ[ν] 0 := by
    filter_upwards [hν, h0] with t ht ht'
    by_contra hne
    have ht0 : t ≠ 0 := fun h ↦ hne (by simp [g, h])
    have : (0 : ℝ) < 1 + t * r := by positivity
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.one_apply, g,
      indicator_of_mem (show t ∈ ({0}ᶜ : Set ℝ) from ht0), sub_eq_zero] at ht'
    rw [eq_div_iff this.ne'] at ht'
    linarith
  rw [integral_congr_ae hg0] at hg1
  simp at hg1

end IsSilversteinBoundaryValue

variable [IsProbabilityMeasure ν]

/-- For a law `ν` on `[0, ∞)` with `y (1 - ν {0}) ≤ 1`, the solutions of Silverstein's equation tend
to infinity at `0`. -/
theorem tendsto_norm_atTop_of_isSilversteinSolution {S : ℂ → ℂ} (hy : y ≠ 0)
    (hS : ∀ z, 0 < z.im → IsSilversteinSolution ν y z (S z)) (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    (h : y * (1 - ν.real {0}) ≤ 1) :
    Tendsto (fun z ↦ ‖S z‖) (𝓝[{z | 0 < z.im}] 0) atTop := by
  refine tendsto_of_subseq_tendsto fun u hu ↦ ?_
  by_cases hinf : Tendsto (fun n ↦ ‖S (u n)‖) atTop atTop
  · exact ⟨id, hinf⟩
  · obtain ⟨s, hs, -⟩ := exists_tendsto_subseq hy hS hu hinf
    exact absurd (hs.one_lt_mul_one_sub_of_zero hν) h.not_gt

end Zero

end TauCeti.Probability
