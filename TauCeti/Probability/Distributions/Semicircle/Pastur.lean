/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.IterateContraction
import TauCeti.MeasureTheory.Measure.ResolventTransform.Ward
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# The Pastur equation

Let `ν` be a finite measure on `ℝ`, `t ≥ 0` and `z` in the upper half-plane. The *Pastur
equation* asks for `m` in the upper half-plane with

`m = ∫ (x - z - t m)⁻¹ dν(x)`, that is, `m = m_ν(z + t m)`,

where `m_ν` is the resolvent transform `MeasureTheory.resolventTransform ν`. When `ν` is the
limiting spectral law of deterministic Hermitian matrices `Dₙ`, the resolvent transform of the
limiting spectral law of the deformed Wigner matrices `Dₙ + √t Hₙ`, that is, of the free
convolution of `ν` with the semicircle law of variance `t`, solves it (Pastur 1972). This file
proves that the solution is unique and, for a nonzero finite measure, that it exists and is the
limit of the fixed-point iteration `m ↦ m_ν(z + t m)` from any point of the closed upper
half-plane. For `t = 0` the solution is `m_ν(z)`, and for `ν = δ_a` the equation is the quadratic
equation `t m² + (z - a) m + 1 = 0` of the semicircle law of centre `a` and variance `t`, whose
transform is therefore the unique solution.

Write `w = z + t m` and `J(w) = ∫ |x - w|⁻² dν(x)`. By the Ward identity
`Im m_ν(w) = Im w J(w)` (`MeasureTheory.im_resolventTransform_eq_mul_integral_sq_norm_resolvent`),
a solution has `Im m = (Im z + t Im m) J(w)`, so `t J(w) < 1` when `Im z > 0`. For two solutions,
the resolvent identity gives `m₁ - m₂ = t (m₁ - m₂) ∫ (x - w₁)⁻¹ (x - w₂)⁻¹ dν(x)`, and the
Cauchy–Schwarz inequality bounds the integral by `(J(w₁) J(w₂))^(1/2) < t⁻¹`, so `m₁ = m₂`.

For existence, the map `Φ(m) = m_ν(z + t m)` sends the closed upper half-plane into the region
`Im z |m|² ≤ ν(ℝ) Im m` of the upper half-plane, on which `Im m ≤ |m| ≤ ν(ℝ) / Im z`. The same
two inequalities give `|Φ m₁ - Φ m₂|² Im m₁ Im m₂ ≤ c² |m₁ - m₂|² Im Φ(m₁) Im Φ(m₂)` there, with
`c = t ν(ℝ) / ((Im z)² + t ν(ℝ)) < 1`, so the iterates converge
(`Complex.exists_tendsto_iterate_of_sq_norm_sub_mul_im_le`) and their limit is a fixed point. Both
arguments follow those for Silverstein's equation of sample covariance matrices in
`TauCeti.Probability.Distributions.MarchenkoPastur.Silverstein.Basic`.

## Main definitions

* `TauCeti.Probability.IsPasturSolution ν t z m`: `m` lies in the upper half-plane and solves the
  Pastur equation `m = m_ν(z + t m)`.

## Main results

* `TauCeti.Probability.IsPasturSolution.eq_integral_inv_sub`: the equation in the form
  `m = ∫ (x - z - t m)⁻¹ dν(x)`.
* `TauCeti.Probability.IsPasturSolution.im_eq`: the imaginary part of the equation.
* `TauCeti.Probability.IsPasturSolution.mul_integral_sq_norm_resolvent_lt_one`: the strict bound
  `t ∫ |x - z - t m|⁻² dν < 1`.
* `TauCeti.Probability.IsPasturSolution.norm_le`: every solution has `|m| ≤ ν(ℝ) / Im z`.
* `TauCeti.Probability.IsPasturSolution.unique`: there is at most one solution.
* `TauCeti.Probability.existsUnique_isPasturSolution`: for a nonzero finite measure there is
  exactly one solution.
* `TauCeti.Probability.IsPasturSolution.tendsto_iterate`: the iterates of `m ↦ m_ν(z + t m)`
  converge to the solution from any point of the closed upper half-plane.
* `TauCeti.Probability.IsPasturSolution.tendsto_of_tendsto_sub`: points of the closed upper
  half-plane that solve the equations of weakly convergent probability measures up to a vanishing
  error converge to the solution of the limiting equation.
* `TauCeti.Probability.IsPasturSolution.tendsto`: the solution depends continuously on `t` and `z`.
* `TauCeti.Probability.IsPasturSolution.hasDerivAt`,
  `TauCeti.Probability.IsPasturSolution.hasDerivWithinAt_variance`: with `w = z + t m`, the solution
  has the derivatives `m_ν'(w) / (1 - t m_ν'(w))` in `z` and `m m_ν'(w) / (1 - t m_ν'(w))` in `t`.
* `TauCeti.Probability.isPasturSolution_zero_variance_iff`: for `t = 0` the solution is `m_ν(z)`.
* `TauCeti.Probability.isPasturSolution_dirac_iff`: for `ν = δ_a` the equation is
  `t m² + (z - a) m + 1 = 0`.
* `TauCeti.Probability.isPasturSolution_dirac_iff_eq_resolventTransform_semicircleReal`: for
  `ν = δ_a` the solution is the resolvent transform of `semicircleReal a t`.

## References

* L. A. Pastur, *On the spectrum of random matrices*, Theoret. and Math. Phys. 10 (1972), 67–74.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §5.4.
-/

public section

noncomputable section

open MeasureTheory Complex Filter
open scoped NNReal Topology

namespace TauCeti.Probability

variable {ν : Measure ℝ} {t : ℝ≥0} {z m m₁ m₂ : ℂ}

/-- `m` solves the *Pastur equation* for the measure `ν`, the variance `t` and the spectral
parameter `z`: it lies in the upper half-plane and `m = m_ν(z + t m)`, that is,
`m = ∫ (x - z - t m)⁻¹ dν(x)`. For deterministic Hermitian matrices `Dₙ` with limiting spectral law
`ν`, the resolvent transform of the limiting spectral law of `Dₙ + √t Hₙ`, with `Hₙ` a Wigner
matrix, solves it (Pastur 1972). -/
@[mk_iff]
structure IsPasturSolution (ν : Measure ℝ) (t : ℝ≥0) (z m : ℂ) : Prop where
  /-- The solution lies in the upper half-plane. -/
  im_pos : 0 < m.im
  /-- The Pastur equation. -/
  eq_resolventTransform : m = resolventTransform ν (z + t * m)

/-- The imaginary part of `z + t m` is `Im z + t Im m`. -/
private lemma im_add_mul (z m : ℂ) (t : ℝ≥0) : (z + t * m).im = z.im + t * m.im := by
  simp

/-- For `Im z > 0` and `Im m ≥ 0`, the point `z + t m` lies in the upper half-plane. -/
private lemma im_add_mul_pos (hz : 0 < z.im) (hm : 0 ≤ m.im) : 0 < (z + t * m).im := by
  rw [im_add_mul]
  positivity

/-- For `Im m ≥ 0`, the point `z + t m` lies at least as high as `z`. In the Pastur equation this
bounds the point at which `m_ν` is evaluated away from the real axis. -/
theorem im_le_im_add_mul_of_nonneg (hm : 0 ≤ m.im) : z.im ≤ (z + t * m).im := by
  rw [im_add_mul]
  exact le_add_of_nonneg_right (mul_nonneg t.coe_nonneg hm)

namespace IsPasturSolution

/-- At a solution `m` of the Pastur equation, the point `z + t m` at which `m_ν` is evaluated lies
at least as high as `z`. -/
theorem im_le_im_add_mul (h : IsPasturSolution ν t z m) : z.im ≤ (z + t * m).im :=
  im_le_im_add_mul_of_nonneg h.im_pos.le

/-- The Pastur equation of the zero measure has no solution. -/
theorem ne_zero (h : IsPasturSolution ν t z m) : ν ≠ 0 := by
  rintro rfl
  have h₀ := h.eq_resolventTransform
  rw [resolventTransform_zero_measure, Pi.zero_apply] at h₀
  simpa [h₀] using h.im_pos

/-- The Pastur equation in integral form: `m = ∫ (x - z - t m)⁻¹ dν(x)`. -/
theorem eq_integral_inv_sub (h : IsPasturSolution ν t z m) :
    m = ∫ x, ((x : ℂ) - z - t * m)⁻¹ ∂ν := by
  conv_lhs => rw [h.eq_resolventTransform, resolventTransform_apply]
  simp_rw [Complex.resolvent_real_eq_inv, sub_add_eq_sub_sub]

variable [IsFiniteMeasure ν]

/-- The imaginary part of the Pastur equation:
`Im m = (Im z + t Im m) ∫ |x - z - t m|⁻² dν(x)`. -/
theorem im_eq (h : IsPasturSolution ν t z m) :
    m.im = (z.im + t * m.im) * ∫ x, ‖resolvent (z + t * m) x‖ ^ 2 ∂ν := by
  conv_lhs => rw [h.eq_resolventTransform]
  rw [im_resolventTransform_eq_mul_integral_sq_norm_resolvent, im_add_mul]

/-- At a solution with `Im z > 0`, `t ∫ |x - z - t m|⁻² dν(x) < 1`. -/
theorem mul_integral_sq_norm_resolvent_lt_one (h : IsPasturSolution ν t z m) (hz : 0 < z.im) :
    t * ∫ x, ‖resolvent (z + t * m) x‖ ^ 2 ∂ν < 1 := by
  have hw : 0 < z.im + t * m.im := by have := h.im_pos; positivity
  set J := ∫ x, ‖resolvent (z + t * m) x‖ ^ 2 ∂ν
  -- By the imaginary part of the equation, `(t J - 1) (Im z + t Im m) = -Im z < 0`.
  have key : ((t : ℝ) * J - 1) * (z.im + t * m.im) = -z.im := by
    linear_combination -(t : ℝ) * h.im_eq
  by_contra hc
  have := mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) hw.le
  linarith

/-- For `Im z > 0`, every solution of the Pastur equation satisfies `|m| ≤ ν(ℝ) / Im z`. -/
theorem norm_le (h : IsPasturSolution ν t z m) (hz : 0 < z.im) :
    ‖m‖ ≤ ν.real Set.univ / z.im := by
  have hw := im_add_mul_pos (t := t) hz h.im_pos.le
  have hle := norm_resolventTransform_le (μ := ν) hw.ne'
  rw [← h.eq_resolventTransform, abs_of_pos hw, inv_mul_eq_div] at hle
  exact hle.trans (div_le_div_of_nonneg_left measureReal_nonneg hz h.im_le_im_add_mul)

/-- *Uniqueness of the solution of the Pastur equation*: for a finite measure `ν`, `t ≥ 0` and `z`
in the upper half-plane, the equation `m = ∫ (x - z - t m)⁻¹ dν(x)` has at most one solution `m`
in the upper half-plane. -/
theorem unique (h₁ : IsPasturSolution ν t z m₁) (h₂ : IsPasturSolution ν t z m₂)
    (hz : 0 < z.im) : m₁ = m₂ := by
  by_contra hne
  have hw₁ := im_add_mul_pos (t := t) hz h₁.im_pos.le
  have hw₂ := im_add_mul_pos (t := t) hz h₂.im_pos.le
  set I := ∫ x, resolvent (z + t * m₁) x * resolvent (z + t * m₂) x ∂ν
  -- Subtracting the two equations gives `1 = t ∫ (x - w₁)⁻¹ (x - w₂)⁻¹ dν(x)`.
  have hone : 1 = (t : ℂ) * I := by
    have h : (m₁ - m₂) * (1 - t * I) = 0 := by
      have e := resolventTransform_sub_resolventTransform (μ := ν) hw₁.ne' hw₂.ne'
      rw [← h₁.eq_resolventTransform, ← h₂.eq_resolventTransform] at e
      linear_combination e
    linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)
  -- Bound the right side by the Cauchy–Schwarz inequality.
  have ha₁ := h₁.mul_integral_sq_norm_resolvent_lt_one hz
  have ha₂ := h₂.mul_integral_sq_norm_resolvent_lt_one hz
  have hb₂ : 0 ≤ t * ∫ x, ‖resolvent (z + t * m₂) x‖ ^ 2 ∂ν := by
    have := integral_nonneg (μ := ν) fun x : ℝ ↦ sq_nonneg ‖resolvent (z + t * m₂) x‖
    positivity
  have hsq : (1 : ℝ) ≤ (t * ∫ x, ‖resolvent (z + t * m₁) x‖ ^ 2 ∂ν) *
      (t * ∫ x, ‖resolvent (z + t * m₂) x‖ ^ 2 ∂ν) := by
    have hCS := norm_integral_resolvent_mul_resolvent_sq_le (μ := ν) hw₁.ne' hw₂.ne'
    have hn : ‖(t : ℂ) * I‖ ^ 2 = (t : ℝ) ^ 2 * ‖I‖ ^ 2 := by simp [mul_pow]
    calc (1 : ℝ) = ‖(t : ℂ) * I‖ ^ 2 := by rw [← hone, norm_one, one_pow]
      _ ≤ _ := by rw [hn]; nlinarith [mul_le_mul_of_nonneg_left hCS (sq_nonneg (t : ℝ))]
  nlinarith [mul_nonneg (sub_nonneg.2 ha₁.le) hb₂]

end IsPasturSolution

/-! ### Existence by iteration -/

section Existence

variable [IsFiniteMeasure ν]

/-- For `Im z > 0`, the map `m ↦ m_ν(z + t m)` sends the closed upper half-plane into the region
`Im z |m|² ≤ ν(ℝ) Im m` of the upper half-plane. -/
private lemma mapsTo_region (hν : ν ≠ 0) (hz : 0 < z.im) (hm : 0 ≤ m.im) :
    0 < (resolventTransform ν (z + t * m)).im ∧
      z.im * ‖resolventTransform ν (z + t * m)‖ ^ 2 ≤
        ν.real Set.univ * (resolventTransform ν (z + t * m)).im := by
  have hw := im_add_mul_pos (t := t) hz hm
  refine ⟨im_resolventTransform_pos hν hw, le_trans ?_ (mul_sq_norm_resolventTransform_le_mul_im
    hw.le)⟩
  gcongr
  rw [im_add_mul]
  have : 0 ≤ (t : ℝ) * m.im := by positivity
  linarith

/-- The contraction estimate for `Φ(m) = m_ν(z + t m)`: for `m₁`, `m₂` in the closed upper
half-plane, `|Φ m₁ - Φ m₂|² Im m₁ Im m₂ ≤ |m₁ - m₂|² (t Im m₁ J₁) (t Im m₂ J₂)`, where
`Jᵢ = ∫ |x - z - t mᵢ|⁻² dν(x)`. -/
private lemma sq_norm_sub_mul_le (hz : 0 < z.im) (hm₁ : 0 ≤ m₁.im) (hm₂ : 0 ≤ m₂.im) :
    ‖resolventTransform ν (z + t * m₁) - resolventTransform ν (z + t * m₂)‖ ^ 2 *
        (m₁.im * m₂.im) ≤
      ‖m₁ - m₂‖ ^ 2 * ((t * (m₁.im * ∫ x, ‖resolvent (z + t * m₁) x‖ ^ 2 ∂ν)) *
        (t * (m₂.im * ∫ x, ‖resolvent (z + t * m₂) x‖ ^ 2 ∂ν))) := by
  have hw₁ := im_add_mul_pos (t := t) hz hm₁
  have hw₂ := im_add_mul_pos (t := t) hz hm₂
  rw [resolventTransform_sub_resolventTransform hw₁.ne' hw₂.ne', add_sub_add_left_eq_sub,
    ← mul_sub, norm_mul, norm_mul, Complex.norm_of_nonneg t.coe_nonneg]
  have hCS := norm_integral_resolvent_mul_resolvent_sq_le (μ := ν) hw₁.ne' hw₂.ne'
  have h0 : 0 ≤ (t : ℝ) ^ 2 * ‖m₁ - m₂‖ ^ 2 * (m₁.im * m₂.im) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hCS h0]

/-- On the region `Im z |m|² ≤ ν(ℝ) Im m`, the factor `t Im m J` of the contraction estimate is at
most `c Im Φ(m)`, where `c = t B / (Im z + t B) < 1` and `B = ν(ℝ) / Im z`. -/
private lemma mul_im_mul_integral_le (hz : 0 < z.im)
    (hP : z.im * ‖m‖ ^ 2 ≤ ν.real Set.univ * m.im) :
    t * (m.im * ∫ x, ‖resolvent (z + t * m) x‖ ^ 2 ∂ν) ≤
      t * (ν.real Set.univ / z.im) / (z.im + t * (ν.real Set.univ / z.im)) *
        (resolventTransform ν (z + t * m)).im := by
  have hB : m.im ≤ ν.real Set.univ / z.im :=
    Complex.im_le_div_of_mul_sq_norm_le_mul_im hz measureReal_nonneg hP
  have hJ : 0 ≤ ∫ x, ‖resolvent (z + t * m) x‖ ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hD : 0 ≤ (t : ℝ) * (ν.real Set.univ / z.im) :=
    mul_nonneg t.coe_nonneg (div_nonneg measureReal_nonneg hz.le)
  rw [im_resolventTransform_eq_mul_integral_sq_norm_resolvent, im_add_mul, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  set D := (t : ℝ) * (ν.real Set.univ / z.im)
  have : (t : ℝ) * m.im ≤ D := mul_le_mul_of_nonneg_left hB t.coe_nonneg
  have := mul_le_mul_of_nonneg_right this (mul_nonneg hz.le hJ)
  nlinarith

/-- The iterates of `m ↦ m_ν(z + t m)` from a point of the closed upper half-plane converge to a
solution of the Pastur equation. -/
private lemma exists_tendsto_iterate (hν : ν ≠ 0) (hz : 0 < z.im) {m₀ : ℂ} (hm₀ : 0 ≤ m₀.im) :
    ∃ m, IsPasturSolution ν t z m ∧
      Tendsto (fun n ↦ (fun w ↦ resolventTransform ν (z + t * w))^[n] m₀) atTop (𝓝 m) := by
  set Φ : ℂ → ℂ := fun w ↦ resolventTransform ν (z + t * w)
  set M := ν.real Set.univ
  set S : Set ℂ := {w | 0 < w.im ∧ z.im * ‖w‖ ^ 2 ≤ M * w.im}
  have hS : Set.MapsTo Φ S S := fun w hw ↦ mapsTo_region hν hz hw.1.le
  have him (w : ℂ) (hw : w ∈ S) : 0 < w.im ∧ w.im ≤ M / z.im :=
    ⟨hw.1, Complex.im_le_div_of_mul_sq_norm_le_mul_im hz measureReal_nonneg hw.2⟩
  set c := t * (M / z.im) / (z.im + t * (M / z.im))
  have hc₀ : 0 ≤ c := by positivity
  have hc₁ : c < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hf (a : ℂ) (ha : a ∈ S) (b : ℂ) (hb : b ∈ S) :
      ‖Φ a - Φ b‖ ^ 2 * (a.im * b.im) ≤ c ^ 2 * ‖a - b‖ ^ 2 * ((Φ a).im * (Φ b).im) := by
    have hfa := mul_im_mul_integral_le (t := t) hz ha.2
    have hfb := mul_im_mul_integral_le (t := t) hz hb.2
    have h0 : 0 ≤ (t : ℝ) * (b.im * ∫ x, ‖resolvent (z + t * b) x‖ ^ 2 ∂ν) := by
      have := integral_nonneg (μ := ν) fun x : ℝ ↦ sq_nonneg ‖resolvent (z + t * b) x‖
      have := hb.1.le
      positivity
    calc _ ≤ _ := sq_norm_sub_mul_le hz ha.1.le hb.1.le
      _ ≤ ‖a - b‖ ^ 2 * ((c * (Φ a).im) * (c * (Φ b).im)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hfa hfb h0 (mul_nonneg hc₀ (hS ha).1.le))
            (sq_nonneg _)
      _ = _ := by ring
  -- Start the iteration at `Φ m₀ ∈ S`.
  have hstart : Φ m₀ ∈ S := mapsTo_region hν hz hm₀
  obtain ⟨m, hm⟩ := Complex.exists_tendsto_iterate_of_sq_norm_sub_mul_im_le hS him
    (by rwa [abs_of_nonneg hc₀]) hf hstart
  have hlim : Tendsto (fun n ↦ Φ^[n] m₀) atTop (𝓝 m) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simpa only [Function.iterate_succ_apply] using hm
  -- The limit lies in the closed upper half-plane, so `Φ` is continuous there.
  have hmim : 0 ≤ m.im := ge_of_tendsto' ((continuous_im.tendsto m).comp hm)
    fun n ↦ (hS.iterate n hstart).1.le
  have hw := im_add_mul_pos (t := t) hz hmim
  have hcont : ContinuousAt Φ m := by
    have : ContinuousAt (fun w : ℂ ↦ z + t * w) m := by fun_prop
    exact ContinuousAt.comp (g := resolventTransform ν)
      (continuousAt_resolventTransform_of_im_ne_zero hw.ne') this
  have hfix : Φ m = m := by
    refine tendsto_nhds_unique ?_ ((tendsto_add_atTop_iff_nat 1).2 hlim)
    simp_rw [Function.iterate_succ_apply']
    exact hcont.tendsto.comp hlim
  refine ⟨m, ⟨?_, hfix.symm⟩, hlim⟩
  rw [← hfix]
  exact im_resolventTransform_pos hν hw

/-- *Existence of the solution of the Pastur equation*: for a nonzero finite measure `ν`, `t ≥ 0`
and `z` in the upper half-plane, the equation `m = ∫ (x - z - t m)⁻¹ dν(x)` has a solution `m` in
the upper half-plane. -/
theorem exists_isPasturSolution (hν : ν ≠ 0) (hz : 0 < z.im) : ∃ m, IsPasturSolution ν t z m :=
  let ⟨m, hm, _⟩ := exists_tendsto_iterate (t := t) hν hz (m₀ := 0) le_rfl
  ⟨m, hm⟩

/-- *Existence and uniqueness for the Pastur equation*: for a nonzero finite measure `ν`, `t ≥ 0`
and `z` in the upper half-plane, the equation `m = ∫ (x - z - t m)⁻¹ dν(x)` has exactly one
solution in the upper half-plane. -/
theorem existsUnique_isPasturSolution (hν : ν ≠ 0) (hz : 0 < z.im) :
    ∃! m, IsPasturSolution ν t z m :=
  let ⟨m, hm⟩ := exists_isPasturSolution (t := t) hν hz
  ⟨m, hm, fun _ h ↦ h.unique hm hz⟩

/-- From any point of the closed upper half-plane, the iterates of `m ↦ m_ν(z + t m)` converge to
the solution of the Pastur equation. -/
theorem IsPasturSolution.tendsto_iterate (h : IsPasturSolution ν t z m) (hz : 0 < z.im)
    {m₀ : ℂ} (hm₀ : 0 ≤ m₀.im) :
    Tendsto (fun n ↦ (fun w ↦ resolventTransform ν (z + t * w))^[n] m₀) atTop (𝓝 m) := by
  obtain ⟨m', hm', hlim⟩ := exists_tendsto_iterate (t := t) h.ne_zero hz hm₀
  rwa [hm'.unique h hz] at hlim

end Existence

/-! ### Stability -/

/-- *Stability of the Pastur equation*: let the probability measures `νs i` tend weakly to `ν`, and
let `w i` be points of the closed upper half-plane that solve the Pastur equation of `νs i` up to
an error tending to `0`. Then `w i` tends to the solution of the Pastur equation of `ν`. -/
theorem IsPasturSolution.tendsto_of_tendsto_sub {ι : Type*} {l : Filter ι}
    {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : IsPasturSolution (ν : Measure ℝ) t z m) (hz : 0 < z.im) (hν : Tendsto νs l (𝓝 ν))
    {w : ι → ℂ} (hw : ∀ᶠ i in l, 0 ≤ (w i).im)
    (hsub : Tendsto (fun i ↦ w i - resolventTransform (νs i : Measure ℝ) (z + t * w i)) l (𝓝 0)) :
    Tendsto w l (𝓝 m) := by
  -- The points `w i` eventually stay in a compact part of the closed upper half-plane.
  have hK : IsCompact (Metric.closedBall (0 : ℂ) (1 + z.im⁻¹) ∩ {w | 0 ≤ w.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
  refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ fun c hc hcl ↦ ?_
  · filter_upwards [hw, hsub.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with i hi hsi
    refine ⟨mem_closedBall_zero_iff.2 ?_, hi⟩
    have him := im_add_mul_pos (t := t) hz hi
    have hb := norm_resolventTransform_le (μ := (νs i : Measure ℝ)) him.ne'
    rw [probReal_univ, mul_one, abs_of_pos him] at hb
    calc ‖w i‖ = ‖(w i - resolventTransform (νs i : Measure ℝ) (z + t * w i)) +
          resolventTransform (νs i : Measure ℝ) (z + t * w i)‖ := by rw [sub_add_cancel]
      _ ≤ 1 + z.im⁻¹ := norm_add_le_of_le (mem_closedBall_zero_iff.1 hsi)
          (hb.trans (inv_anti₀ hz (im_le_im_add_mul_of_nonneg hi)))
  -- A cluster point `c` solves the limiting equation, by continuity along an ultrafilter.
  obtain ⟨U, hU, hUc⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hc₀ := im_add_mul_pos (t := t) hz hc.2
  have h₁ : Tendsto (fun i ↦ resolventTransform (νs i : Measure ℝ) (z + t * w i) -
      resolventTransform (νs i : Measure ℝ) (z + t * c)) U (𝓝 0) := by
    have hbound : Tendsto (fun i ↦ ‖(z + t * w i) - (z + t * c)‖ / (z.im * (z + t * c).im)) U
        (𝓝 0) := by
      have : Tendsto (fun i ↦ (z + t * w i) - (z + t * c)) U (𝓝 0) := by
        simpa using ((hUc.const_mul (t : ℂ)).const_add z).sub_const (z + t * c)
      simpa using this.norm.div_const (z.im * (z + t * c).im)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hU hw] with i hi
    have him := im_add_mul_pos (t := t) hz hi
    refine (norm_resolventTransform_sub_le him.ne' hc₀.ne').trans ?_
    rw [probReal_univ, mul_one, abs_of_pos him, abs_of_pos hc₀]
    gcongr
    exact im_le_im_add_mul_of_nonneg hi
  have h₂ := ProbabilityMeasure.tendsto_resolventTransform_of_tendsto (hν.mono_left hU) hc₀.ne'
  have hlim : Tendsto w U (𝓝 (resolventTransform (ν : Measure ℝ) (z + t * c))) := by
    simpa using ((hsub.mono_left hU).add h₁).add h₂
  have hceq := tendsto_nhds_unique hUc hlim
  refine IsPasturSolution.unique ⟨?_, hceq⟩ h hz
  rw [hceq]
  exact im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hc₀

/-! ### Dependence on the variance and the spectral parameter -/

/-- The point `z + t m` at which `m_ν` is evaluated depends continuously on `z`, `t` and `m`. -/
private lemma tendsto_add_mul {ι : Type*} {l : Filter ι} {ts : ι → ℝ≥0} {zs ms : ι → ℂ}
    (hts : Tendsto ts l (𝓝 t)) (hzs : Tendsto zs l (𝓝 z)) (hms : Tendsto ms l (𝓝 m)) :
    Tendsto (fun i ↦ zs i + (ts i : ℂ) * ms i) l (𝓝 (z + t * m)) :=
  hzs.add ((((continuous_ofReal.comp NNReal.continuous_coe).tendsto t).comp hts).mul hms)

namespace IsPasturSolution

variable [IsFiniteMeasure ν]

/-- *Continuity of the Pastur solution in the variance and the spectral parameter*: if `ts i → t`
and `zs i → z` with `Im z > 0`, then the solutions of the Pastur equation of `ν` at `ts i` and
`zs i` tend to the solution at `t` and `z`. -/
theorem tendsto {ι : Type*} {l : Filter ι} {ts : ι → ℝ≥0} {zs ms : ι → ℂ}
    (h : IsPasturSolution ν t z m) (hz : 0 < z.im)
    (hms : ∀ᶠ i in l, IsPasturSolution ν (ts i) (zs i) (ms i)) (hts : Tendsto ts l (𝓝 t))
    (hzs : Tendsto zs l (𝓝 z)) : Tendsto ms l (𝓝 m) := by
  have hz2 : ∀ᶠ i in l, z.im / 2 < (zs i).im :=
    ((continuous_im.tendsto z).comp hzs).eventually_const_lt (half_lt_self hz)
  have hK : IsCompact (Metric.closedBall (0 : ℂ) (ν.real Set.univ / (z.im / 2)) ∩ {w | 0 ≤ w.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
  refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ fun c hc hcl ↦ ?_
  · filter_upwards [hms, hz2] with i hi hzi
    refine ⟨mem_closedBall_zero_iff.2 ((hi.norm_le ((half_pos hz).trans hzi)).trans ?_),
      hi.im_pos.le⟩
    gcongr
  -- A cluster point `c` solves the equation at `t` and `z`, by continuity along an ultrafilter.
  obtain ⟨U, hU, hUc⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hc₀ := im_add_mul_pos (t := t) hz hc.2
  have hw := tendsto_add_mul (hts.mono_left hU) (hzs.mono_left hU) hUc
  have hceq : c = resolventTransform ν (z + t * c) :=
    tendsto_nhds_unique hUc (((hasDerivAt_resolventTransform_of_im_ne_zero
      hc₀.ne').continuousAt.tendsto.comp hw).congr' ((hms.filter_mono hU).mono
        fun i hi ↦ hi.eq_resolventTransform.symm))
  refine IsPasturSolution.unique ⟨?_, hceq⟩ h hz
  rw [hceq]
  exact im_resolventTransform_pos h.ne_zero hc₀

/-- At a solution with `Im z > 0`, `|t m_ν'(z + t m)| < 1`. -/
theorem norm_mul_deriv_lt_one (h : IsPasturSolution ν t z m) (hz : 0 < z.im) :
    ‖(t : ℂ) * deriv (resolventTransform ν) (z + t * m)‖ < 1 := by
  have hw := im_add_mul_pos (t := t) hz h.im_pos.le
  rw [(hasDerivAt_resolventTransform_of_im_ne_zero hw.ne').deriv, norm_mul,
    Complex.norm_of_nonneg t.coe_nonneg]
  refine lt_of_le_of_lt ?_ (h.mul_integral_sq_norm_resolvent_lt_one hz)
  gcongr
  exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_pow])

/-- At a solution with `Im z > 0`, the equation can be solved for the solution to first order:
`1 - t m_ν'(z + t m) ≠ 0`. -/
theorem one_sub_mul_deriv_ne_zero (h : IsPasturSolution ν t z m) (hz : 0 < z.im) :
    1 - (t : ℂ) * deriv (resolventTransform ν) (z + t * m) ≠ 0 := fun h₀ ↦ by
  have := h.norm_mul_deriv_lt_one hz
  rw [← sub_eq_zero.1 h₀, norm_one] at this
  exact this.false

/-- The increment of the Pastur solution: if `ts i → t` and `zs i → z`, the solutions `ms i`
satisfy `ms i - m = E i ((zs i - z) + (ts i - t) ms i)`, where `E i` tends to
`m_ν'(w) / (1 - t m_ν'(w))` with `w = z + t m`. -/
private theorem exists_tendsto_sub_eq_mul {ι : Type*} {l : Filter ι} {ts : ι → ℝ≥0}
    {zs ms : ι → ℂ} (h : IsPasturSolution ν t z m) (hz : 0 < z.im)
    (hms : ∀ᶠ i in l, IsPasturSolution ν (ts i) (zs i) (ms i)) (hts : Tendsto ts l (𝓝 t))
    (hzs : Tendsto zs l (𝓝 z)) :
    ∃ E : ι → ℂ, Tendsto E l (𝓝 (deriv (resolventTransform ν) (z + t * m) /
        (1 - t * deriv (resolventTransform ν) (z + t * m)))) ∧
      ∀ᶠ i in l, ms i - m = E i * ((zs i - z) + (ts i - t) * ms i) := by
  have hw := im_add_mul_pos (t := t) hz h.im_pos.le
  have hne := h.one_sub_mul_deriv_ne_zero hz
  -- `D i` is the difference quotient of `m_ν` between `w` and `zs i + ts i * ms i`.
  set D : ι → ℂ := fun i ↦ dslope (resolventTransform ν) (z + t * m) (zs i + ts i * ms i)
  have hD : Tendsto D l (𝓝 (deriv (resolventTransform ν) (z + t * m))) := by
    rw [← dslope_same]
    exact (continuousAt_dslope_same.2 (hasDerivAt_resolventTransform_of_im_ne_zero
      hw.ne').differentiableAt).tendsto.comp
        (tendsto_add_mul hts hzs (h.tendsto hz hms hts hzs))
  have hden : Tendsto (fun i ↦ 1 - (t : ℂ) * D i) l
      (𝓝 (1 - t * deriv (resolventTransform ν) (z + t * m))) := (hD.const_mul _).const_sub 1
  refine ⟨fun i ↦ D i / (1 - t * D i), hD.div hden hne, ?_⟩
  filter_upwards [hms, hden.eventually_ne hne] with i hi hDi
  have hsub := sub_smul_dslope (resolventTransform ν) (z + t * m) (zs i + ts i * ms i)
  rw [← hi.eq_resolventTransform, ← h.eq_resolventTransform, smul_eq_mul] at hsub
  rw [div_mul_eq_mul_div, eq_div_iff hDi]
  linear_combination -hsub

/-- **The derivative of the Pastur solution in the spectral parameter.** If `f z'` solves the Pastur
equation of `ν` and `t` at every `z'` near `z`, with `Im z > 0`, then
`f'(z) = m_ν'(w) / (1 - t m_ν'(w))` with `w = z + t f(z)`. -/
theorem hasDerivAt {f : ℂ → ℂ} (hz : 0 < z.im)
    (hf : ∀ᶠ z' in 𝓝 z, IsPasturSolution ν t z' (f z')) :
    HasDerivAt f (deriv (resolventTransform ν) (z + t * f z) /
      (1 - t * deriv (resolventTransform ν) (z + t * f z))) z := by
  obtain ⟨E, hE, hEeq⟩ := hf.self_of_nhds.exists_tendsto_sub_eq_mul hz
    (hf.filter_mono nhdsWithin_le_nhds) (tendsto_const_nhds (x := t))
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
  refine hasDerivAt_iff_tendsto_slope.2 (hE.congr' ?_)
  filter_upwards [hEeq, self_mem_nhdsWithin] with z' h' hne
  rw [slope_def_field, h', sub_self, zero_mul, add_zero,
    mul_div_cancel_right₀ _ (sub_ne_zero.2 hne)]

/-- **The derivative of the Pastur solution in the variance.** If `g s` solves the Pastur equation
of `ν` at `z` for every variance `s ≥ 0` near `t`, with `Im z > 0`, then `g` has derivative
`g(t) m_ν'(w) / (1 - t m_ν'(w))` at `t`, with `w = z + t g(t)`; at `t = 0` it is the right
derivative. -/
theorem hasDerivWithinAt_variance {g : ℝ≥0 → ℂ} (hz : 0 < z.im)
    (hg : ∀ᶠ s in 𝓝 t, IsPasturSolution ν s z (g s)) :
    HasDerivWithinAt (fun s : ℝ ↦ g s.toNNReal) (g t * (deriv (resolventTransform ν) (z + t * g t) /
      (1 - t * deriv (resolventTransform ν) (z + t * g t)))) (Set.Ici 0) t := by
  have hts : Tendsto Real.toNNReal (𝓝[Set.Ici 0 \ {(t : ℝ)}] t) (𝓝 t) := by
    simpa using (continuous_real_toNNReal.tendsto (t : ℝ)).mono_left nhdsWithin_le_nhds
  obtain ⟨E, hE, hEeq⟩ := hg.self_of_nhds.exists_tendsto_sub_eq_mul hz (hts.eventually hg) hts
    (tendsto_const_nhds (x := z))
  have hgt := hg.self_of_nhds.tendsto hz (hts.eventually hg) hts (tendsto_const_nhds (x := z))
  refine hasDerivWithinAt_iff_tendsto_slope.2 ((hgt.mul hE).congr' ?_)
  filter_upwards [hEeq, self_mem_nhdsWithin] with s h' hs
  have hst : ((s : ℂ) - (t : ℝ)) ≠ 0 := by
    rw [← ofReal_sub, ofReal_ne_zero]
    exact sub_ne_zero.2 hs.2
  rw [slope_def_module, Real.toNNReal_coe, h', Real.coe_toNNReal s hs.1, sub_self, zero_add,
    Complex.real_smul, ofReal_inv, ofReal_sub]
  field_simp

end IsPasturSolution

/-! ### Special cases -/

/-- For `t = 0` the Pastur equation reduces to `m = m_ν(z)`: for a nonzero finite measure and `z`
in the upper half-plane, its solution is the resolvent transform of `ν`. -/
theorem isPasturSolution_zero_variance_iff [IsFiniteMeasure ν] (hν : ν ≠ 0) (hz : 0 < z.im) :
    IsPasturSolution ν 0 z m ↔ m = resolventTransform ν z := by
  simp only [isPasturSolution_iff, NNReal.coe_zero, ofReal_zero, zero_mul, add_zero]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rw [h]
  exact im_resolventTransform_pos hν hz

/-- For `ν = δ_a`, the Pastur equation is the quadratic equation `t m² + (z - a) m + 1 = 0` of the
semicircle law of centre `a` and variance `t`. -/
theorem isPasturSolution_dirac_iff (a : ℝ) :
    IsPasturSolution (Measure.dirac a) t z m ↔
      0 < m.im ∧ (t : ℂ) * (m * m) + (z - a) * m + 1 = 0 := by
  simp only [isPasturSolution_iff, resolventTransform_dirac, Complex.resolvent_real_eq_inv]
  refine and_congr_right fun hm ↦ ⟨fun h ↦ ?_, fun h ↦ eq_inv_of_mul_eq_one_left ?_⟩
  · have hd : (a : ℂ) - (z + t * m) ≠ 0 := by
      intro hd
      rw [hd, inv_zero] at h
      simp [h] at hm
    have h' := mul_inv_cancel₀ hd
    rw [← h] at h'
    linear_combination -h'
  · linear_combination -h

/-- For `ν = δ_a` and `z` in the upper half-plane, the unique solution of the Pastur equation is the
resolvent transform of the semicircle law `semicircleReal a t`. -/
@[simp]
theorem isPasturSolution_dirac_iff_eq_resolventTransform_semicircleReal (a : ℝ) (hz : 0 < z.im) :
    IsPasturSolution (Measure.dirac a) t z m ↔ m = resolventTransform (semicircleReal a t) z := by
  rw [isPasturSolution_dirac_iff, eq_resolventTransform_semicircleReal_iff hz]

end TauCeti.Probability
