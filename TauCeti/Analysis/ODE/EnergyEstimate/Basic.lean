/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Energy estimates for a first-order operator on the line

For a continuously differentiable family of operators `A(s)` on a real inner product
space, symmetric wherever the path is nonzero, integration by parts gives

`∫ ‖u' + A u‖² = ∫ ‖u'‖² + ∫ ‖A u‖² - ∫ ⟪u, A' u⟫`.

We prove this identity for compactly supported `C¹` paths, without a finite-dimensionality or
completeness assumption on the target. A spectral gap for `A` and a small upper bound on the
quadratic form of `A'` give a coercive estimate. A second integration by parts, against a `C¹`
family `S(s)` of operators symmetric wherever the path is nonzero, gives

`∫ ⟪S (u' + A u), u⟫ = ∫ ⟪S A u, u⟫ - ½ ∫ ⟪S' u, u⟫`

for any continuous family `A`, with no symmetry of `A` assumed
(`TauCeti.integral_inner_apply_deriv_add_eq`). When `⟪S A u, u⟫ - ½ ⟪S' u, u⟫` is coercive along
the path outside a set `I` and bounded below on `I`, this controls `∫ ‖u‖²` by `∫ ‖u' + A u‖²`
and `∫_I ‖u‖²` (`TauCeti.half_mul_integral_norm_sq_le`); `∫ ‖u'‖²` is then controlled by
`TauCeti.integral_norm_deriv_sq_le`. Global estimates with an interior error and coercivity
outside a compact interval are developed in `EnergyEstimate.Global`. These estimates for
bounded coefficients are inputs to the Fredholm property
of `d/ds + A(s)`; they do not assert surjectivity or the Fredholm property, nor treat unbounded
transverse operators on a strip.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  Appendix A (first-order Fredholm operators).
* M. Schwarz, *Morse Homology*, Chapter 2 (linearized trajectory operators).
-/

public section

namespace TauCeti

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : ℝ → E →L[ℝ] E} {u : ℝ → E}

/-- The squared coefficient norm and coefficient-derivative quadratic form are integrable
along a compactly supported continuous path. -/
theorem integrable_norm_apply_sq_and_inner_deriv_apply (hA : ContDiff ℝ 1 A) (hu : Continuous u)
    (hc : HasCompactSupport u) :
    Integrable (fun s ↦ ‖A s (u s)‖ ^ 2) ∧
      Integrable (fun s ↦ ⟪u s, deriv A s (u s)⟫_ℝ) :=
  ⟨(hA.continuous.clm_apply hu).integrable_norm_sq_of_hasCompactSupport
      (hc.mono fun s hs hu0 ↦ hs (by simp [hu0])),
    hu.integrable_inner_of_hasCompactSupport_left (hA.continuous_deriv_one.clm_apply hu) hc⟩

/-- The energy identity for `d/ds + A(s)`. The coefficient derivative contributes with a minus
sign. Symmetry is needed only on the support of the path, and is not assumed separately for the
coefficient derivative. -/
theorem integral_norm_deriv_add_sq_eq (hA : ContDiff ℝ 1 A)
    (hsym : ∀ s ∈ Function.support u, (A s).toLinearMap.IsSymmetric) (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) :
    (∫ s, ‖deriv u s + A s (u s)‖ ^ 2) =
      (∫ s, ‖deriv u s‖ ^ 2) + (∫ s, ‖A s (u s)‖ ^ 2) -
        ∫ s, ⟪u s, deriv A s (u s)⟫_ℝ := by
  -- Compact support makes every term in the integration-by-parts identity integrable.
  obtain ⟨hiA, hiCorr⟩ := integrable_norm_apply_sq_and_inner_deriv_apply hA hu.continuous hc
  have hAu := hA.continuous.clm_apply hu.continuous
  have hiD := hu.continuous_deriv_one.integrable_norm_sq_of_hasCompactSupport (μ := volume)
    hc.deriv
  have hiCross := hu.continuous_deriv_one.integrable_inner_of_hasCompactSupport_left (𝕜 := ℝ)
    (μ := volume) hAu hc.deriv
  -- Differentiate the potential `⟪u, A u⟫`, then integrate its derivative over the line.
  have hder (s : ℝ) : HasDerivAt (fun s ↦ ⟪u s, A s (u s)⟫_ℝ)
      (2 * ⟪deriv u s, A s (u s)⟫_ℝ + ⟪u s, deriv A s (u s)⟫_ℝ) s := by
    convert (hu.differentiable one_ne_zero s).hasDerivAt.inner ℝ
      ((hA.differentiable one_ne_zero s).hasDerivAt.clm_apply
        (hu.differentiable one_ne_zero s).hasDerivAt) using 1
    simp only [inner_add_right]
    by_cases hs : u s = 0
    · simp [hs]
    · rw [← (hsym s hs).apply_clm (u s) (deriv u s),
        real_inner_comm (A s (u s)) (deriv u s)]
      ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hder
    ((hiCross.const_mul 2).add hiCorr)
    (hu.continuous.integrable_inner_of_hasCompactSupport_left hAu hc)
  rw [integral_add (hiCross.const_mul 2) hiCorr, integral_const_mul] at hzero
  have hexpand : (∫ s, ‖deriv u s + A s (u s)‖ ^ 2) =
      (∫ s, ‖deriv u s‖ ^ 2) + 2 * (∫ s, ⟪deriv u s, A s (u s)⟫_ℝ) +
        ∫ s, ‖A s (u s)‖ ^ 2 := by
    simp only [norm_add_sq_real]
    have hiSum : Integrable (fun s ↦ ‖deriv u s‖ ^ 2 + 2 * ⟪deriv u s, A s (u s)⟫_ℝ) :=
      hiD.add (hiCross.const_mul 2)
    rw [integral_add hiSum hiA, integral_add hiD (hiCross.const_mul 2), integral_const_mul]
  linarith

/-- **Integration by parts against a family of quadratic forms.** For a `C¹` family `S` of
operators, symmetric wherever the path is nonzero, a continuous family `A` and a compactly
supported `C¹` path `u`,

`∫ ⟪S (u' + A u), u⟫ = ∫ ⟪S A u, u⟫ - ½ ∫ ⟪S' u, u⟫`. -/
theorem integral_inner_apply_deriv_add_eq {S : ℝ → E →L[ℝ] E} (hS : ContDiff ℝ 1 S)
    (hsym : ∀ s ∈ Function.support u, (S s : E →ₗ[ℝ] E).IsSymmetric) (hA : Continuous A)
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    ∫ s, ⟪S s (deriv u s + A s (u s)), u s⟫_ℝ =
      (∫ s, ⟪S s (A s (u s)), u s⟫_ℝ) - (∫ s, ⟪deriv S s (u s), u s⟫_ℝ) / 2 := by
  have hiD := Continuous.integrable_inner_of_hasCompactSupport_right (𝕜 := ℝ) (μ := volume)
    (hS.continuous.clm_apply hu.continuous_deriv_one) hu.continuous hc
  have hiA := Continuous.integrable_inner_of_hasCompactSupport_right (𝕜 := ℝ) (μ := volume)
    (hS.continuous.clm_apply (hA.clm_apply hu.continuous)) hu.continuous hc
  have hiS := Continuous.integrable_inner_of_hasCompactSupport_right (𝕜 := ℝ) (μ := volume)
    (hS.continuous_deriv_one.clm_apply hu.continuous) hu.continuous hc
  have hiq := Continuous.integrable_inner_of_hasCompactSupport_right (𝕜 := ℝ) (μ := volume)
    (hS.continuous.clm_apply hu.continuous) hu.continuous hc
  have hder (s : ℝ) : HasDerivAt (fun s ↦ ⟪S s (u s), u s⟫_ℝ)
      (⟪deriv S s (u s), u s⟫_ℝ + 2 * ⟪S s (deriv u s), u s⟫_ℝ) s := by
    have hus := (hu.differentiable one_ne_zero s).hasDerivAt
    convert ((hS.differentiable one_ne_zero s).hasDerivAt.clm_apply hus).inner ℝ hus using 1
    by_cases hs : u s = 0
    · simp [hs]
    rw [inner_add_left, (hsym s hs).apply_clm (u s) (deriv u s),
      real_inner_comm (S s (deriv u s)) (u s)]
    ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hder (hiS.add (hiD.const_mul 2)) hiq
  rw [integral_add hiS (hiD.const_mul 2), integral_const_mul] at hzero
  simp only [map_add, inner_add_left]
  rw [integral_add hiD hiA]
  linarith

/-- `TauCeti.half_mul_integral_norm_sq_le` for a measurable set `I`. -/
private theorem half_mul_integral_norm_sq_le_of_measurableSet {S : ℝ → E →L[ℝ] E}
    (hS : ContDiff ℝ 1 S) (hsym : ∀ s ∈ Function.support u, (S s : E →ₗ[ℝ] E).IsSymmetric)
    (hA : Continuous A) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) {I : Set ℝ}
    (hI : MeasurableSet I) {c M K : ℝ} (hc0 : 0 < c) (hM : ∀ s, ‖S s (u s)‖ ≤ M * ‖u s‖)
    (hout : ∀ s ∉ I,
      c * ‖u s‖ ^ 2 ≤ ⟪S s (A s (u s)), u s⟫_ℝ - ⟪deriv S s (u s), u s⟫_ℝ / 2)
    (hin : ∀ s ∈ I,
      -K * ‖u s‖ ^ 2 ≤ ⟪S s (A s (u s)), u s⟫_ℝ - ⟪deriv S s (u s), u s⟫_ℝ / 2) :
    c / 2 * ∫ s, ‖u s‖ ^ 2 ≤
      M ^ 2 / (2 * c) * (∫ s, ‖deriv u s + A s (u s)‖ ^ 2) + (K + c) * ∫ s in I, ‖u s‖ ^ 2 := by
  have hiu := hu.continuous.integrable_norm_sq_of_hasCompactSupport (μ := volume) hc
  have hiDu := Continuous.integrable_norm_sq_of_hasCompactSupport (μ := volume)
    (f := fun s ↦ deriv u s + A s (u s))
    (hu.continuous_deriv_one.add (hA.clm_apply hu.continuous))
    (hc.deriv.add (hc.mono fun s hs hu0 ↦ hs (by simp [hu0])))
  have hiI : Integrable fun s ↦ I.indicator (fun s ↦ ‖u s‖ ^ 2) s := hiu.indicator hI
  have hiA := Continuous.integrable_inner_of_hasCompactSupport_right (𝕜 := ℝ) (μ := volume)
    (hS.continuous.clm_apply (hA.clm_apply hu.continuous)) hu.continuous hc
  have hiS := Continuous.integrable_inner_of_hasCompactSupport_right (𝕜 := ℝ) (μ := volume)
    (hS.continuous_deriv_one.clm_apply hu.continuous) hu.continuous hc
  have hiSD := Continuous.integrable_inner_of_hasCompactSupport_right (𝕜 := ℝ) (μ := volume)
    (hS.continuous.clm_apply (hu.continuous_deriv_one.add (hA.clm_apply hu.continuous)))
    hu.continuous hc
  -- Pointwise lower bound for the right side of the integration-by-parts identity.
  have hlow (s : ℝ) : c * ‖u s‖ ^ 2 - (K + c) * I.indicator (fun s ↦ ‖u s‖ ^ 2) s ≤
      ⟪S s (A s (u s)), u s⟫_ℝ - ⟪deriv S s (u s), u s⟫_ℝ / 2 := by
    by_cases hs : s ∈ I
    · rw [indicator_of_mem hs]
      linarith [hin s hs]
    · rw [indicator_of_notMem hs, mul_zero, sub_zero]
      exact hout s hs
  -- Pointwise upper bound for the left side, by Cauchy–Schwarz and `2ab ≤ a² + b²`.
  have hup (s : ℝ) : ⟪S s (deriv u s + A s (u s)), u s⟫_ℝ ≤
      c / 2 * ‖u s‖ ^ 2 + M ^ 2 / (2 * c) * ‖deriv u s + A s (u s)‖ ^ 2 := by
    set w := deriv u s + A s (u s)
    -- Symmetry moves `S` onto `u`; where `u` vanishes both sides are zero.
    have hsw : ⟪S s w, u s⟫_ℝ = ⟪w, S s (u s)⟫_ℝ := by
      by_cases hs : u s = 0
      · simp [hs]
      · exact (hsym s hs).apply_clm w (u s)
    have h₁ : ⟪S s w, u s⟫_ℝ ≤ M * ‖w‖ * ‖u s‖ := by
      rw [hsw]
      exact (real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left (hM s) (norm_nonneg w)).trans_eq (by ring)
    have h₂ : c / 2 * ‖u s‖ ^ 2 + M ^ 2 / (2 * c) * ‖w‖ ^ 2 - M * ‖w‖ * ‖u s‖ =
        (c * ‖u s‖ - M * ‖w‖) ^ 2 / (2 * c) := by
      field_simp
      ring
    linarith [show 0 ≤ (c * ‖u s‖ - M * ‖w‖) ^ 2 / (2 * c) by positivity]
  have hL := integral_mono ((hiu.const_mul c).sub (hiI.const_mul (K + c)))
    (hiA.sub (hiS.div_const 2)) hlow
  have hU := integral_mono hiSD ((hiu.const_mul (c / 2)).add (hiDu.const_mul _)) hup
  simp only [Pi.sub_apply, Pi.add_apply] at hL hU
  rw [integral_sub (hiu.const_mul c) (hiI.const_mul (K + c)), integral_const_mul,
    integral_const_mul, integral_indicator hI, integral_sub hiA (hiS.div_const 2),
    integral_div] at hL
  rw [integral_add (hiu.const_mul (c / 2)) (hiDu.const_mul _), integral_const_mul,
    integral_const_mul, integral_inner_apply_deriv_add_eq hS hsym hA hu hc] at hU
  linarith

/-- The estimate given by a family of quadratic forms: if, along the path `u`,
`⟪S A u, u⟫ - ½ ⟪S' u, u⟫` is at least `c ‖u‖²` outside a set `I` and at least `-K ‖u‖²` on `I`,
and `‖S u‖ ≤ M ‖u‖`, then `c/2 ∫ ‖u‖² ≤ M²/(2c) ∫ ‖u' + A u‖² + (K + c) ∫_I ‖u‖²`. Symmetry of
`S` is needed only where the path is nonzero, and `I` need not be measurable. -/
theorem half_mul_integral_norm_sq_le {S : ℝ → E →L[ℝ] E} (hS : ContDiff ℝ 1 S)
    (hsym : ∀ s ∈ Function.support u, (S s : E →ₗ[ℝ] E).IsSymmetric) (hA : Continuous A)
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) {I : Set ℝ} {c M K : ℝ} (hc0 : 0 < c)
    (hM : ∀ s, ‖S s (u s)‖ ≤ M * ‖u s‖)
    (hout : ∀ s ∉ I,
      c * ‖u s‖ ^ 2 ≤ ⟪S s (A s (u s)), u s⟫_ℝ - ⟪deriv S s (u s), u s⟫_ℝ / 2)
    (hin : ∀ s ∈ I,
      -K * ‖u s‖ ^ 2 ≤ ⟪S s (A s (u s)), u s⟫_ℝ - ⟪deriv S s (u s), u s⟫_ℝ / 2) :
    c / 2 * ∫ s, ‖u s‖ ^ 2 ≤
      M ^ 2 / (2 * c) * (∫ s, ‖deriv u s + A s (u s)‖ ^ 2) + (K + c) * ∫ s in I, ‖u s‖ ^ 2 := by
  -- Replace `I` by the measurable set `toMeasurable I ∩ closure I`, which carries the same
  -- restricted measure; the lower bound on `I` extends to its closure by continuity.
  have hres : volume.restrict (toMeasurable volume I ∩ closure I) = volume.restrict I :=
    ((Measure.restrict_mono_set _ inter_subset_left).trans_eq
      (Measure.restrict_toMeasurable_of_sfinite I)).antisymm
      (Measure.restrict_mono_set _ (subset_inter (subset_toMeasurable _ _) subset_closure))
  have huc := hu.continuous
  have hcl : IsClosed {s | -K * ‖u s‖ ^ 2 ≤
      ⟪S s (A s (u s)), u s⟫_ℝ - ⟪deriv S s (u s), u s⟫_ℝ / 2} :=
    isClosed_le (continuous_const.mul (huc.norm.pow 2))
      (((hS.continuous.clm_apply (hA.clm_apply huc)).inner huc).sub
        (((hS.continuous_deriv_one.clm_apply huc).inner huc).div_const 2))
  rw [← hres]
  exact half_mul_integral_norm_sq_le_of_measurableSet hS hsym hA hu hc
    ((measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet) hc0 hM
    (fun s hs ↦ hout s fun h ↦ hs ⟨subset_toMeasurable _ _ h, subset_closure h⟩)
    (fun s hs ↦ (hcl.closure_subset_iff (s := I)).2 hin hs.2)

/-- The derivative of a compactly supported `C¹` path is controlled by `u' + A u` and `u`:
`∫ ‖u'‖² ≤ 2 ∫ ‖u' + A u‖² + 2 M² ∫ ‖u‖²` when `‖A s (u s)‖ ≤ M ‖u s‖` everywhere, for instance
when `‖A s‖ ≤ M`. -/
theorem integral_norm_deriv_sq_le (hA : Continuous A) (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) {M : ℝ} (hM : ∀ s, ‖A s (u s)‖ ≤ M * ‖u s‖) :
    ∫ s, ‖deriv u s‖ ^ 2 ≤
      2 * (∫ s, ‖deriv u s + A s (u s)‖ ^ 2) + 2 * M ^ 2 * ∫ s, ‖u s‖ ^ 2 := by
  have hiu := hu.continuous.integrable_norm_sq_of_hasCompactSupport (μ := volume) hc
  have hiDu := Continuous.integrable_norm_sq_of_hasCompactSupport (μ := volume)
    (f := fun s ↦ deriv u s + A s (u s))
    (hu.continuous_deriv_one.add (hA.clm_apply hu.continuous))
    (hc.deriv.add (hc.mono fun s hs hu0 ↦ hs (by simp [hu0])))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hiDu.const_mul 2)
    (hiu.const_mul _)]
  refine integral_mono (hu.continuous_deriv_one.integrable_norm_sq_of_hasCompactSupport hc.deriv)
    ((hiDu.const_mul 2).add (hiu.const_mul _)) fun s ↦ ?_
  have h₁ : ‖deriv u s‖ ≤ ‖deriv u s + A s (u s)‖ + M * ‖u s‖ := by
    calc ‖deriv u s‖ = ‖(deriv u s + A s (u s)) - A s (u s)‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖deriv u s + A s (u s)‖ + ‖A s (u s)‖ := norm_sub_le _ _
      _ ≤ ‖deriv u s + A s (u s)‖ + M * ‖u s‖ := by gcongr; exact hM s
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  nlinarith [sq_nonneg (‖deriv u s + A s (u s)‖ - M * ‖u s‖)]

/-- A spectral gap and a bound on the coefficient derivative give a coercive estimate for a
compactly supported path. Symmetry and both bounds need hold only where the path is nonzero.
The estimate is useful when `β < α²`, but is valid without that extra hypothesis. -/
theorem integral_norm_deriv_sq_add_mul_integral_norm_sq_le (hA : ContDiff ℝ 1 A)
    (hsym : ∀ s ∈ Function.support u, (A s).toLinearMap.IsSymmetric) (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) {α β : ℝ} (hα : 0 ≤ α)
    (hgap : ∀ s ∈ Function.support u, α * ‖u s‖ ≤ ‖A s (u s)‖)
    (hsmall : ∀ s ∈ Function.support u, ⟪u s, deriv A s (u s)⟫_ℝ ≤ β * ‖u s‖ ^ 2) :
    (∫ s, ‖deriv u s‖ ^ 2) + (α ^ 2 - β) * (∫ s, ‖u s‖ ^ 2) ≤
      ∫ s, ‖deriv u s + A s (u s)‖ ^ 2 := by
  obtain ⟨hiA, hiCorr⟩ := integrable_norm_apply_sq_and_inner_deriv_apply hA hu.continuous hc
  have hiu := hu.continuous.integrable_norm_sq_of_hasCompactSupport (μ := volume) hc
  have h₁ : α ^ 2 * (∫ s, ‖u s‖ ^ 2) ≤ ∫ s, ‖A s (u s)‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono (hiu.const_mul _) hiA
    intro s
    by_cases hs : u s = 0
    · simp only [hs, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero, le_refl]
    · simpa only [mul_pow] using
        pow_le_pow_left₀ (mul_nonneg hα (norm_nonneg _)) (hgap s hs) 2
  have h₂ : (∫ s, ⟪u s, deriv A s (u s)⟫_ℝ) ≤ β * ∫ s, ‖u s‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono hiCorr (hiu.const_mul _)
    intro s
    by_cases hs : u s = 0
    · simp only [hs, inner_zero_left, norm_zero, zero_pow two_ne_zero, mul_zero, le_refl]
    · exact hsmall s hs
  rw [integral_norm_deriv_add_sq_eq hA hsym hu hc]
  nlinarith

end TauCeti
