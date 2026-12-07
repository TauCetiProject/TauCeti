/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Cluster.UnitaryGauge
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.PDE.Regularity.PlanarGradientEstimate
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Second derivatives of a split plane vortex in the unitary gauge of its clusters

Let `x`, `y₁`, `y₂` be plane vortices with zero divisors `D₁ + D₂`, `D₁` and `D₂`, write
`α_x = h α_{y₁} α_{y₂}`, and let `u` be the unitary gauge, `u h = |h|`. The file
`TauCeti.Analysis.PDE.Vortex.Cluster.UnitaryGauge` shows that `u · x` is exponentially close in the
separation `δ` of the clusters to the product field `mulField y₁ y₂` in `C¹`. This file proves the
same rate for the second derivatives of the section difference and of the connection difference,
for every rate `0 < c < 1 / 2`, provided the cluster sections have bounded derivatives of order at
most two, `|D α_{y_i}|, |D² α_{y_i}| ≤ B`, in the gauge in which they are given. The constants
depend only on the degrees, `c` and `B`.

**The ratio.** By the estimates of `UnitaryGauge`, `log |h|²` and its derivatives of order at most
two are at most a constant times `ε = exp (-(c δ))`. Since `log |h|² ≤ 0`, the Faà di Bruno bound
for `exp f - 1` (`ContDiffAt.norm_iteratedFDeriv_exp_sub_one_le`) gives the same rate for the
derivatives of order at most two of `|h|² - 1 = exp (log |h|²) - 1` and of
`|h| - 1 = exp (log |h|² / 2) - 1`.

**The section.** The section difference is `(|h| - 1) α_{y₁} α_{y₂}`
(`TauCeti.Vortex.sectionValue_gaugeTransform_eq_norm_mul_sectionValue_mulField`), and the Leibniz
rule bounds its second derivative by a constant times `ε`
(`exists_norm_iteratedFDeriv_two_sectionValue_gaugeTransform_sub_mulField_le_mul_exp`).

**The connection.** The connection difference is `i ⋆d log |h|`
(`TauCeti.Vortex.connectionDifferenceCLM_gaugeTransform_mulField_eq`), so its second derivative is
controlled by the third derivative of `log |h|²`. That comes from the interior estimate for
Poisson's equation (`TauCeti.norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_laplacian_le`)
applied to the second derivatives, once the second derivative of the Laplacian

`4 Δ log |h|² = (|h|² - 1) s₁ s₂ + (1 - s₁) (1 - s₂)`,  `s = |α|²`

(`TauCeti.Vortex.laplacian_log_norm_sq_eq_of_sectionValue_eq_mul`) is bounded. In the first term
the factor `|h|² - 1` carries the rate. In the second, every term of the Leibniz expansion is a
product of a derivative of `1 - s₁`, which decays exponentially away from the zeros of `D₁`, with a
derivative of `1 - s₂`, which decays away from those of `D₂`, and the two zero sets are at
distance at least `δ`
(`exists_norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_mul_norm_iteratedFDeriv_le_mul_exp`).
So the third derivative of `log |h|²` is at most a constant times `ε`
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_three_log_norm_sq_le_mul_exp`), and so is the second
derivative of the connection difference
(`exists_norm_iteratedFDeriv_two_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp`).

## Main results

* `exists_norm_iteratedFDeriv_two_sectionValue_gaugeTransform_sub_mulField_le_mul_exp`:
  `‖D² (α_{u · x} - α_{y₁} α_{y₂})‖ ≤ K exp (-(c δ))`.
* `exists_norm_iteratedFDeriv_three_log_norm_sq_le_mul_exp`:
  `‖D³ log |h|²‖ ≤ K exp (-(c δ))`.
* `exists_norm_iteratedFDeriv_two_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp`:
  `‖D² (a - a')‖ ≤ K exp (-(c δ))` for the connection difference `a - a'` of `u · x` and the
  product field.

## References

* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Complex Filter Topology Laplacian
open scoped ContDiff Nat

namespace TauCeti.Vortex

/-! ### Derivatives of the defects of the clusters -/

/-- The section of a smooth field is `C²`. -/
private theorem contDiff_two_sectionValue {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ 2 (sectionValue y) :=
  contDiff_sectionValue (contDiff_euclidean.1 (hy.of_le (by simp)) 2)
    (contDiff_euclidean.1 (hy.of_le (by simp)) 3)

/-- If the section of a smooth vortex with `|α| → 1` at infinity has derivatives of order one and
two at most `B`, then its derivatives of order at most two are at most `max B 1`. -/
private theorem norm_iteratedFDeriv_sectionValue_le {y : ℂ → EuclideanSpace ℝ (Fin 4)} {m : ℕ}
    {B : ℝ} (hy : ContDiff ℝ ∞ y) (hysol : ∀ z, equation y z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hB₁ : ∀ z, ‖fderiv ℝ (sectionValue y) z‖ ≤ B)
    (hB₂ : ∀ z, ‖iteratedFDeriv ℝ 2 (sectionValue y) z‖ ≤ B) (z : ℂ) :
    ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (sectionValue y) z‖ ≤ max B 1 := by
  intro j hj
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    exact (norm_sectionValue_le_one (hy.of_le (by simp)) hysol
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe) z).trans (le_max_right _ _)
  · rw [norm_iteratedFDeriv_one]
    exact (hB₁ z).trans (le_max_left _ _)
  · exact (hB₂ z).trans (le_max_left _ _)

/-- In the setting of `norm_iteratedFDeriv_sectionValue_le`, the derivatives of order at most two
of `|α|²` are at most `4 max B 1 ²`. -/
private theorem norm_iteratedFDeriv_sq_norm_sectionValue_le {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    {m : ℕ} {B : ℝ} (hy : ContDiff ℝ ∞ y) (hysol : ∀ z, equation y z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hB₁ : ∀ z, ‖fderiv ℝ (sectionValue y) z‖ ≤ B)
    (hB₂ : ∀ z, ‖iteratedFDeriv ℝ 2 (sectionValue y) z‖ ≤ B) (z : ℂ) {j : ℕ} (hj : j ≤ 2) :
    ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y w‖ ^ 2) z‖ ≤ 4 * (max B 1 * max B 1) := by
  -- The Leibniz bound for the real inner product, a bilinear map of norm at most one.
  have hfun : (fun w ↦ ‖sectionValue y w‖ ^ 2) =
      fun w ↦ (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (sectionValue y w) (sectionValue y w) :=
    funext fun w ↦ by simp
  have hbd := norm_iteratedFDeriv_sectionValue_le hy hysol hframe hB₁ hB₂ z
  rw [hfun]
  refine ((innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
    (norm_innerSL_le ℝ) (contDiff_two_sectionValue hy) (contDiff_two_sectionValue hy) hbd hbd
    hj).trans ?_
  gcongr
  calc (2 : ℝ) ^ j ≤ 2 ^ 2 := pow_le_pow_right₀ one_le_two hj
    _ = 4 := by norm_num

/-- In the setting of `norm_iteratedFDeriv_sectionValue_le`, `|∇ |α|²| ≤ 4 max B 1 ²`. -/
private theorem norm_fderiv_sq_norm_sectionValue_le {y : ℂ → EuclideanSpace ℝ (Fin 4)} {m : ℕ}
    {B : ℝ} (hy : ContDiff ℝ ∞ y) (hysol : ∀ z, equation y z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hB₁ : ∀ z, ‖fderiv ℝ (sectionValue y) z‖ ≤ B)
    (hB₂ : ∀ z, ‖iteratedFDeriv ℝ 2 (sectionValue y) z‖ ≤ B) (z : ℂ) :
    ‖fderiv ℝ (fun w ↦ ‖sectionValue y w‖ ^ 2) z‖ ≤ 4 * (max B 1 * max B 1) := by
  rw [← norm_iteratedFDeriv_one]
  exact norm_iteratedFDeriv_sq_norm_sectionValue_le hy hysol hframe hB₁ hB₂ z (by norm_num)

/-- Bounds `B` on the derivatives of order one and two of the section of a smooth vortex with
`|α| → 1` at infinity give the bound `max 1 (4 max B 1 ²)` on the derivatives of order at most two
of `1 - |α|²`. -/
private theorem norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_le
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} {m : ℕ} {B : ℝ} (hy : ContDiff ℝ ∞ y)
    (hysol : ∀ z, equation y z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hB₁ : ∀ z, ‖fderiv ℝ (sectionValue y) z‖ ≤ B)
    (hB₂ : ∀ z, ‖iteratedFDeriv ℝ 2 (sectionValue y) z‖ ≤ B) {j : ℕ} (hj : j ≤ 2) (z : ℂ) :
    ‖iteratedFDeriv ℝ j (fun w ↦ 1 - ‖sectionValue y w‖ ^ 2) z‖ ≤
      max 1 (4 * (max B 1 * max B 1)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · have hs := sq_norm_sectionValue_le_one (hy.of_le (by simp)) hysol
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe) z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact (sub_le_self 1 (by positivity)).trans (le_max_left _ _)
  -- At positive order, `1 - |α|²` and `-|α|²` have the same derivatives.
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [show (fun w ↦ 1 - ‖sectionValue y w‖ ^ 2) = fun w ↦ (-fun w ↦ ‖sectionValue y w‖ ^ 2) w + 1
    from funext fun w ↦ by simp; ring, iteratedFDeriv_succ_add_const, iteratedFDeriv_neg_apply,
    norm_neg]
  exact (norm_iteratedFDeriv_sq_norm_sectionValue_le hy hysol hframe hB₁ hB₂ z hj).trans
    (le_max_right _ _)

/-! ### Derivatives of the ratio -/

/-- **The derivatives of order at most two of `log |h|²`.** For all degrees `m₁` and `m₂`, every
rate `0 < c < 1 / 2` and every bound `B` there are constants `K` and `δ₀ ≥ 0` such that, in the
setting of `exists_norm_iteratedFDeriv_two_log_norm_sq_le_mul_exp`, the derivatives of order
`j ≤ 2` of `log |h|²` are at most `K exp (-(c δ))` at every point. -/
private theorem exists_forall_norm_iteratedFDeriv_log_norm_sq_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ}
    (B : ℝ) (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, 0 ≤ δ₀ ∧ ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ)
      (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖fderiv ℝ (fun w ↦ ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B) →
      (∀ z, ‖fderiv ℝ (fun w ↦ ‖sectionValue y₂ w‖ ^ 2) z‖ ≤ B) →
      ContDiff ℝ 5 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z, ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨K₀, δ₀, hK₀⟩ := exists_abs_log_norm_sq_le_mul_exp m₁ m₂ hc₀ hc
  obtain ⟨K₁, δ₁, hK₁⟩ := exists_norm_fderiv_log_norm_sq_le_mul_exp m₁ m₂ hc₀ hc
  obtain ⟨K₂, δ₂, hK₂⟩ := exists_norm_iteratedFDeriv_two_log_norm_sq_le_mul_exp m₁ m₂ B hc₀ hc
  refine ⟨max K₀ (max K₁ K₂), max 0 (max δ₀ (max δ₁ δ₂)), le_max_left _ _,
    fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hh
      hh₀ hα δ hδ₀δ hδ z j hj ↦ ?_⟩
  have hε : 0 ≤ Real.exp (-(c * δ)) := (Real.exp_pos _).le
  have hδ' := le_of_max_le_right hδ₀δ
  interval_cases j
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact (hK₀ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
      (hh.of_le (by norm_num)) hh₀ hα δ (le_of_max_le_left hδ') hδ z).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
  · rw [norm_iteratedFDeriv_one]
    exact (hK₁ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
      (hh.of_le (by norm_num)) hh₀ hα δ (le_of_max_le_left (le_of_max_le_right hδ')) hδ z).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε)
  · exact (hK₂ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁
      hB₂ hh hh₀ hα δ (le_of_max_le_right (le_of_max_le_right hδ')) hδ z).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε)

/-- **The derivatives of order at most two of `|h|² - 1` and `|h| - 1`.** For all degrees `m₁`
and `m₂`, every rate `0 < c < 1 / 2` and every bound `B` there are constants `K` and `δ₀ ≥ 0` such
that, in the setting of `exists_norm_iteratedFDeriv_two_log_norm_sq_le_mul_exp`, the derivatives
of order `j ≤ 2` of `|h|² - 1` and of `|h| - 1` are at most `K exp (-(c δ))` at every point. Both
are `exp f - 1` for `f = log |h|²` and `f = log |h|² / 2`, with `f ≤ 0` since `|h| ≤ 1`. -/
private theorem exists_forall_norm_iteratedFDeriv_norm_sub_one_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ}
    (B : ℝ) (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, 0 ≤ δ₀ ∧ ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ)
      (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖fderiv ℝ (fun w ↦ ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B) →
      (∀ z, ‖fderiv ℝ (fun w ↦ ‖sectionValue y₂ w‖ ^ 2) z‖ ≤ B) →
      ContDiff ℝ 5 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z, ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j (fun w ↦ ‖h w‖ ^ 2 - 1) z‖ ≤ K * Real.exp (-(c * δ)) ∧
          ‖iteratedFDeriv ℝ j (fun w ↦ ‖h w‖ - 1) z‖ ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨K, δ₀, hδ₀, hK⟩ := exists_forall_norm_iteratedFDeriv_log_norm_sq_le_mul_exp m₁ m₂ B hc₀ hc
  refine ⟨2 * max 1 K ^ 3, δ₀, hδ₀,
    fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hh
      hh₀ hα δ hδ₀δ hδ z j hj ↦ ?_⟩
  set ε := Real.exp (-(c * δ))
  have hε₀ : 0 ≤ ε := (Real.exp_pos _).le
  have hε₁ : ε ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc₀.le (hδ₀.trans hδ₀δ)))
  set f := fun w ↦ Real.log (‖h w‖ ^ 2)
  have hf : ContDiff ℝ 5 f := (hh.norm_sq ℝ).log fun w ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hh₀ w))
  have hD := hK x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂
    hh hh₀ hα δ hδ₀δ hδ z
  have hpos : 0 < ‖h z‖ := norm_pos_iff.2 (hh₀ z)
  -- `f z = log |h z|² ≤ 0`, since `|h| ≤ 1`.
  have hf₀ : f z ≤ 0 := Real.log_nonpos (by positivity) (pow_le_one₀ (norm_nonneg _)
    (norm_le_one_of_sectionValue_eq_mul hx (hy₁.of_le (by simp)) (hy₂.of_le (by simp)) hxsol
      hy₁sol hy₂sol hxlim (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁)
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂) (hh.of_le (by norm_num)) hh₀
      hα (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂) z))
  -- The constant of the Faà di Bruno bound at order `j ≤ 2`.
  have hconst : (j ! : ℝ) * max 1 K ^ (j + 1) * ε ≤ 2 * max 1 K ^ 3 * ε := by
    have hfac : (j ! : ℝ) ≤ 2 := by
      exact_mod_cast (Nat.factorial_le hj).trans_eq (by norm_num)
    gcongr
    · exact le_max_left 1 K
    · omega
  constructor
  · rw [show (fun w ↦ ‖h w‖ ^ 2 - 1) = fun w ↦ Real.exp (f w) - 1 from
      funext fun w ↦ by rw [Real.exp_log (pow_pos (norm_pos_iff.2 (hh₀ w)) 2)]]
    have hfj : ContDiffAt ℝ j f z := hf.contDiffAt.of_le (by exact_mod_cast hj.trans (by norm_num))
    exact (hfj.norm_iteratedFDeriv_exp_sub_one_le hf₀ hε₀ hε₁ fun i hi ↦ hD i (hi.trans hj)).trans
      hconst
  · -- `|h| - 1 = exp (f / 2) - 1`, and halving `f` halves its derivatives.
    have hhalf : ContDiff ℝ 5 ((2⁻¹ : ℝ) • f) := contDiff_const.smul hf
    rw [show (fun w ↦ ‖h w‖ - 1) = fun w ↦ Real.exp (((2⁻¹ : ℝ) • f) w) - 1 from
      funext fun w ↦ by
        simp only [f, Pi.smul_apply, smul_eq_mul, Real.log_pow, Nat.cast_ofNat]
        rw [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul,
          Real.exp_log (norm_pos_iff.2 (hh₀ w))]]
    have hfj : ContDiffAt ℝ j ((2⁻¹ : ℝ) • f) z :=
      hhalf.contDiffAt.of_le (by exact_mod_cast hj.trans (by norm_num))
    refine (hfj.norm_iteratedFDeriv_exp_sub_one_le
      (by simpa using mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2⁻¹) hf₀) hε₀ hε₁
      fun i hi ↦ ?_).trans hconst
    rw [iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le
      (by exact_mod_cast (hi.trans hj).trans (by norm_num))), norm_smul, Real.norm_of_nonneg
      (by norm_num)]
    have := hD i (hi.trans hj)
    have h0 : 0 ≤ ‖iteratedFDeriv ℝ i f z‖ := norm_nonneg _
    linarith

/-! ### The section -/

/-- **Uniform pointwise bound on the second derivative of the section difference.** For all
degrees `m₁` and `m₂`, every rate `0 < c < 1 / 2` and every bound `B` there are constants `K` and
`δ₀` with the following property. Let `y₁` and `y₂` be smooth plane vortices with the degree-`m₁`
and degree-`m₂` end framings and zero divisors `D₁` and `D₂`, whose sections have derivatives
`|D α_{y_i}| ≤ B` and `|D² α_{y_i}| ≤ B` everywhere, let `x` be a `C²` vortex with `|α| → 1` at
infinity, let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C⁵` factor `h`, and let `u h = |h|`.
If every zero of `D₁` is at distance at least `δ ≥ δ₀` from every zero of `D₂`, then at every point

`‖D² (α_{u · x} - α_{y₁} α_{y₂})‖ ≤ K exp (-(c δ))`.

The section difference is `(|h| - 1) α_{y₁} α_{y₂}`, whose factors have derivatives of order at
most two bounded by a constant times `exp (-(c δ))` and by a constant. The constants depend only on
`m₁`, `m₂`, `c` and `B`. -/
theorem exists_norm_iteratedFDeriv_two_sectionValue_gaugeTransform_sub_mulField_le_mul_exp
    (m₁ m₂ : ℕ) {c : ℝ} (B : ℝ) (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ)
      (u : ℂ → Circle),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖fderiv ℝ (sectionValue y₁) z‖ ≤ B) → (∀ z, ‖fderiv ℝ (sectionValue y₂) z‖ ≤ B) →
      (∀ z, ‖iteratedFDeriv ℝ 2 (sectionValue y₁) z‖ ≤ B) →
      (∀ z, ‖iteratedFDeriv ℝ 2 (sectionValue y₂) z‖ ≤ B) →
      ContDiff ℝ 5 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖iteratedFDeriv ℝ 2 (sectionValue (gaugeTransform u x - mulField y₁ y₂)) z‖ ≤
          K * Real.exp (-(c * δ)) := by
  set B' := max B 1
  obtain ⟨K, δ₀, -, hK⟩ :=
    exists_forall_norm_iteratedFDeriv_norm_sub_one_le_mul_exp m₁ m₂ (4 * (B' * B')) hc₀ hc
  refine ⟨4 * (K * (4 * (B' * B'))), δ₀, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol
    hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hB₁' hB₂' hh hh₀ hα hu δ hδ₀δ hδ z ↦ ?_⟩
  have hr := fun j hj ↦ (hK x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂
    hD₁ hD₂ (norm_fderiv_sq_norm_sectionValue_le hy₁ hy₁sol hframe₁ hB₁ hB₁')
    (norm_fderiv_sq_norm_sectionValue_le hy₂ hy₂sol hframe₂ hB₂ hB₂') hh hh₀ hα δ hδ₀δ hδ z j hj).2
  -- The section difference is `(|h| - 1) α_{y₁} α_{y₂}`.
  set r : ℂ → ℝ := fun w ↦ ‖h w‖ - 1
  set P : ℂ → ℂ := fun w ↦ sectionValue y₁ w * sectionValue y₂ w
  have hfun : sectionValue (gaugeTransform u x - mulField y₁ y₂) = (ofRealLI ∘ r) * P := by
    funext w
    simp only [Pi.mul_apply, Function.comp_apply, ofRealLI_apply, r, P, ofReal_sub, ofReal_one]
    rw [sectionValue_sub, sectionValue_gaugeTransform_eq_norm_mul_sectionValue_mulField hα hu w,
      sectionValue_mulField]
    ring
  have hrc : ContDiff ℝ 2 r := ((hh.norm ℝ hh₀).sub contDiff_const).of_le (by norm_num)
  have hrc' : ContDiff ℝ 2 (ofRealLI ∘ r) := ofRealLI.contDiff.comp hrc
  have hPc : ContDiff ℝ 2 P := (contDiff_two_sectionValue hy₁).mul (contDiff_two_sectionValue hy₂)
  have hrb : ∀ p ≤ 2, ‖iteratedFDeriv ℝ p (ofRealLI ∘ r) z‖ ≤ K * Real.exp (-(c * δ)) :=
    fun p hp ↦ by
      rw [ofRealLI.norm_iteratedFDeriv_comp_left hrc.contDiffAt (by exact_mod_cast hp)]
      exact hr p hp
  have hPb : ∀ p ≤ 2, ‖iteratedFDeriv ℝ p P z‖ ≤ 4 * (B' * B') := fun p hp ↦ by
    have := ContDiff.norm_iteratedFDeriv_mul_le_two_pow (N := 2) (contDiff_two_sectionValue hy₁)
      (contDiff_two_sectionValue hy₂)
      (norm_iteratedFDeriv_sectionValue_le hy₁ hy₁sol hframe₁ hB₁ hB₁' z)
      (norm_iteratedFDeriv_sectionValue_le hy₂ hy₂sol hframe₂ hB₂ hB₂' z) p hp
    norm_num at this
    exact this
  rw [hfun]
  have := ContDiff.norm_iteratedFDeriv_mul_le_two_pow (N := 2) hrc' hPc hrb hPb 2 le_rfl
  calc _ ≤ 2 ^ 2 * (K * Real.exp (-(c * δ)) * (4 * (B' * B'))) := this
    _ = _ := by ring

/-! ### The connection -/

/-- **The Leibniz rule for the second derivative of the right side of the scalar equation.** At a
point where the derivatives of order at most two of `g - 1` are at most `Cg` and those of `s₁` and
`s₂` at most `Cs`, the second derivative of
`(g s₁ s₂ - s₁ - s₂ + 1) / 4 = ((g - 1) s₁ s₂ + (1 - s₁) (1 - s₂)) / 4` is at most a quarter of
`4 Cg (4 Cs²)` plus the overlaps `∑ᵢ (2 choose i) ‖Dⁱ (1 - s₁)‖ ‖D²⁻ⁱ (1 - s₂)‖`. -/
private theorem norm_iteratedFDeriv_two_mul_mul_sub_sub_add_one_div_four_le {g s₁ s₂ : ℂ → ℝ}
    {z : ℂ} (hg : ContDiff ℝ 2 g) (hs₁ : ContDiff ℝ 2 s₁) (hs₂ : ContDiff ℝ 2 s₂) {Cg Cs : ℝ}
    (hgC : ∀ p ≤ 2, ‖iteratedFDeriv ℝ p (fun w ↦ g w - 1) z‖ ≤ Cg)
    (hs₁C : ∀ p ≤ 2, ‖iteratedFDeriv ℝ p s₁ z‖ ≤ Cs)
    (hs₂C : ∀ p ≤ 2, ‖iteratedFDeriv ℝ p s₂ z‖ ≤ Cs) :
    ‖iteratedFDeriv ℝ 2 (fun w ↦ (g w * (s₁ w * s₂ w) - s₁ w - s₂ w + 1) / 4) z‖ ≤
      4⁻¹ * (4 * (Cg * (4 * (Cs * Cs))) +
        (‖iteratedFDeriv ℝ 0 (fun w ↦ 1 - s₁ w) z‖ * ‖iteratedFDeriv ℝ 2 (fun w ↦ 1 - s₂ w) z‖ +
          2 * (‖iteratedFDeriv ℝ 1 (fun w ↦ 1 - s₁ w) z‖ *
            ‖iteratedFDeriv ℝ 1 (fun w ↦ 1 - s₂ w) z‖) +
          ‖iteratedFDeriv ℝ 2 (fun w ↦ 1 - s₁ w) z‖ *
            ‖iteratedFDeriv ℝ 0 (fun w ↦ 1 - s₂ w) z‖)) := by
  set G : ℂ → ℝ := fun w ↦ g w - 1
  set t₁ : ℂ → ℝ := fun w ↦ 1 - s₁ w
  set t₂ : ℂ → ℝ := fun w ↦ 1 - s₂ w
  have hG : ContDiff ℝ 2 G := hg.sub contDiff_const
  have ht₁ : ContDiff ℝ 2 t₁ := contDiff_const.sub hs₁
  have ht₂ : ContDiff ℝ 2 t₂ := contDiff_const.sub hs₂
  have hA : ContDiff ℝ 2 (G * (s₁ * s₂)) := hG.mul (hs₁.mul hs₂)
  have hB : ContDiff ℝ 2 (t₁ * t₂) := ht₁.mul ht₂
  rw [show (fun w ↦ (g w * (s₁ w * s₂ w) - s₁ w - s₂ w + 1) / 4) =
      (4⁻¹ : ℝ) • (G * (s₁ * s₂) + t₁ * t₂) from funext fun w ↦ by
        simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul, G, t₁, t₂]
        ring,
    iteratedFDeriv_const_smul_apply (f := G * (s₁ * s₂) + t₁ * t₂) (hA.add hB).contDiffAt,
    iteratedFDeriv_add_apply hA.contDiffAt hB.contDiffAt, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  gcongr
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- The first term, by the Leibniz bound at order two for both products.
    have hss : ∀ p ≤ 2, ‖iteratedFDeriv ℝ p (s₁ * s₂) z‖ ≤ 4 * (Cs * Cs) := fun p hp ↦ by
      have := ContDiff.norm_iteratedFDeriv_mul_le_two_pow (N := 2) hs₁ hs₂ hs₁C hs₂C p hp
      norm_num at this
      exact this
    have := ContDiff.norm_iteratedFDeriv_mul_le_two_pow (N := 2) hG (hs₁.mul hs₂) hgC hss 2 le_rfl
    norm_num at this
    exact this
  · -- The second term, by the Leibniz rule expanded at order two.
    refine (norm_iteratedFDeriv_mul_le ht₁ ht₂ z le_rfl).trans_eq ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul, zero_add,
      Nat.sub_zero]
    ring

/-- **The second derivative of the Laplacian of the ratio.** For all degrees `m₁` and `m₂`, every
rate `0 < c < 1 / 2` and every bound `B` there are constants `K` and `δ₀` such that, in the setting
of `exists_norm_iteratedFDeriv_two_sectionValue_gaugeTransform_sub_mulField_le_mul_exp`,
`‖D² (Δ log |h|²)‖ ≤ K exp (-(c δ))` at every point. By the scalar equation,
`4 Δ log |h|² = (|h|² - 1) s₁ s₂ + (1 - s₁) (1 - s₂)` with `s = |α|²`: in the first term the factor
`|h|² - 1` is small, and each term of the Leibniz expansion of the second is an overlap of
derivatives of the two defects. -/
private theorem exists_norm_iteratedFDeriv_two_laplacian_log_norm_sq_le_mul_exp (m₁ m₂ : ℕ)
    {c : ℝ} (B : ℝ) (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖fderiv ℝ (sectionValue y₁) z‖ ≤ B) → (∀ z, ‖fderiv ℝ (sectionValue y₂) z‖ ≤ B) →
      (∀ z, ‖iteratedFDeriv ℝ 2 (sectionValue y₁) z‖ ≤ B) →
      (∀ z, ‖iteratedFDeriv ℝ 2 (sectionValue y₂) z‖ ≤ B) →
      ContDiff ℝ 5 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖iteratedFDeriv ℝ 2 (Δ fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ≤ K * Real.exp (-(c * δ)) := by
  set B' := max B 1
  set Bs := max 1 (4 * (B' * B'))
  obtain ⟨Kg, δ₀, -, hKg⟩ :=
    exists_forall_norm_iteratedFDeriv_norm_sub_one_le_mul_exp m₁ m₂ (4 * (B' * B')) hc₀ hc
  obtain ⟨K₀, hK₀⟩ :=
    exists_norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_mul_norm_iteratedFDeriv_le_mul_exp
      m₁ m₂ 0 2 Bs hc₀.le hc
  obtain ⟨K₁, hK₁⟩ :=
    exists_norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_mul_norm_iteratedFDeriv_le_mul_exp
      m₁ m₂ 1 1 Bs hc₀.le hc
  obtain ⟨K₂, hK₂⟩ :=
    exists_norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_mul_norm_iteratedFDeriv_le_mul_exp
      m₁ m₂ 2 0 Bs hc₀.le hc
  refine ⟨4⁻¹ * (4 * (Kg * (4 * (Bs * Bs))) + (max K₀ 0 + 2 * max K₁ 0 + max K₂ 0)), δ₀,
    fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hB₁'
      hB₂' hh hh₀ hα δ hδ₀δ hδ z ↦ ?_⟩
  set ε := Real.exp (-(c * δ))
  have hε : 0 ≤ ε := (Real.exp_pos _).le
  -- By the scalar equation, `4 Δ log |h|² = |h|² s₁ s₂ - s₁ - s₂ + 1`.
  rw [laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx (hy₁.of_le (by simp))
    (hy₂.of_le (by simp)) hxsol hy₁sol hy₂sol (hh.of_le (by norm_num)) hh₀ hα
    (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂)]
  -- The global bounds on the derivatives of the defects, and the overlaps they give.
  have ht {y : ℂ → EuclideanSpace ℝ (Fin 4)} {m : ℕ} (hy : ContDiff ℝ ∞ y)
      (hysol : ∀ z, equation y z = 0)
      (hframe : Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
      (hB₁ : ∀ z, ‖fderiv ℝ (sectionValue y) z‖ ≤ B)
      (hB₂ : ∀ z, ‖iteratedFDeriv ℝ 2 (sectionValue y) z‖ ≤ B) {i : ℕ} (hi : i ≤ 2) (w : ℂ) :
      ‖iteratedFDeriv ℝ i (fun w ↦ 1 - ‖sectionValue y w‖ ^ 2) w‖ ≤ Bs :=
    norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_le hy hysol hframe hB₁ hB₂ hi w
  have h₀ := (hK₀ y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂
    (ht hy₁ hy₁sol hframe₁ hB₁ hB₁' (by norm_num)) (ht hy₂ hy₂sol hframe₂ hB₂ hB₂' le_rfl) δ hδ
    z).trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 0) hε)
  have h₁ := (hK₁ y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂
    (ht hy₁ hy₁sol hframe₁ hB₁ hB₁' (by norm_num)) (ht hy₂ hy₂sol hframe₂ hB₂ hB₂' (by norm_num))
    δ hδ z).trans (mul_le_mul_of_nonneg_right (le_max_left K₁ 0) hε)
  have h₂ := (hK₂ y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂
    (ht hy₁ hy₁sol hframe₁ hB₁ hB₁' le_rfl) (ht hy₂ hy₂sol hframe₂ hB₂ hB₂' (by norm_num)) δ hδ
    z).trans (mul_le_mul_of_nonneg_right (le_max_left K₂ 0) hε)
  -- The pointwise Leibniz bound, with `|h|² - 1` and its derivatives at most `Kg ε`.
  have hg := hKg x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
    (norm_fderiv_sq_norm_sectionValue_le hy₁ hy₁sol hframe₁ hB₁ hB₁')
    (norm_fderiv_sq_norm_sectionValue_le hy₂ hy₂sol hframe₂ hB₂ hB₂') hh hh₀ hα δ hδ₀δ hδ z
  have hKg₀ : 0 ≤ Kg * ε := (norm_nonneg _).trans (hg 0 (by norm_num)).1
  refine (norm_iteratedFDeriv_two_mul_mul_sub_sub_add_one_div_four_le (Cg := Kg * ε) (Cs := Bs)
    ((hh.norm_sq ℝ).of_le (by norm_num)) ((contDiff_two_sectionValue hy₁).norm_sq ℝ)
    ((contDiff_two_sectionValue hy₂).norm_sq ℝ)
    (fun p hp ↦ (hg p hp).1)
    (fun p hp ↦ (norm_iteratedFDeriv_sq_norm_sectionValue_le hy₁ hy₁sol hframe₁ hB₁ hB₁' z
      hp).trans (le_max_right 1 _))
    (fun p hp ↦ (norm_iteratedFDeriv_sq_norm_sectionValue_le hy₂ hy₂sol hframe₂ hB₂ hB₂' z
      hp).trans (le_max_right 1 _))).trans ?_
  nlinarith [hKg₀]

/-- **Uniform pointwise bound on the third derivative of the ratio.** For all degrees `m₁` and
`m₂`, every rate `0 < c < 1 / 2` and every bound `B` there are constants `K` and `δ₀` with the
following property. Let `y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and
degree-`m₂` end framings and zero divisors `D₁` and `D₂`, whose sections have derivatives
`|D α_{y_i}| ≤ B` and `|D² α_{y_i}| ≤ B` everywhere, let `x` be a `C²` vortex with `|α| → 1` at
infinity, and let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C⁶` factor `h`. If every zero of
`D₁` is at distance at least `δ ≥ δ₀` from every zero of `D₂`, then at every point

`‖D³ (log |h|²)‖ ≤ K exp (-(c δ))`.

This is the interior estimate for Poisson's equation applied to the second derivatives of
`log |h|²`, which obey the bound of `exists_norm_iteratedFDeriv_two_log_norm_sq_le_mul_exp`, given
the bound on the second derivatives of its Laplacian. The constants depend only on `m₁`, `m₂`, `c`
and `B`. -/
theorem exists_norm_iteratedFDeriv_three_log_norm_sq_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (B : ℝ)
    (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖fderiv ℝ (sectionValue y₁) z‖ ≤ B) → (∀ z, ‖fderiv ℝ (sectionValue y₂) z‖ ≤ B) →
      (∀ z, ‖iteratedFDeriv ℝ 2 (sectionValue y₁) z‖ ≤ B) →
      (∀ z, ‖iteratedFDeriv ℝ 2 (sectionValue y₂) z‖ ≤ B) →
      ContDiff ℝ 6 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖iteratedFDeriv ℝ 3 (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨K₂, δ₂, hK₂⟩ :=
    exists_norm_iteratedFDeriv_two_log_norm_sq_le_mul_exp m₁ m₂ (4 * (max B 1 * max B 1)) hc₀ hc
  obtain ⟨KL, δL, hKL⟩ :=
    exists_norm_iteratedFDeriv_two_laplacian_log_norm_sq_le_mul_exp m₁ m₂ B hc₀ hc
  refine ⟨8 * max K₂ 0 + 340 * max KL 0, max δ₂ δL, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol
    hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hB₁' hB₂' hh hh₀ hα δ hδ₀δ hδ z ↦ ?_⟩
  have hh₅ : ContDiff ℝ 5 h := hh.of_le (by norm_num)
  set ε := Real.exp (-(c * δ))
  have hε : 0 ≤ ε := (Real.exp_pos _).le
  have hw : ContDiff ℝ 6 fun w ↦ Real.log (‖h w‖ ^ 2) :=
    (hh.norm_sq ℝ).log fun w ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hh₀ w))
  -- The interior estimate for `D² log |h|²`, whose Laplacian is `D² (Δ log |h|²)`.
  calc ‖iteratedFDeriv ℝ (2 + 1) (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖
      ≤ 8 * (max K₂ 0 * ε) / 1 + 340 * (max KL 0 * ε) * 1 :=
        norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_laplacian_le
          (fun y _ ↦ hw.contDiffAt.of_le (by norm_num)) one_pos
          (fun y _ ↦ (hK₂ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁
            hD₂ (norm_fderiv_sq_norm_sectionValue_le hy₁ hy₁sol hframe₁ hB₁ hB₁')
            (norm_fderiv_sq_norm_sectionValue_le hy₂ hy₂sol hframe₂ hB₂ hB₂') hh₅ hh₀ hα δ
            (le_of_max_le_left hδ₀δ) hδ y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε))
          (fun y _ ↦ (hKL x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁
            hD₂ hB₁ hB₂ hB₁' hB₂' hh₅ hh₀ hα δ (le_of_max_le_right hδ₀δ) hδ y).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hε))
    _ = (8 * max K₂ 0 + 340 * max KL 0) * ε := by ring

/-- **Uniform pointwise bound on the second derivative of the connection difference.** For all
degrees `m₁` and `m₂`, every rate `0 < c < 1 / 2` and every bound `B` there are constants `K` and
`δ₀` with the following property. In the setting of
`exists_norm_iteratedFDeriv_three_log_norm_sq_le_mul_exp`, let `u h = |h|`. Then the connection
difference `a - a'` of `u · x` and the product field `mulField y₁ y₂`
(`TauCeti.Vortex.connectionDifferenceCLM`) satisfies

`‖D² (a - a')‖ ≤ K exp (-(c δ))`

at every point, since `a - a' = i ⋆d log |h|`
(`TauCeti.Vortex.norm_iteratedFDeriv_connectionDifferenceCLM_gaugeTransform_mulField_le`). With
`exists_norm_iteratedFDeriv_two_sectionValue_gaugeTransform_sub_mulField_le_mul_exp`, the second
derivatives of `u · x` and of the product field are exponentially close in the separation. The
constants depend only on `m₁`, `m₂`, `c` and `B`. -/
theorem exists_norm_iteratedFDeriv_two_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp
    (m₁ m₂ : ℕ) {c : ℝ} (B : ℝ) (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ)
      (u : ℂ → Circle),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖fderiv ℝ (sectionValue y₁) z‖ ≤ B) → (∀ z, ‖fderiv ℝ (sectionValue y₂) z‖ ≤ B) →
      (∀ z, ‖iteratedFDeriv ℝ 2 (sectionValue y₁) z‖ ≤ B) →
      (∀ z, ‖iteratedFDeriv ℝ 2 (sectionValue y₂) z‖ ≤ B) →
      ContDiff ℝ 6 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖iteratedFDeriv ℝ 2
            (fun w ↦ connectionDifferenceCLM (gaugeTransform u x w, mulField y₁ y₂ w)) z‖ ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨K, δ₀, hK⟩ := exists_norm_iteratedFDeriv_three_log_norm_sq_le_mul_exp m₁ m₂ B hc₀ hc
  refine ⟨K, δ₀, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁
    hD₂ hB₁ hB₂ hB₁' hB₂' hh hh₀ hα hu δ hδ₀δ hδ z ↦ ?_⟩
  exact (norm_iteratedFDeriv_connectionDifferenceCLM_gaugeTransform_mulField_le (n := 2)
    (hx.of_le (by norm_num)) (hy₁.of_le (by simp)) (hy₂.of_le (by simp))
    (fun w ↦ by simp [hxsol w]) (fun w ↦ by simp [hy₁sol w]) (fun w ↦ by simp [hy₂sol w]) hD₁ hD₂
    (hh.of_le (by norm_num)) hh₀ hα hu z).trans
      (hK x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂
        hB₁' hB₂' hh hh₀ hα δ hδ₀δ hδ z)

end TauCeti.Vortex
