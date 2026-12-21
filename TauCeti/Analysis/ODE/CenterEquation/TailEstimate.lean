/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.CenterEquation.Transverse
public import TauCeti.Analysis.ODE.CenterEquation.Longitudinal.Amplitude
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The semi-Fredholm estimate on the tail of a degenerate end

Let `u` be a trajectory of a gradient-like flow on a Hilbert space `E` with a degenerate end at
`+∞`, and `v = u_s` its velocity, with the fold estimates `‖v‖ ≍ s⁻²` and `v' = O(s⁻³)`. The
weighted spaces of the end (`TauCeti.DegenerateEndWeight.weightedSobolev`,
`TauCeti.DegenerateEndWeight.weightedLp`) use the weight `σ = TauCeti.tailWeight v c a`, equal to
`‖v‖⁻¹ ≍ s²` on the tail, and the projection `Π_L` onto the line of `v`. They measure a section `ξ`
through the `W_u` terms

`‖σ^{1/2} ξ‖_{Lᵠ} + ‖(σ^{1/2} ξ)'‖_{Lᵠ} + ‖σ (Π_L ξ)'‖_{Lᵠ}`

and its image `η = ξ' + B ξ` under the linearized operator through the `L_u` terms
`‖σ^{1/2} η‖_{Lᵠ} + ‖σ Π_L η‖_{Lᵠ}`. Here `B(s)` is the linearization along the trajectory: it is
symmetric, it is solved by the velocity, `v' = -B v`, and it converges to an operator `B₀` whose
kernel contains the limit `e` of the directions `v / ‖v‖`.

This file proves that on a far enough tail the `W_u` terms of a section are bounded by the `L_u`
terms of its image (`TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy`),
when `-B₀` has an exponential dichotomy on the orthogonal complement of `e`. This combines the
transverse estimate of the end
(`TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_eLpNorm_deriv_le_of_dichotomy`) with the
longitudinal estimates of `TauCeti.eLpNorm_longitudinal_tailWeight_le`. Split `ξ` along the
velocity as `ξ = α v + ξ_T`, with the amplitude `α = ⟪v, ξ⟫ / ‖v‖²` and `ξ_T` orthogonal to `v`.

* **The amplitude.** Since `B` is symmetric and `v' = -B v`, the amplitude solves
  `α' ‖v‖² = ⟪v, η⟫ + 2 ⟪v', ξ_T⟫`. With `‖v'‖ / ‖v‖ = O(s⁻¹)` and `σ^{1/2} ≍ s`, this bounds
  `‖α'‖_{Lᵠ}` by the longitudinal term `‖σ Π_L η‖_{Lᵠ}` and a multiple of `‖σ^{1/2} ξ_T‖_{Lᵠ}`.
* **The transverse part.** The component `ζ` of `ξ_T` orthogonal to `e` solves
  `ζ' + B₀ ζ = P (η - α' v) - P ((B - B₀) ξ_T)`, for the orthogonal projection `P`. On a far tail
  `B - B₀` is small and `ξ_T` is at most twice `ζ`, because the direction of `v` is close to `e`,
  so the transverse estimate bounds `‖σ^{1/2} ξ_T‖_{Lᵠ}` by `‖σ^{1/2} η‖_{Lᵠ}` and
  `ε ‖α'‖_{Lᵠ}`. The factor `ε` comes from `‖P v‖ ≤ ‖v‖ ‖v / ‖v‖ - e‖` and is as small as we
  like on a far tail, so the two bounds close up.
* **The norm.** The longitudinal part `α v` costs a multiple of `‖α'‖_{Lᵠ}`, by Hardy's inequality
  (`TauCeti.eLpNorm_longitudinal_tailWeight_le`), and the derivative term `(σ^{1/2} ξ)'` costs the
  weighted term and `‖σ^{1/2} η‖_{Lᵠ}`, since the weight varies slowly and `ξ' = η - B ξ`.

The sections are compactly supported `C¹` sections supported in the tail, the dense subspace from
which `W_u` is completed. The dichotomy is read on a Banach space `X` identified with the
orthogonal complement of `e` by a linear isometric equivalence. An estimate on a tail is one of the
three pieces of the semi-Fredholm estimate of the linearized operator `∂_s + B : W_u → L_u`; the
estimates on a compact piece of the line and at the other end are not treated here.

## Main results

* `TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy`: on a far enough tail of
  a degenerate end, the `W_u` terms of a section are bounded by the `L_u` terms of its image under
  the linearized operator.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped NNReal ENNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The amplitude `⟪v, ξ⟫ / ‖v‖²` of the longitudinal part of `ξ` along a solution `v` of
`v' = -T v` with `T` symmetric: its derivative times `‖v‖²` is `⟪v, ξ' + T ξ⟫ + 2 ⟪v', ξ_T⟫`, for
the transverse part `ξ_T = ξ - (⟪v, ξ⟫ / ‖v‖²) v`. -/
private theorem hasDerivAt_amplitude {v ξ : ℝ → E} {v' ξ' : E} {T : E →L[ℝ] E} {s : ℝ}
    (hv : HasDerivAt v v' s) (hξ : HasDerivAt ξ ξ' s) (h0 : v s ≠ 0)
    (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hvT : v' = -T (v s)) :
    HasDerivAt (fun t ↦ ⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2)
      ((⟪v s, ξ' + T (ξ s)⟫_ℝ +
          2 * ⟪v', ξ s - (⟪v s, ξ s⟫_ℝ / ‖v s‖ ^ 2) • v s⟫_ℝ) / ‖v s‖ ^ 2) s := by
  have hn : ‖v s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  convert HasDerivAt.div (hv.inner ℝ hξ) hv.norm_sq hn using 1
  have hTv : ⟪v s, T (ξ s)⟫_ℝ = -⟪v', ξ s⟫_ℝ := by
    rw [← hT, hvT, inner_neg_left, neg_neg]
  rw [inner_add_right, hTv, inner_sub_right, inner_smul_right, real_inner_comm v' (v s)]
  field_simp
  ring

/-- On the tail, the derivative of the amplitude is controlled by the longitudinal part of
`η = ξ' + T ξ` and the transverse part `ξ_T` of `ξ`. -/
private theorem abs_le_of_hasDerivAt_amplitude {v ξ : ℝ → E} {v' ξ' : E} {T : E →L[ℝ] E}
    {s d : ℝ} (hv : HasDerivAt v v' s) (hξ : HasDerivAt ξ ξ' s) (h0 : v s ≠ 0)
    (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hvT : v' = -T (v s))
    (hd : HasDerivAt (fun t ↦ ⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2) d s) :
    |d| ≤ ‖‖v s‖⁻¹ • (ℝ ∙ v s).starProjection (ξ' + T (ξ s))‖ +
      2 * (‖v'‖ / ‖v s‖ ^ 2) * ‖ξ s - (⟪v s, ξ s⟫_ℝ / ‖v s‖ ^ 2) • v s‖ := by
  rw [hd.unique (hasDerivAt_amplitude hv hξ h0 hT hvT)]
  have hn : 0 < ‖v s‖ := norm_pos_iff.2 h0
  set w := ξ s - (⟪v s, ξ s⟫_ℝ / ‖v s‖ ^ 2) • v s
  have hproj : ‖‖v s‖⁻¹ • (ℝ ∙ v s).starProjection (ξ' + T (ξ s))‖ =
      |⟪v s, ξ' + T (ξ s)⟫_ℝ| / ‖v s‖ ^ 2 := by
    rw [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq, smul_smul,
      norm_smul, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_div, abs_norm, abs_of_pos (pow_pos hn 2)]
    field_simp
  rw [hproj, abs_div, abs_of_pos (pow_pos hn 2)]
  have h2 : |2 * ⟪v', w⟫_ℝ| ≤ 2 * (‖v'‖ * ‖w‖) := by
    rw [abs_mul, abs_two]
    gcongr
    exact abs_real_inner_le_norm _ _
  calc |⟪v s, ξ' + T (ξ s)⟫_ℝ + 2 * ⟪v', w⟫_ℝ| / ‖v s‖ ^ 2
      ≤ (|⟪v s, ξ' + T (ξ s)⟫_ℝ| + 2 * (‖v'‖ * ‖w‖)) / ‖v s‖ ^ 2 := by
        gcongr
        exact (abs_add_le _ _).trans (by gcongr)
    _ = _ := by ring

/-- The amplitude `⟪v, ξ⟫ / ‖v‖²` of a `C¹` section supported where `v` does not vanish is `C¹`. -/
private theorem contDiff_amplitude {v ξ : ℝ → E} {b : ℝ} (hv : ContDiff ℝ 1 v)
    (hξ : ContDiff ℝ 1 ξ) (hne : ∀ s ∈ Ioi b, v s ≠ 0) (hξb : tsupport ξ ⊆ Ioi b) :
    ContDiff ℝ 1 fun t ↦ ⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2 :=
  ((hv.inner ℝ hξ).contDiffOn.div (hv.norm_sq ℝ).contDiffOn
    fun s hs ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hne s hs))).contDiff_of_tsupport_subset
    isOpen_Ioi ((closure_mono (Function.support_subset_iff'.2 fun t ht ↦ by
      simp [Function.notMem_support.1 ht])).trans hξb)

/-- On the tail, `‖v'‖ / ‖v‖² ≤ (K / k) ‖v‖^{-1/2}` from `k ≤ s ‖v‖^{1/2}` and
`s ‖v'‖ ≤ K ‖v‖`. -/
private theorem div_sq_le_of_le_mul_sqrt {x y s k K : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hk0 : 0 < k)
    (hk : k ≤ s * √y) (hK' : s * x ≤ K * y) : x / y ^ 2 ≤ K / k * √y⁻¹ := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ y = r ^ 2 :=
    ⟨√y, Real.sqrt_pos.2 hy, (Real.sq_sqrt hy.le).symm⟩
  rw [Real.sqrt_sq hr.le] at hk
  rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  have h1 : x * k ≤ K * r ^ 2 * r :=
    calc x * k ≤ x * (s * r) := mul_le_mul_of_nonneg_left hk hx
      _ = s * x * r := by ring
      _ ≤ K * r ^ 2 * r := by gcongr
  rw [div_le_iff₀ (by positivity)]
  calc x = x * k / k := by field_simp
    _ ≤ K * r ^ 2 * r / k := by gcongr
    _ = K / k * r⁻¹ * (r ^ 2) ^ 2 := by field_simp

/-- The image `ξ' + B ξ` of a `C¹` section under the linearized operator is supported in the
topological support of the section. -/
private theorem tsupport_deriv_add_subset {ξ : ℝ → E} {B : ℝ → E →L[ℝ] E} :
    tsupport (fun s ↦ deriv ξ s + B s (ξ s)) ⊆ tsupport ξ :=
  closure_minimal (fun s hs ↦ by
    by_contra h
    have h₁ : deriv ξ s = 0 := Function.notMem_support.1 fun h' ↦ h (support_deriv_subset h')
    exact hs (by simp [h₁, image_eq_zero_of_notMem_tsupport h])) (isClosed_tsupport ξ)

/-- The weighted longitudinal part `σ Π_L η` of a continuous section `η` supported where `v` does
not vanish is continuous. -/
private theorem continuous_tailWeight_smul_starProjection {v η : ℝ → E} {c a b : ℝ}
    (hv : Continuous v) (hne : ∀ s ≥ a, v s ≠ 0) (hab : a ≤ b) (hη : Continuous η)
    (hηb : tsupport η ⊆ Ioi b) :
    Continuous fun s ↦ tailWeight v c a s • (ℝ ∙ v s).starProjection (η s) := by
  refine ContinuousOn.continuous_of_tsupport_subset ?_ isOpen_Ioi ((closure_mono
    (Function.support_subset_iff'.2 fun t ht ↦ by simp [Function.notMem_support.1 ht])).trans hηb)
  simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
  refine (continuous_tailWeight hv hne).continuousOn.smul (ContinuousOn.smul ?_ hv.continuousOn)
  exact (hv.inner hη).continuousOn.div (hv.norm.pow 2).continuousOn fun s hs ↦ pow_ne_zero 2
    (norm_ne_zero_iff.2 (hne s (hab.trans (le_of_lt hs))))

/-- **The amplitude bound.** On a tail `(b, ∞)` where `v' = -B v` with `B` symmetric,
`k ≤ s ‖v‖^{1/2}` and `s ‖v'‖ ≤ K ‖v‖`, the derivative of the amplitude `α = ⟪v, ξ⟫ / ‖v‖²` of a
`C¹` section `ξ` supported in the tail is bounded in `Lᵠ` by the longitudinal term `σ Π_L η` of
`η = ξ' + B ξ` and the weighted transverse part `σ^{1/2} (ξ - α v)` of `ξ`. -/
private theorem eLpNorm_deriv_amplitude_le {v ξ : ℝ → E} {B : ℝ → E →L[ℝ] E} {c a b k K : ℝ}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hv : ContDiff ℝ 1 v) (hξ : ContDiff ℝ 1 ξ) (hB : Continuous B)
    (hne : ∀ s ≥ a, v s ≠ 0) (hab : a + 1 ≤ b) (hξb : tsupport ξ ⊆ Ioi b)
    (hk0 : 0 < k) (hk : ∀ s ∈ Ioi b, k ≤ s * √‖v s‖)
    (hK' : ∀ s ∈ Ioi b, s * ‖deriv v s‖ ≤ K * ‖v s‖)
    (hvB : ∀ s ∈ Ioi b, deriv v s = -B s (v s))
    (hBsymm : ∀ s ∈ Ioi b, ∀ x y, ⟪B s x, y⟫_ℝ = ⟪x, B s y⟫_ℝ) :
    eLpNorm (deriv fun t ↦ ⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2) q volume ≤
      eLpNorm (fun s ↦ tailWeight v c a s • (ℝ ∙ v s).starProjection (deriv ξ s + B s (ξ s))) q
          volume +
        ENNReal.ofReal (2 * (K / k)) * eLpNorm (fun s ↦ √(tailWeight v c a s) •
          (ξ s - (⟪v s, ξ s⟫_ℝ / ‖v s‖ ^ 2) • v s)) q volume := by
  have hneb (s : ℝ) (hs : s ∈ Ioi b) : v s ≠ 0 := hne s (by linarith [hs.out])
  have hα := contDiff_amplitude hv hξ hneb hξb
  have hη : Continuous fun s ↦ deriv ξ s + B s (ξ s) :=
    (hξ.continuous_deriv le_rfl).add (hB.clm_apply hξ.continuous)
  have hf := continuous_tailWeight_smul_starProjection (c := c) hv.continuous hne
    (by linarith : a ≤ b) hη (tsupport_deriv_add_subset.trans hξb)
  have hg : Continuous fun s ↦ √(tailWeight v c a s) • (ξ s - (⟪v s, ξ s⟫_ℝ / ‖v s‖ ^ 2) • v s) :=
    (continuous_tailWeight hv.continuous hne).sqrt.smul
      (hξ.continuous.sub (hα.continuous.smul hv.continuous))
  refine (eLpNorm_le_mul_add_mul_of_ae_norm_le hq (hα.continuous_deriv le_rfl).aestronglyMeasurable
    hf.aestronglyMeasurable hg.aestronglyMeasurable (A := 1) (B := (2 * (K / k)).toNNReal)
    (Eventually.of_forall fun s ↦ ?_)).trans_eq (by simp [ENNReal.ofReal])
  rw [NNReal.coe_one, one_mul]
  by_cases hs : s ∈ Ioi b
  · refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
      (norm_nonneg _)))
    have hσ : tailWeight v c a s = ‖v s‖⁻¹ := tailWeight_of_add_one_le (hab.trans hs.out.le)
    have hd := abs_le_of_hasDerivAt_amplitude (hv.differentiable one_ne_zero s).hasDerivAt
      (hξ.differentiable one_ne_zero s).hasDerivAt (hneb s hs) (hBsymm s hs) (hvB s hs)
      (hα.differentiable one_ne_zero s).hasDerivAt
    rw [Real.norm_eq_abs, hσ]
    refine hd.trans (add_le_add le_rfl ?_)
    have h := div_sq_le_of_le_mul_sqrt (norm_nonneg _) (norm_pos_iff.2 (hneb s hs)) hk0 (hk s hs)
      (hK' s hs)
    calc 2 * (‖deriv v s‖ / ‖v s‖ ^ 2) * ‖ξ s - (⟪v s, ξ s⟫_ℝ / ‖v s‖ ^ 2) • v s‖
        ≤ 2 * (K / k * √‖v s‖⁻¹) * ‖ξ s - (⟪v s, ξ s⟫_ℝ / ‖v s‖ ^ 2) • v s‖ := by gcongr
      _ = _ := by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; ring
  · have h0 : deriv (fun t ↦ ⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2) s = 0 :=
      Function.notMem_support.1 fun h ↦ hs (hξb ((support_deriv_subset.trans
        (closure_mono fun t ht ↦ fun h' ↦ ht (by simp [h']))) h))
    rw [h0, norm_zero]
    positivity

/-- A vector orthogonal to a unit vector `u` within `1/2` of the unit vector `e` is at most twice
its component orthogonal to `e`. -/
private theorem norm_le_two_mul_norm_orthogonalProjectionOnto {u e w : E} (he : ‖e‖ = 1)
    (hue : ‖u - e‖ ≤ 2⁻¹) (huw : ⟪u, w⟫_ℝ = 0) :
    ‖w‖ ≤ 2 * ‖(ℝ ∙ e)ᗮ.orthogonalProjectionOnto w‖ := by
  have hsplit : ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto w : E) = w - ⟪e, w⟫_ℝ • e := by
    rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ he]
  have h1 : ‖⟪e, w⟫_ℝ • e‖ ≤ 2⁻¹ * ‖w‖ := by
    have : ⟪e, w⟫_ℝ = -⟪u - e, w⟫_ℝ := by rw [inner_sub_left, huw]; ring
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, this, abs_neg]
    exact (abs_real_inner_le_norm _ _).trans (by gcongr)
  have h2 := norm_sub_norm_le w (⟪e, w⟫_ℝ • e)
  have h3 : ‖(ℝ ∙ e)ᗮ.orthogonalProjectionOnto w‖ = ‖w - ⟪e, w⟫_ℝ • e‖ := by
    rw [← hsplit, Submodule.norm_coe]
  rw [h3]
  linarith

/-- The component of `v` orthogonal to `e` is at most `‖v‖ ‖v / ‖v‖ - e‖`. -/
private theorem norm_orthogonalProjectionOnto_le (v e : E) :
    ‖(ℝ ∙ e)ᗮ.orthogonalProjectionOnto v‖ ≤ ‖v‖ * ‖‖v‖⁻¹ • v - e‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hPe : (ℝ ∙ e)ᗮ.orthogonalProjectionOnto e = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero e
  have hv' : v = ‖v‖ • (‖v‖⁻¹ • v - e) + ‖v‖ • e := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul,
      sub_add_cancel]
  conv_lhs => rw [hv']
  rw [map_add, map_smul, map_smul, hPe, smul_zero, add_zero, norm_smul, norm_norm]
  gcongr
  exact (ℝ ∙ e)ᗮ.norm_orthogonalProjectionOnto_apply_le _

/-- Let `v' = -T v` at `s`, let `B₀ e = 0` and let `A` be `-B₀` on the orthogonal complement of
`e`, with orthogonal projection `P`. Then the component `ζ = P ξ_T` of `ξ_T = ξ - α v` solves
`ζ' - A ζ - r = P (η - α' v)` at `s`, for `η = ξ' + T ξ` and the perturbation
`r = -P ((T - B₀) ξ_T)`. -/
private theorem deriv_orthogonalProjectionOnto_sub_sub_eq {v ξ : ℝ → E}
    {α : ℝ → ℝ} {T B₀ : E →L[ℝ] E} {e : E} {A : (ℝ ∙ e)ᗮ →L[ℝ] (ℝ ∙ e)ᗮ} {s : ℝ}
    (hv : DifferentiableAt ℝ v s) (hξ : DifferentiableAt ℝ ξ s) (hα : DifferentiableAt ℝ α s)
    (hvT : deriv v s = -T (v s)) (hBe : B₀ e = 0) (hA : ∀ x, (A x : E) = -B₀ x) :
    deriv (fun t ↦ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ξ t - α t • v t)) s -
        A ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ξ s - α s • v s)) -
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (-((T - B₀) (ξ s - α s • v s))) =
      (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (deriv ξ s + T (ξ s) - deriv α s • v s) := by
  set P := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  have hd : HasDerivAt (fun t ↦ P (ξ t - α t • v t))
      (P (deriv ξ s - (α s • deriv v s + deriv α s • v s))) s :=
    P.hasFDerivAt.comp_hasDerivAt s (hξ.hasDerivAt.sub (hα.hasDerivAt.smul hv.hasDerivAt))
  -- `A ζ = P (-B₀ ξ_T)`, since `ζ` differs from `ξ_T` by a multiple of `e ∈ ker B₀`.
  have hAζ (w : E) : A (P w) = P (-B₀ w) := by
    rw [← Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (A (P w)), hA,
      ← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_singleton, map_sub, map_smul, hBe, smul_zero, sub_zero]
  rw [hd.deriv, hAζ, ← map_sub, ← map_sub, hvT]
  congr 1
  simp only [sub_apply, map_sub, map_smul, smul_neg, smul_sub]
  abel

/-- The pointwise form of the transverse bound: where `‖v‖ ≤ 1` and the direction of `v` is
within `ε` of `e`, the weighted right-hand side `σ^{1/2} (ζ' - A ζ - r) = σ^{1/2} P (η - α' v)` of
the equation of `ζ` has norm at most `‖σ^{1/2} η‖ + ε |α'|`, for `σ = ‖v‖⁻¹`. -/
private theorem norm_sqrt_smul_orthogonalProjectionOnto_le {v η : E} {e : E} {d ε : ℝ}
    (hv1 : ‖v‖ ≤ 1) (hve : ‖‖v‖⁻¹ • v - e‖ ≤ ε) :
    ‖√‖v‖⁻¹ • (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (η - d • v)‖ ≤ ‖√‖v‖⁻¹ • η‖ + ε * ‖d‖ := by
  have hPv := norm_orthogonalProjectionOnto_le v e
  have hsq : √‖v‖⁻¹ * ‖v‖ ≤ 1 := by
    rw [Real.sqrt_inv, inv_mul_eq_div, Real.div_sqrt]
    exact Real.sqrt_le_one.2 hv1
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), map_sub, map_smul]
  calc √‖v‖⁻¹ * ‖(ℝ ∙ e)ᗮ.orthogonalProjectionOnto η - d • (ℝ ∙ e)ᗮ.orthogonalProjectionOnto v‖
      ≤ √‖v‖⁻¹ * (‖η‖ + ‖d‖ * (‖v‖ * ε)) := by
        gcongr
        refine (norm_sub_le _ _).trans (add_le_add
          ((ℝ ∙ e)ᗮ.norm_orthogonalProjectionOnto_apply_le η) ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hPv.trans (by gcongr)) (norm_nonneg _)
    _ = √‖v‖⁻¹ * ‖η‖ + ε * ‖d‖ * (√‖v‖⁻¹ * ‖v‖) := by ring
    _ ≤ √‖v‖⁻¹ * ‖η‖ + ε * ‖d‖ * 1 := by
        have : 0 ≤ ε := (norm_nonneg _).trans hve
        gcongr
    _ = _ := by rw [mul_one]

/-- The transverse part `ξ - (⟪v, ξ⟫ / ‖v‖²) v` of `ξ` is orthogonal to `v`, so when the direction
of `v` is within `1/2` of the unit vector `e` it is at most twice its component orthogonal to
`e`. -/
private theorem norm_sub_smul_le_two_mul_norm_orthogonalProjectionOnto {v ξ e : E} (hv : v ≠ 0)
    (he : ‖e‖ = 1) (hve : ‖‖v‖⁻¹ • v - e‖ ≤ 2⁻¹) :
    ‖ξ - (⟪v, ξ⟫_ℝ / ‖v‖ ^ 2) • v‖ ≤
      2 * ‖(ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ξ - (⟪v, ξ⟫_ℝ / ‖v‖ ^ 2) • v)‖ := by
  refine norm_le_two_mul_norm_orthogonalProjectionOnto he hve ?_
  rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.2 hv]
  ring

/-- **The right-hand side of the transverse equation.** On the tail, the component
`ζ = P ξ_T` of the transverse part of `ξ` orthogonal to `e` solves `ζ' - A ζ - r = P (η - α' v)`,
for the perturbation `r = -P ((B - B₀) ξ_T)`, and off the tail everything vanishes. So where
`‖v‖ ≤ 1` and the direction of `v` is within `ε` of `e`, the weighted right-hand side is bounded
in `Lᵠ` by `‖σ^{1/2} η‖_{Lᵠ} + ε ‖α'‖_{Lᵠ}`. -/
private theorem eLpNorm_sqrt_tailWeight_smul_deriv_sub_sub_le {v ξ : ℝ → E}
    {B : ℝ → E →L[ℝ] E} {B₀ : E →L[ℝ] E} {e : E} {A : (ℝ ∙ e)ᗮ →L[ℝ] (ℝ ∙ e)ᗮ} {c a b ε : ℝ}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hv : ContDiff ℝ 1 v) (hξ : ContDiff ℝ 1 ξ) (hB : Continuous B)
    (hne : ∀ s ≥ a, v s ≠ 0) (hab : a + 1 ≤ b) (hξb : tsupport ξ ⊆ Ioi b)
    (hvB : ∀ s ∈ Ioi b, deriv v s = -B s (v s)) (hBe : B₀ e = 0) (hA : ∀ x, (A x : E) = -B₀ x)
    (hve : ∀ s ∈ Ioi b, ‖‖v s‖⁻¹ • v s - e‖ ≤ ε) (hv1 : ∀ s ∈ Ioi b, ‖v s‖ ≤ 1) :
    eLpNorm (fun t ↦ √(tailWeight v c a t) •
        (deriv (fun t ↦ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
            (ξ t - (⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2) • v t)) t -
          A ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ξ t - (⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2) • v t)) -
          (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
            (-((B t - B₀) (ξ t - (⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2) • v t))))) q volume ≤
      eLpNorm (fun s ↦ √(tailWeight v c a s) • (deriv ξ s + B s (ξ s))) q volume +
        ENNReal.ofReal ε * eLpNorm (deriv fun t ↦ ⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2) q volume := by
  set α := fun t ↦ ⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2
  set P := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  set ζ := fun t ↦ P (ξ t - α t • v t)
  set r := fun t ↦ P (-((B t - B₀) (ξ t - α t • v t)))
  have hneb (s : ℝ) (hs : s ∈ Ioi b) : v s ≠ 0 := hne s (by linarith [hs.out])
  have hα : ContDiff ℝ 1 α := contDiff_amplitude hv hξ hneb hξb
  have hξT : ContDiff ℝ 1 fun t ↦ ξ t - α t • v t := hξ.sub (hα.smul hv)
  have hζ : ContDiff ℝ 1 ζ := P.contDiff.comp hξT
  have hσ : Continuous fun s ↦ √(tailWeight v c a s) :=
    (continuous_tailWeight hv.continuous hne).sqrt
  have hrc : Continuous r :=
    P.continuous.comp ((hB.sub continuous_const).clm_apply hξT.continuous).neg
  have hout (s : ℝ) (hs : s ∉ Ioi b) : ξ =ᶠ[𝓝 s] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hs (hξb h)
  have hξT0 (s : ℝ) (h : ξ s = 0) : ξ s - α s • v s = 0 := by simp [α, h]
  refine (eLpNorm_le_mul_add_mul_of_ae_norm_le hq (hσ.smul (((hζ.continuous_deriv le_rfl).sub
    (A.continuous.comp hζ.continuous)).sub hrc)).aestronglyMeasurable
    (hσ.smul ((hξ.continuous_deriv le_rfl).add (hB.clm_apply hξ.continuous))).aestronglyMeasurable
    (hα.continuous_deriv le_rfl).aestronglyMeasurable (A := 1) (B := ε.toNNReal)
    (f := fun t ↦ √(tailWeight v c a t) • (deriv ζ t - A (ζ t) - r t))
    (g := fun s ↦ √(tailWeight v c a s) • (deriv ξ s + B s (ξ s)))
    (Eventually.of_forall fun t ↦ ?_)).trans_eq (by simp [ENNReal.ofReal])
  by_cases ht : t ∈ Ioi b
  · rw [deriv_orthogonalProjectionOnto_sub_sub_eq (hv.differentiable one_ne_zero t)
      (hξ.differentiable one_ne_zero t) (hα.differentiable one_ne_zero t) (hvB t ht) hBe hA,
      tailWeight_of_add_one_le (hab.trans ht.out.le), NNReal.coe_one, one_mul,
      Real.coe_toNNReal _ ((norm_nonneg _).trans (hve t ht))]
    exact norm_sqrt_smul_orthogonalProjectionOnto_le (hv1 t ht) (hve t ht)
  · have hζ0 : ζ =ᶠ[𝓝 t] fun _ ↦ 0 := (hout t ht).mono fun s hs ↦ by
      simp only [ζ, hξT0 s hs, map_zero]
    rw [hζ0.deriv_eq, deriv_const, hζ0.self_of_nhds]
    simp only [r, hξT0 t (hout t ht).self_of_nhds, map_zero, neg_zero, sub_zero, smul_zero,
      norm_zero]
    positivity

/-- **The transverse bound.** Let `v' = -B v`, `‖v‖ ≤ 1`, `2 ‖B - B₀‖ ≤ δ`, and let the direction
of `v` be within `ε ≤ 1/2` of a unit vector `e` with `B₀ e = 0`, on a tail `(b, ∞)`. Let `A` be
`-B₀` on the orthogonal complement of `e`, with a weighted estimate
`‖σ^{1/2} ζ‖_{Lᵠ} ≤ C ‖σ^{1/2} (ζ' - A ζ - r)‖_{Lᵠ}` whenever `‖r‖ ≤ δ ‖ζ‖`. Then the weighted
transverse part `σ^{1/2} ξ_T` of a `C¹` section `ξ` supported in the tail is bounded by
`2 C (‖σ^{1/2} η‖_{Lᵠ} + ε ‖α'‖_{Lᵠ})`, for `η = ξ' + B ξ` and the amplitude `α`. -/
private theorem eLpNorm_transverse_le {v ξ : ℝ → E} {B : ℝ → E →L[ℝ] E}
    {B₀ : E →L[ℝ] E} {e : E} {A : (ℝ ∙ e)ᗮ →L[ℝ] (ℝ ∙ e)ᗮ} {c a b δ ε C : ℝ} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hv : ContDiff ℝ 1 v) (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ)
    (hB : Continuous B) (hne : ∀ s ≥ a, v s ≠ 0) (hab : a + 1 ≤ b) (hξb : tsupport ξ ⊆ Ioi b)
    (hvB : ∀ s ∈ Ioi b, deriv v s = -B s (v s)) (he : ‖e‖ = 1) (hBe : B₀ e = 0)
    (hA : ∀ x, (A x : E) = -B₀ x) (hε : ε ≤ 2⁻¹)
    (hve : ∀ s ∈ Ioi b, ‖‖v s‖⁻¹ • v s - e‖ ≤ ε) (hv1 : ∀ s ∈ Ioi b, ‖v s‖ ≤ 1)
    (hBδ : ∀ s ∈ Ioi b, 2 * ‖B s - B₀‖ ≤ δ)
    (hT : ∀ ζ r : ℝ → (ℝ ∙ e)ᗮ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      AEStronglyMeasurable r → (∀ t, ‖r t‖ ≤ δ * ‖ζ t‖) →
      eLpNorm (fun t ↦ √(tailWeight v c a t) • ζ t) q volume ≤
        ENNReal.ofReal C *
          eLpNorm (fun t ↦ √(tailWeight v c a t) • (deriv ζ t - A (ζ t) - r t)) q volume) :
    eLpNorm (fun s ↦ √(tailWeight v c a s) • (ξ s - (⟪v s, ξ s⟫_ℝ / ‖v s‖ ^ 2) • v s)) q
        volume ≤
      2 * (ENNReal.ofReal C *
        (eLpNorm (fun s ↦ √(tailWeight v c a s) • (deriv ξ s + B s (ξ s))) q volume +
          ENNReal.ofReal ε * eLpNorm (deriv fun t ↦ ⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2) q volume)) := by
  set α := fun t ↦ ⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2
  set P := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  set ζ := fun t ↦ P (ξ t - α t • v t)
  set r := fun t ↦ P (-((B t - B₀) (ξ t - α t • v t)))
  have hneb (s : ℝ) (hs : s ∈ Ioi b) : v s ≠ 0 := hne s (by linarith [hs.out])
  have hα : ContDiff ℝ 1 α := contDiff_amplitude hv hξ hneb hξb
  have hξT : ContDiff ℝ 1 fun t ↦ ξ t - α t • v t := hξ.sub (hα.smul hv)
  have hζ : ContDiff ℝ 1 ζ := P.contDiff.comp hξT
  have hσ : Continuous fun s ↦ √(tailWeight v c a s) :=
    (continuous_tailWeight hv.continuous hne).sqrt
  -- Off the tail, `ξ` vanishes near every point.
  have hout (s : ℝ) (hs : s ∉ Ioi b) : ξ =ᶠ[𝓝 s] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hs (hξb h)
  have hξT0 (s : ℝ) (h : ξ s = 0) : ξ s - α s • v s = 0 := by simp [α, h]
  have h2ζ (s : ℝ) : ‖ξ s - α s • v s‖ ≤ 2 * ‖ζ s‖ := by
    by_cases hs : s ∈ Ioi b
    · exact norm_sub_smul_le_two_mul_norm_orthogonalProjectionOnto (hneb s hs) he
        ((hve s hs).trans hε)
    · rw [hξT0 s (hout s hs).self_of_nhds, norm_zero]
      positivity
  have hr (t : ℝ) : ‖r t‖ ≤ δ * ‖ζ t‖ := by
    by_cases ht : t ∈ Ioi b
    · calc ‖r t‖ ≤ ‖B t - B₀‖ * ‖ξ t - α t • v t‖ :=
            ((ℝ ∙ e)ᗮ.norm_orthogonalProjectionOnto_apply_le _).trans ((norm_neg _).trans_le
              ((B t - B₀).le_opNorm _))
        _ ≤ ‖B t - B₀‖ * (2 * ‖ζ t‖) := by gcongr; exact h2ζ t
        _ ≤ δ * ‖ζ t‖ := by rw [← mul_assoc, mul_comm _ 2]; gcongr; exact hBδ t ht
    · simp only [r, ζ, hξT0 t (hout t ht).self_of_nhds, map_zero, neg_zero, norm_zero,
        mul_zero, le_refl]
  have hrc : Continuous r :=
    P.continuous.comp ((hB.sub continuous_const).clm_apply hξT.continuous).neg
  have hT' := hT ζ r hζ (hξc.mono fun t ht h ↦ ht (by simp only [ζ, hξT0 t h, map_zero]))
    hrc.aestronglyMeasurable hr
  have h3 := eLpNorm_sqrt_tailWeight_smul_deriv_sub_sub_le (c := c) hq hv hξ hB hne hab hξb hvB
    hBe hA hve hv1
  -- On the tail `ξ_T` is at most twice `ζ`.
  have h1 : eLpNorm (fun s ↦ √(tailWeight v c a s) • (ξ s - α s • v s)) q volume ≤
      2 * eLpNorm (fun t ↦ √(tailWeight v c a t) • ζ t) q volume := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hσ.smul hξT.continuous).aestronglyMeasurable
      (f := fun s ↦ √(tailWeight v c a s) • (ξ s - α s • v s))
      (g := fun t ↦ √(tailWeight v c a t) • ζ t) (c := 2)
      (Eventually.of_forall fun s ↦ ?_) q).trans_eq (by rw [ENNReal.ofReal_ofNat])
    rw [norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h2ζ s) (norm_nonneg _)
  calc _ ≤ 2 * eLpNorm (fun t ↦ √(tailWeight v c a t) • ζ t) q volume := h1
    _ ≤ _ := by gcongr; exact hT'.trans (by gcongr)

/-- Absorbing a small multiple of a finite quantity: if `x ≤ L + κ T`, `T ≤ c (N + ε x)` and
`κ c ε ≤ 1/2`, then `x ≤ 2 (L + κ c N)`. -/
private theorem le_two_mul_of_le_add_mul {x T L N κ c ε : ℝ≥0∞} (hx : x ≠ ∞)
    (h₁ : x ≤ L + κ * T) (h₂ : T ≤ c * (N + ε * x)) (hκ : κ * c * ε ≤ 2⁻¹) :
    x ≤ 2 * (L + κ * c * N) := by
  have h : 2⁻¹ * x + 2⁻¹ * x ≤ L + κ * c * N + 2⁻¹ * x := by
    calc 2⁻¹ * x + 2⁻¹ * x = x := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      _ ≤ L + κ * (c * (N + ε * x)) := h₁.trans (by gcongr)
      _ = L + κ * c * N + κ * c * ε * x := by ring
      _ ≤ L + κ * c * N + 2⁻¹ * x := by gcongr
  have h' := ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by simp) hx) h
  calc x = 2 * (2⁻¹ * x) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ _ := by gcongr

/-- The two bounds of the absorption: if `x ≤ L + κ T`, `T ≤ c (N + ε x)` and `κ c ε ≤ 1/2` with
`x` finite, then `x ≤ D (N + L)` and `T ≤ c (1 + ε D) (N + L)` for `D = 2 (1 + κ c)`. -/
private theorem le_mul_add_and_le_mul_add_of_le_add_mul {x T L N κ c ε : ℝ≥0∞} (hx : x ≠ ∞)
    (h₁ : x ≤ L + κ * T) (h₂ : T ≤ c * (N + ε * x)) (hκ : κ * c * ε ≤ 2⁻¹) :
    x ≤ 2 * (1 + κ * c) * (N + L) ∧ T ≤ c * (1 + ε * (2 * (1 + κ * c))) * (N + L) := by
  have hx' : x ≤ 2 * (1 + κ * c) * (N + L) := (le_two_mul_of_le_add_mul hx h₁ h₂ hκ).trans (by
    rw [mul_assoc 2]
    gcongr
    calc L + κ * c * N ≤ (1 + κ * c) * L + (1 + κ * c) * N := by
          gcongr
          · exact le_mul_of_one_le_left' le_self_add
          · exact le_add_self
      _ = (1 + κ * c) * (N + L) := by ring)
  refine ⟨hx', h₂.trans ?_⟩
  rw [mul_assoc c]
  gcongr
  calc N + ε * x ≤ (N + L) + ε * (2 * (1 + κ * c) * (N + L)) := by gcongr; exact le_self_add
    _ = (1 + ε * (2 * (1 + κ * c))) * (N + L) := by ring

/-- **The longitudinal terms.** On a tail `(b, ∞)` with the decay bound `s ‖v‖^{1/2} ≤ K` and the
relative-velocity bound `s ‖v'‖ ≤ K ‖v‖`, the terms `σ^{1/2} α v`, `(σ^{1/2} α v)'` and
`σ (Π_L ξ)'` of the `W_u` norm of the longitudinal part `α v = Π_L ξ` of a `C¹` section `ξ`
supported in the tail are bounded by a multiple of `‖α'‖_{Lᵠ}`, for `1 < q < ∞`. -/
private theorem eLpNorm_longitudinal_le [CompleteSpace E] {v ξ : ℝ → E} {c a b K : ℝ}
    {q : ℝ≥0∞} (hq : 1 < q) (hq' : q ≠ ∞) (hv : ContDiff ℝ 1 v) (hξ : ContDiff ℝ 1 ξ)
    (hne : ∀ s ≥ a, v s ≠ 0) (hab : a + 1 ≤ b) (hb : 0 < b) (hξb : tsupport ξ ⊆ Ioi b)
    (hK : ∀ s ∈ Ioi b, s * √‖v s‖ ≤ K) (hK' : ∀ s ∈ Ioi b, s * ‖deriv v s‖ ≤ K * ‖v s‖) :
    eLpNorm (fun s ↦ √(tailWeight v c a s) • ((⟪v s, ξ s⟫_ℝ / ‖v s‖ ^ 2) • v s)) q volume +
        eLpNorm (deriv fun s ↦ √(tailWeight v c a s) • ((⟪v s, ξ s⟫_ℝ / ‖v s‖ ^ 2) • v s)) q
          volume +
        eLpNorm (fun s ↦ tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) s)
          q volume ≤
      (1 + ENNReal.ofReal (K / b) + 2 * (ENNReal.ofReal K + ENNReal.ofReal (K ^ 2 / b)) *
          (1 + ENNReal.ofReal (q.toReal / (q.toReal - 1)))) *
        eLpNorm (deriv fun t ↦ ⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2) q volume := by
  set α := fun t ↦ ⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2
  have hneb (s : ℝ) (hs : s ∈ Ioi b) : v s ≠ 0 := hne s (by linarith [hs.out])
  have hα : ContDiff ℝ 1 α := contDiff_amplitude hv hξ hneb hξb
  have hξ0 (s : ℝ) (hs : s ∉ Ioi b) : ξ s = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hs (hξb h)
  have hproj : (fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) =
      fun s ↦ (ℝ ∙ v s).starProjection (α s • v s) := by
    funext s
    rw [Submodule.starProjection_eq_self_iff.2
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)),
      Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
  set f := fun s ↦ √(tailWeight v c a s) • (α s • v s)
  have hf : Continuous f :=
    (continuous_tailWeight hv.continuous hne).sqrt.smul (hα.continuous.smul hv.continuous)
  -- Every term vanishes off the tail, so its norm on the tail is its norm on the line.
  have hft : tsupport f ⊆ Ioi b :=
    (closure_mono fun s hs ↦ Function.mem_support.2 fun h ↦
      Function.mem_support.1 hs (by simp [f, α, h])).trans hξb
  have hgt : tsupport (fun s ↦ (ℝ ∙ v s).starProjection (α s • v s)) ⊆ Ioi b :=
    (closure_mono fun s hs ↦ Function.mem_support.2 fun h ↦
      Function.mem_support.1 hs (by simp [α, h])).trans hξb
  have L := eLpNorm_longitudinal_tailWeight_le (c := c) hq hq' hab hb
    (hv.differentiable one_ne_zero).differentiableOn hneb hK hK'
    fun x _ ↦ (hα.of_le le_rfl).contDiffOn.absolutelyContinuousOnInterval
  rw [show α b = 0 by simp [α, hξ0 b (lt_irrefl b)], eNorm_zero, zero_mul, zero_add,
    eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable (subset_tsupport f |>.trans hft),
    eLpNorm_restrict_eq_of_support_subset (aestronglyMeasurable_deriv f _)
      (support_deriv_subset.trans hft),
    eLpNorm_restrict_eq_of_support_subset (f := fun s ↦ tailWeight v c a s •
      deriv (fun s ↦ (ℝ ∙ v s).starProjection (α s • v s)) s) ((continuous_tailWeight
      hv.continuous hne).aestronglyMeasurable.smul (aestronglyMeasurable_deriv _ _))
      ((Function.support_smul_subset_right _ _).trans (support_deriv_subset.trans hgt))] at L
  rw [hproj]
  exact L.trans (by gcongr; exact Measure.restrict_le_self)

/-- **The derivative term.** If `|(σ^{1/2})'| ≤ K₀ σ^{1/2}` and `‖B‖ ≤ β` on the support of a `C¹`
section `ξ`, then `‖(σ^{1/2} ξ)'‖_{Lᵠ} ≤ (K₀ + β) ‖σ^{1/2} ξ‖_{Lᵠ} + ‖σ^{1/2} η‖_{Lᵠ}` for
`η = ξ' + B ξ`: the derivative term of the `W_u` norm costs no more than the weighted term and the
image under the linearized operator. -/
private theorem eLpNorm_deriv_sqrt_tailWeight_smul_le [CompleteSpace E] {v ξ : ℝ → E}
    {B : ℝ → E →L[ℝ] E} {c a b K₀ β : ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) (hv : ContDiff ℝ 1 v)
    (hξ : ContDiff ℝ 1 ξ) (hB : Continuous B) (hne : ∀ s ≥ a, v s ≠ 0) (hc : 0 < c)
    (hξb : tsupport ξ ⊆ Ioi b)
    (hK₀ : ∀ s, |deriv (fun s ↦ √(tailWeight v c a s)) s| ≤ K₀ * √(tailWeight v c a s))
    (hβ : ∀ s ∈ Ioi b, ‖B s‖ ≤ β) :
    eLpNorm (deriv fun s ↦ √(tailWeight v c a s) • ξ s) q volume ≤
      ENNReal.ofReal (K₀ + β) * eLpNorm (fun s ↦ √(tailWeight v c a s) • ξ s) q volume +
        eLpNorm (fun s ↦ √(tailWeight v c a s) • (deriv ξ s + B s (ξ s))) q volume := by
  have hpos (s : ℝ) : 0 < tailWeight v c a s :=
    tailWeight_pos hc (fun s hs ↦ hne s hs.le) s
  have hρ : ContDiff ℝ 1 fun s ↦ √(tailWeight v c a s) :=
    (contDiff_tailWeight hv hne).sqrt fun s ↦ (hpos s).ne'
  have hξ0 (s : ℝ) (hs : s ∉ Ioi b) : ξ s = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hs (hξb h)
  refine (eLpNorm_le_mul_add_mul_of_ae_norm_le hq (aestronglyMeasurable_deriv _ _)
    (hρ.continuous.smul hξ.continuous).aestronglyMeasurable
    (hρ.continuous.smul ((hξ.continuous_deriv le_rfl).add
      (hB.clm_apply hξ.continuous))).aestronglyMeasurable
    (f := deriv fun s ↦ √(tailWeight v c a s) • ξ s)
    (g := fun s ↦ √(tailWeight v c a s) • ξ s)
    (h := fun s ↦ √(tailWeight v c a s) • (deriv ξ s + B s (ξ s)))
    (A := (K₀ + β).toNNReal) (B := 1) (Eventually.of_forall fun s ↦ ?_)).trans_eq
    (by simp [ENNReal.ofReal])
  have hd : deriv (fun s ↦ √(tailWeight v c a s) • ξ s) s =
      √(tailWeight v c a s) • deriv ξ s + deriv (fun s ↦ √(tailWeight v c a s)) s • ξ s :=
    ((hρ.differentiable one_ne_zero s).hasDerivAt.smul
      (hξ.differentiable one_ne_zero s).hasDerivAt).deriv
  have hBξ : ‖B s (ξ s)‖ ≤ β * ‖ξ s‖ := by
    by_cases hs : s ∈ Ioi b
    · exact ((B s).le_opNorm _).trans (by gcongr; exact hβ s hs)
    · simp [hξ0 s hs]
  have hr := Real.sqrt_nonneg (tailWeight v c a s)
  have hsplit : √(tailWeight v c a s) • deriv ξ s =
      √(tailWeight v c a s) • (deriv ξ s + B s (ξ s)) - √(tailWeight v c a s) • B s (ξ s) := by
    rw [smul_add]; abel
  rw [hd, hsplit, NNReal.coe_one, one_mul]
  calc ‖√(tailWeight v c a s) • (deriv ξ s + B s (ξ s)) - √(tailWeight v c a s) • B s (ξ s) +
        deriv (fun s ↦ √(tailWeight v c a s)) s • ξ s‖
      ≤ ‖√(tailWeight v c a s) • (deriv ξ s + B s (ξ s))‖ + √(tailWeight v c a s) * (β * ‖ξ s‖) +
          K₀ * √(tailWeight v c a s) * ‖ξ s‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl
          ?_)) ?_)
        · rw [norm_smul, Real.norm_of_nonneg hr]; gcongr
        · rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hK₀ s
    _ ≤ (K₀ + β).toNNReal * ‖√(tailWeight v c a s) • ξ s‖ +
          ‖√(tailWeight v c a s) • (deriv ξ s + B s (ξ s))‖ := by
        rw [norm_smul (√(tailWeight v c a s)) (ξ s), Real.norm_of_nonneg hr]
        nlinarith [Real.le_coe_toNNReal (K₀ + β), mul_nonneg hr (norm_nonneg (ξ s))]

/-- **The tail estimate under pointwise bounds on the tail.** All the bounds on the velocity, the
linearization and its limit are assumed on one tail `(b, ∞)`, together with a transverse estimate
on the orthogonal complement of `e`, and the smallness `κ c ε ≤ 1/2` that lets the transverse
error be absorbed. Then one constant bounds the `W_u` terms of every `C¹` section supported in the
tail by the `L_u` terms of its image `η = ξ' + B ξ`. -/
private theorem exists_eLpNorm_add_le_of_forall_mem_Ioi [CompleteSpace E] {v : ℝ → E}
    {B : ℝ → E →L[ℝ] E} {B₀ : E →L[ℝ] E} {e : E} {A : (ℝ ∙ e)ᗮ →L[ℝ] (ℝ ∙ e)ᗮ}
    {c a b k K K₀ β δ ε C : ℝ} {q : ℝ≥0∞} (hq : 1 < q) (hq' : q ≠ ∞) (hv : ContDiff ℝ 1 v)
    (hB : Continuous B) (hne : ∀ s ≥ a, v s ≠ 0) (hc : 0 < c) (hab : a + 1 ≤ b) (hb : 0 < b)
    (hk0 : 0 < k) (hk : ∀ s ∈ Ioi b, k ≤ s * √‖v s‖) (hK : ∀ s ∈ Ioi b, s * √‖v s‖ ≤ K)
    (hK' : ∀ s ∈ Ioi b, s * ‖deriv v s‖ ≤ K * ‖v s‖) (hv1 : ∀ s ∈ Ioi b, ‖v s‖ ≤ 1)
    (hvB : ∀ s ∈ Ioi b, deriv v s = -B s (v s))
    (hBsymm : ∀ s ∈ Ioi b, ∀ x y, ⟪B s x, y⟫_ℝ = ⟪x, B s y⟫_ℝ) (hβ : ∀ s ∈ Ioi b, ‖B s‖ ≤ β)
    (hBδ : ∀ s ∈ Ioi b, 2 * ‖B s - B₀‖ ≤ δ) (he : ‖e‖ = 1) (hBe : B₀ e = 0)
    (hA : ∀ x, (A x : E) = -B₀ x) (hve : ∀ s ∈ Ioi b, ‖‖v s‖⁻¹ • v s - e‖ ≤ ε) (hε : ε ≤ 2⁻¹)
    (hεC : ENNReal.ofReal (2 * (K / k)) * (2 * ENNReal.ofReal C) * ENNReal.ofReal ε ≤ 2⁻¹)
    (hK₀ : ∀ s, |deriv (fun s ↦ √(tailWeight v c a s)) s| ≤ K₀ * √(tailWeight v c a s))
    (hT : ∀ ζ r : ℝ → (ℝ ∙ e)ᗮ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      AEStronglyMeasurable r → (∀ t, ‖r t‖ ≤ δ * ‖ζ t‖) →
      eLpNorm (fun t ↦ √(tailWeight v c a t) • ζ t) q volume ≤
        ENNReal.ofReal C *
          eLpNorm (fun t ↦ √(tailWeight v c a t) • (deriv ζ t - A (ζ t) - r t)) q volume) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ ξ : ℝ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ Ioi b →
      eLpNorm (fun s ↦ √(tailWeight v c a s) • ξ s) q volume +
          eLpNorm (deriv fun s ↦ √(tailWeight v c a s) • ξ s) q volume +
          eLpNorm (fun s ↦ tailWeight v c a s •
            deriv (fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) s) q volume ≤
        M * (eLpNorm (fun s ↦ √(tailWeight v c a s) • (deriv ξ s + B s (ξ s))) q volume +
          eLpNorm (fun s ↦ tailWeight v c a s •
            (ℝ ∙ v s).starProjection (deriv ξ s + B s (ξ s))) q volume) := by
  set κ := ENNReal.ofReal (2 * (K / k))
  set c₂ := 2 * ENNReal.ofReal C
  set Mℓ := 1 + ENNReal.ofReal (K / b) + 2 * (ENNReal.ofReal K + ENNReal.ofReal (K ^ 2 / b)) *
    (1 + ENNReal.ofReal (q.toReal / (q.toReal - 1)))
  set D := 2 * (1 + κ * c₂)
  refine ⟨(1 + ENNReal.ofReal (K₀ + β)) * (Mℓ * D + c₂ * (1 + ENNReal.ofReal ε * D)) + 1 +
    Mℓ * D, by finiteness, fun ξ hξ hξc hξb ↦ ?_⟩
  set α := fun t ↦ ⟪v t, ξ t⟫_ℝ / ‖v t‖ ^ 2
  set Nη := eLpNorm (fun s ↦ √(tailWeight v c a s) • (deriv ξ s + B s (ξ s))) q volume
  set NL := eLpNorm (fun s ↦ tailWeight v c a s •
    (ℝ ∙ v s).starProjection (deriv ξ s + B s (ξ s))) q volume
  set Nα := eLpNorm (deriv α) q volume
  set NT := eLpNorm (fun s ↦ √(tailWeight v c a s) • (ξ s - α s • v s)) q volume
  have hneb (s : ℝ) (hs : s ∈ Ioi b) : v s ≠ 0 := hne s (by linarith [hs.out])
  have hα : ContDiff ℝ 1 α := contDiff_amplitude hv hξ hneb hξb
  -- The amplitude and the transverse part bound each other, and the smallness absorbs the loop.
  have h₂ : Nα ≤ NL + κ * NT := eLpNorm_deriv_amplitude_le hq.le hv hξ hB hne hab hξb hk0 hk hK'
    hvB hBsymm
  have h₃ : NT ≤ c₂ * (Nη + ENNReal.ofReal ε * Nα) := (eLpNorm_transverse_le hq.le hv hξ hξc hB
    hne hab hξb hvB he hBe hA hε hve hv1 hBδ hT).trans_eq (mul_assoc _ _ _).symm
  have hαfin : Nα ≠ ∞ := ((hα.continuous_deriv le_rfl).memLp_of_hasCompactSupport
    (hξc.mono fun t ht h ↦ ht (by simp [α, h])).deriv).eLpNorm_ne_top
  obtain ⟨hNα, hNT⟩ := le_mul_add_and_le_mul_add_of_le_add_mul hαfin h₂ h₃ hεC
  -- The longitudinal part `α v` and the derivative term.
  have hL := eLpNorm_longitudinal_le (c := c) hq hq' hv hξ hne hab hb hξb hK hK'
  have hT₁ : eLpNorm (fun s ↦ √(tailWeight v c a s) • ξ s) q volume ≤
      eLpNorm (fun s ↦ √(tailWeight v c a s) • (α s • v s)) q volume + NT := by
    refine (eLpNorm_add_le hq.le).trans_eq' ?_
    congr 1
    funext s
    simp only [Pi.add_apply, ← smul_add, add_sub_cancel]
  have hT₂ := eLpNorm_deriv_sqrt_tailWeight_smul_le hq.le hv hξ hB hne hc hξb hK₀ hβ
  have hL₁ : eLpNorm (fun s ↦ √(tailWeight v c a s) • (α s • v s)) q volume ≤ Mℓ * Nα :=
    (le_add_right (le_add_right le_rfl)).trans hL
  calc _ ≤ eLpNorm (fun s ↦ √(tailWeight v c a s) • ξ s) q volume +
        (ENNReal.ofReal (K₀ + β) * eLpNorm (fun s ↦ √(tailWeight v c a s) • ξ s) q volume + Nη) +
        Mℓ * Nα := by
        gcongr
        exact le_add_self.trans hL
    _ = (1 + ENNReal.ofReal (K₀ + β)) * eLpNorm (fun s ↦ √(tailWeight v c a s) • ξ s) q volume +
        Nη + Mℓ * Nα := by ring
    _ ≤ (1 + ENNReal.ofReal (K₀ + β)) * (Mℓ * Nα + NT) + Nη + Mℓ * Nα := by
        gcongr
        exact hT₁.trans (by gcongr)
    _ ≤ (1 + ENNReal.ofReal (K₀ + β)) * (Mℓ * (D * (Nη + NL)) +
          c₂ * (1 + ENNReal.ofReal ε * D) * (Nη + NL)) + (Nη + NL) + Mℓ * (D * (Nη + NL)) := by
        gcongr
        exact le_self_add
    _ = _ := by ring

/-- Under the fold estimates `‖v‖ ≍ s⁻²` and `v' = O(s⁻³)`, eventually `k ≤ s ‖v‖^{1/2} ≤ K`,
`s ‖v'‖ ≤ K ‖v‖` and `‖v‖ ≤ 1`, for constants `0 < k` and `K`. -/
private theorem exists_eventually_fold_bounds {v : ℝ → E}
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ k K : ℝ, 0 < k ∧ ∀ᶠ s in atTop, k ≤ s * √‖v s‖ ∧ s * √‖v s‖ ≤ K ∧
      s * ‖deriv v s‖ ≤ K * ‖v s‖ ∧ ‖v s‖ ≤ 1 := by
  obtain ⟨C₁, hC₁, h₁⟩ := hfold.2.exists_pos
  obtain ⟨C₂, -, h₂⟩ := hfold.1.exists_pos
  obtain ⟨C₃, hC₃, h₃⟩ := hfold'.exists_pos
  have hv0 : Tendsto (fun s ↦ ‖v s‖) atTop (𝓝 0) :=
    hfold.1.trans_tendsto ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop)
  refine ⟨(√C₁)⁻¹, max √C₂ (C₃ * C₁), by positivity, ?_⟩
  filter_upwards [h₁.bound, h₂.bound, h₃.bound, eventually_gt_atTop 0,
    hv0.eventually (ge_mem_nhds one_pos)] with s hs₁ hs₂ hs₃ hs hv1
  simp only [norm_inv, norm_pow, Real.norm_of_nonneg hs.le, norm_norm] at hs₁ hs₂ hs₃
  have hsv : s * √‖v s‖ = √(s ^ 2 * ‖v s‖) := by
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  refine ⟨?_, ?_, ?_, hv1⟩
  · rw [hsv, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_le_iff_one_le_mul₀ hC₁]
    calc (1 : ℝ) = (s ^ 2)⁻¹ * s ^ 2 := by field_simp
      _ ≤ C₁ * ‖v s‖ * s ^ 2 := by gcongr
      _ = s ^ 2 * ‖v s‖ * C₁ := by ring
  · rw [hsv]
    refine (Real.sqrt_le_sqrt ?_).trans (le_max_left _ _)
    calc s ^ 2 * ‖v s‖ ≤ s ^ 2 * (C₂ * (s ^ 2)⁻¹) := by gcongr
      _ = C₂ := by field_simp
  · calc s * ‖deriv v s‖ ≤ s * (C₃ * (s ^ 3)⁻¹) := by gcongr
      _ = C₃ * (s ^ 2)⁻¹ := by field_simp
      _ ≤ C₃ * (C₁ * ‖v s‖) := by gcongr
      _ ≤ max √C₂ (C₃ * C₁) * ‖v s‖ := by rw [← mul_assoc]; gcongr; exact le_max_right _ _

/-- The limit `e` of the directions `v / ‖v‖` of a velocity that does not vanish on a tail is a unit
vector. When `v' = -B v` with `B → B₀` and the relative velocity `‖v'‖ / ‖v‖` tends to `0`, it lies
in the kernel of `B₀`. -/
private theorem norm_eq_one_and_apply_eq_zero {v : ℝ → E} {B : ℝ → E →L[ℝ] E}
    {B₀ : E →L[ℝ] E} {e : E} {a : ℝ} (hne : ∀ s ≥ a, v s ≠ 0)
    (hvB : ∀ᶠ s in atTop, deriv v s = -B s (v s))
    (hrel : Tendsto (fun s ↦ ‖deriv v s‖ / ‖v s‖) atTop (𝓝 0))
    (hBlim : Tendsto B atTop (𝓝 B₀)) (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e)) :
    ‖e‖ = 1 ∧ B₀ e = 0 := by
  have hv : ∀ᶠ s in atTop, v s ≠ 0 := eventually_ge_atTop a |>.mono hne
  refine ⟨tendsto_nhds_unique he.norm (tendsto_const_nhds.congr' ?_),
    tendsto_nhds_unique (((continuous_fst.clm_apply continuous_snd).tendsto (B₀, e)).comp
      (hBlim.prodMk_nhds he)) ?_⟩
  · filter_upwards [hv] with s hs
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hs)]
  · refine tendsto_zero_iff_norm_tendsto_zero.2 (hrel.congr' ?_)
    filter_upwards [hvB] with s hsB
    simp only [Function.comp_apply]
    rw [map_smul, ← neg_neg (B s (v s)), ← hsB, norm_smul, norm_neg, norm_inv, norm_norm,
      inv_mul_eq_div]

/-- A weighted estimate for `ζ' - A ζ - r` on a Banach space `X` transports along a linear isometric
equivalence `ι : X ≃ U` to the same estimate for `ζ' - A' ζ - r` on `U`, with
`A' = ι ∘ A ∘ ι⁻¹`. -/
private theorem exists_forall_eLpNorm_le_of_linearIsometryEquiv {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ι : X ≃ₗᵢ[ℝ] U) {A : X →L[ℝ] X} {w : ℝ → ℝ} {δ C : ℝ} {q : ℝ≥0∞} (hw : Continuous w)
    (hT : ∀ ζ r : ℝ → X, ContDiff ℝ 1 ζ → HasCompactSupport ζ → AEStronglyMeasurable r →
      (∀ t, ‖r t‖ ≤ δ * ‖ζ t‖) →
      eLpNorm (fun t ↦ w t • ζ t) q volume ≤
        ENNReal.ofReal C * eLpNorm (fun t ↦ w t • (deriv ζ t - A (ζ t) - r t)) q volume)
    (ζ r : ℝ → U) (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (hr : AEStronglyMeasurable r)
    (hrδ : ∀ t, ‖r t‖ ≤ δ * ‖ζ t‖) :
    eLpNorm (fun t ↦ w t • ζ t) q volume ≤ ENNReal.ofReal C * eLpNorm
      (fun t ↦ w t • (deriv ζ t - (ι.toContinuousLinearEquiv : X →L[ℝ] U).comp
        (A.comp (ι.symm.toContinuousLinearEquiv : U →L[ℝ] X)) (ζ t) - r t)) q volume := by
  set j : U →L[ℝ] X := ι.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd (t : ℝ) : deriv (fun t ↦ j (ζ t)) t = j (deriv ζ t) :=
    (j.hasFDerivAt.comp_hasDerivAt t (hζ.differentiable one_ne_zero t).hasDerivAt).deriv
  have h := hT (fun t ↦ j (ζ t)) (fun t ↦ j (r t)) (j.contDiff.comp hζ)
    (hζc.mono fun t ht h ↦ ht (by simp [h])) (j.continuous.comp_aestronglyMeasurable hr)
    (fun t ↦ by simpa [j] using hrδ t)
  have hζd : Continuous (deriv ζ) := hζ.continuous_deriv le_rfl
  have hA' : Continuous ((ι.toContinuousLinearEquiv : X →L[ℝ] U).comp
      (A.comp (ι.symm.toContinuousLinearEquiv : U →L[ℝ] X))) := ContinuousLinearMap.continuous _
  have hj := j.continuous
  have hAc := A.continuous
  convert h using 2
  · exact eLpNorm_congr_norm_ae (hw.smul hζ.continuous).aestronglyMeasurable
      (hw.smul (hj.comp hζ.continuous)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by simp [j, norm_smul])
  · have hm₁ : AEStronglyMeasurable (fun t ↦ deriv ζ t -
        (ι.toContinuousLinearEquiv : X →L[ℝ] U).comp
          (A.comp (ι.symm.toContinuousLinearEquiv : U →L[ℝ] X)) (ζ t) - r t) volume :=
      (hζd.sub (hA'.comp hζ.continuous)).aestronglyMeasurable.sub hr
    have hm₂ : AEStronglyMeasurable (fun t ↦ deriv (fun t ↦ j (ζ t)) t - A (j (ζ t)) - j (r t))
        volume := by
      simp_rw [hd]
      exact ((hj.comp hζd).sub (hAc.comp (hj.comp hζ.continuous))).aestronglyMeasurable.sub
        (hj.comp_aestronglyMeasurable hr)
    refine eLpNorm_congr_norm_ae (hw.aestronglyMeasurable.smul hm₁)
      (hw.aestronglyMeasurable.smul hm₂) (Eventually.of_forall fun t ↦ ?_)
    rw [hd, norm_smul, norm_smul, ← LinearIsometryEquiv.norm_map ι.symm]
    simp [j, map_sub]

/-- **The semi-Fredholm estimate on the tail of a degenerate end.** Let `v` be the velocity of a
trajectory with a degenerate end at `+∞`: `C¹`, nonvanishing on `[a, ∞)`, with the fold estimates
`‖v‖ ≍ s⁻²` and `v' = O(s⁻³)`, and let `σ = TauCeti.tailWeight v c a` be the weight of the end,
`c > 0`. Let the linearization `B` along the trajectory be continuous, eventually symmetric and
solved by the velocity, `v' = -B v`, and let it converge to `B₀`, while the direction `v / ‖v‖`
converges to `e`. Let `A` be `-B₀` on the orthogonal complement of `e`, read on a Banach space `X`
through a linear isometric equivalence `ι` with that complement, and let it have an exponential
dichotomy with a projection commuting with `A`. Then for `1 < q < ∞` there are a tail `(b, ∞)` and
a constant `C` such that every compactly supported `C¹` section `ξ` supported in the tail satisfies

`‖σ^{1/2} ξ‖_{Lᵠ} + ‖(σ^{1/2} ξ)'‖_{Lᵠ} + ‖σ (Π_L ξ)'‖_{Lᵠ} ≤ C (‖σ^{1/2} η‖_{Lᵠ} + ‖σ Π_L η‖_{Lᵠ})`

for `η = ξ' + B ξ` and the projection `Π_L` onto the line of the velocity: the `W_u` norm of `ξ` is
bounded by the `L_u` norm of its image under the linearized operator `∂_s + B`. -/
theorem exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy [CompleteSpace E]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {v : ℝ → E}
    {B : ℝ → E →L[ℝ] E} {B₀ : E →L[ℝ] E} {e : E} {ι : X ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ} {A P : X →L[ℝ] X}
    {K α : ℝ≥0} {c a : ℝ} {q : ℝ≥0∞} (hv : ContDiff ℝ 1 v) (hne : ∀ s ≥ a, v s ≠ 0) (hc : 0 < c)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hB : Continuous B)
    (hvB : ∀ᶠ s in atTop, deriv v s = -B s (v s))
    (hBsymm : ∀ᶠ s in atTop, ∀ x y, ⟪B s x, y⟫_ℝ = ⟪x, B s y⟫_ℝ)
    (hBlim : Tendsto B atTop (𝓝 B₀)) (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e))
    (hA : ∀ x, (ι (A x) : E) = -B₀ (ι x))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w, ‖exp (t • A) (P w)‖ ≤ K * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w, ‖exp (t • A) (w - P w)‖ ≤ K * Real.exp (α * t) * ‖w‖)
    (hα : 0 < α) (hAP : Commute A P) (hq : 1 < q) (hq' : q ≠ ∞) :
    ∃ b C : ℝ, a + 1 ≤ b ∧ ∀ ξ : ℝ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ Ioi b →
      eLpNorm (fun s ↦ √(tailWeight v c a s) • ξ s) q volume +
          eLpNorm (deriv fun s ↦ √(tailWeight v c a s) • ξ s) q volume +
          eLpNorm (fun s ↦ tailWeight v c a s •
            deriv (fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) s) q volume ≤
        ENNReal.ofReal C *
          (eLpNorm (fun s ↦ √(tailWeight v c a s) • (deriv ξ s + B s (ξ s))) q volume +
            eLpNorm (fun s ↦ tailWeight v c a s •
              (ℝ ∙ v s).starProjection (deriv ξ s + B s (ξ s))) q volume) := by
  -- The transverse estimate on the orthogonal complement of `e`, with a nonnegative constant.
  obtain ⟨C, δ, hδ, hTr⟩ :=
    exists_forall_eLpNorm_sqrt_tailWeight_smul_add_eLpNorm_deriv_le_of_dichotomy hv hne hc
      hfold.2 hfold' hs hu hα hAP hq.le
  set A' : (ℝ ∙ e)ᗮ →L[ℝ] (ℝ ∙ e)ᗮ := (ι.toContinuousLinearEquiv : X →L[ℝ] (ℝ ∙ e)ᗮ).comp
    (A.comp (ι.symm.toContinuousLinearEquiv : (ℝ ∙ e)ᗮ →L[ℝ] X))
  have hA' (y : (ℝ ∙ e)ᗮ) : (A' y : E) = -B₀ y := by simpa [A'] using hA (ι.symm y)
  have hT := exists_forall_eLpNorm_le_of_linearIsometryEquiv (C := max C 0) ι
    (continuous_tailWeight hv.continuous hne).sqrt fun ζ r hζ hζc
    hr hrδ ↦ le_self_add.trans ((hTr ζ r hζ hζc hr hrδ).trans (by gcongr; exact le_max_left _ _))
  -- The pointwise bounds of the fold estimates, and the limit direction.
  obtain ⟨k, K₁, hk0, hev⟩ := exists_eventually_fold_bounds hfold hfold'
  obtain ⟨K₀, hK₀⟩ := exists_forall_abs_deriv_sqrt_tailWeight_le hv hne hc hfold.2 hfold'
  obtain ⟨he1, hBe⟩ := norm_eq_one_and_apply_eq_zero hne hvB
    ((isBigO_norm_div_norm_inv hfold.2 hfold').trans_tendsto tendsto_inv_atTop_zero) hBlim he
  -- The smallness of the direction that absorbs the transverse error.
  set x := 2 * (max K₁ 0 / k) * (2 * max C 0)
  have hx : 0 ≤ x := by positivity
  set ε := (2 * x + 2)⁻¹
  have hε0 : 0 < ε := by positivity
  have hε : ε ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
  have hεC : ENNReal.ofReal (2 * (max K₁ 0 / k)) * (2 * ENNReal.ofReal (max C 0)) *
      ENNReal.ofReal ε ≤ 2⁻¹ := by
    calc ENNReal.ofReal (2 * (max K₁ 0 / k)) * (2 * ENNReal.ofReal (max C 0)) *
          ENNReal.ofReal ε = ENNReal.ofReal (x * ε) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal 2⁻¹ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          nlinarith
      _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  -- Choose the tail.
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (hev.and (hvB.and (hBsymm.and
    ((hBlim.norm.eventually (gt_mem_nhds (lt_add_one ‖B₀‖))).and
    (((tendsto_iff_norm_sub_tendsto_zero.1 hBlim).eventually (gt_mem_nhds (half_pos hδ))).and
    ((tendsto_iff_norm_sub_tendsto_zero.1 he).eventually (ge_mem_nhds hε0)))))))
  set b := max b₀ (max (a + 1) 1)
  have hb (s : ℝ) (hs : s ∈ Ioi b) := hb₀ s (le_trans (le_max_left _ _) hs.out.le)
  obtain ⟨M, hM, hcore⟩ := exists_eLpNorm_add_le_of_forall_mem_Ioi (K := max K₁ 0)
    (β := ‖B₀‖ + 1) hq hq' hv hB hne hc ((le_max_left _ _).trans (le_max_right _ _))
    (zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))) hk0
    (fun s hs ↦ (hb s hs).1.1) (fun s hs ↦ (hb s hs).1.2.1.trans (le_max_left _ _))
    (fun s hs ↦ (hb s hs).1.2.2.1.trans (by gcongr; exact le_max_left _ _))
    (fun s hs ↦ (hb s hs).1.2.2.2) (fun s hs ↦ (hb s hs).2.1) (fun s hs ↦ (hb s hs).2.2.1)
    (fun s hs ↦ (hb s hs).2.2.2.1.le) (fun s hs ↦ by linarith [(hb s hs).2.2.2.2.1]) he1 hBe hA'
    (fun s hs ↦ (hb s hs).2.2.2.2.2) hε hεC hK₀ hT
  exact ⟨b, M.toReal, (le_max_left _ _).trans (le_max_right _ _),
    fun ξ hξ hξc hξb ↦ (ENNReal.ofReal_toReal hM).symm ▸ hcore ξ hξ hξc hξb⟩

end TauCeti
