/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.PositiveDefinite.Isotropic.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Strict

/-!
# Isotropic correlation functions valid in every dimension

The class `Φ_∞ = TauCeti.isotropicClassInf` consists of the functions `φ`, continuous on `[0, ∞)`
with `φ(0) = 1`, for which `x ↦ φ(‖x‖)` is positive definite on `ℝ^d` for every `d ≥ 1`. By
Schoenberg's theorem these are, on `[0, ∞)`, the scale mixtures of Gaussians
`φ(t) = ∫ e^{-r² t²} dF(r)` over the probability measures `F` on `[0, ∞)`. It follows that a member
of `Φ_∞` is positive and nonincreasing on `[0, ∞)`, smooth on `(0, ∞)`, and strictly decreasing on
`[0, ∞)` unless it is constant there.

## Main statements

* `AEMeasurable.mem_isotropicClassInf_of_eq_integral_exp`: a mixture of Gaussians `e^{-r² t²}`
  with a random real `r` lies in `Φ_∞`.
* `TauCeti.mem_isotropicClassInf_iff_gaussianMixture`: Schoenberg's theorem for `Φ_∞`.
* `TauCeti.pos_of_mem_isotropicClassInf`, `TauCeti.antitoneOn_of_mem_isotropicClassInf`,
  `TauCeti.strictAntiOn_of_mem_isotropicClassInf`, `TauCeti.contDiffOn_of_mem_isotropicClassInf`:
  the properties above, collected in `TauCeti.properties_of_mem_isotropicClassInf`.

## References

* I. J. Schoenberg, *Metric spaces and completely monotone functions*, Annals of Mathematics 39
  (1938), 811–841.
* T. Gneiting, *Strictly and non-strictly positive definite functions on spheres*, Bernoulli 19
  (2013), (5), p. 1330.
* A. E. Gelfand, P. J. Diggle, M. Fuentes and P. Guttorp (eds.), *Handbook of Spatial Statistics*,
  CRC Press, 2010, (2.11), p. 22.

The statement of the mixture theorem and of the properties follows
`MSSS/RandomFields/Isotropic.lean` of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), where they are stated without proof.
-/

public section

open MeasureTheory Set
open scoped ContDiff NNReal

namespace TauCeti

variable {φ : ℝ → ℝ}

/-- **Gaussian scale mixtures lie in `Φ_∞`**: if `φ(t) = ∫ e^{-r² t²} dμ` for `t ≥ 0`, with a
real random variable `r` on a probability space, then `φ ∈ Φ_∞`. -/
theorem _root_.AEMeasurable.mem_isotropicClassInf_of_eq_integral_exp
    {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsProbabilityMeasure μ] {r : α → ℝ} (hr : AEMeasurable r μ)
    (hφ : ∀ t, 0 ≤ t → φ t = ∫ x, Real.exp (-(r x ^ 2 * t ^ 2)) ∂μ) : φ ∈ isotropicClassInf := by
  refine mem_isotropicClassInf_of_completelyMonotone_sqrt
    ((isContinuousCompletelyMonotoneOnIoi_integral_exp_neg_mul (hr.pow_const 2)
      (.of_forall fun x ↦ sq_nonneg (r x))).congr fun t ht ↦ ?_) (by simp [hφ 0 le_rfl])
  simp only [hφ _ (Real.sqrt_nonneg t), Real.sq_sqrt (mem_Ici.1 ht), mul_comm t]

/-- **Schoenberg's theorem for `Φ_∞`**: a function `φ` lies in `Φ_∞` exactly when
`φ(t) = ∫ e^{-r² t²} dF(r)`, `t ≥ 0`, for a probability measure `F` on `[0, ∞)`. -/
theorem mem_isotropicClassInf_iff_gaussianMixture :
    φ ∈ isotropicClassInf ↔ ∃ F : Measure ℝ, IsProbabilityMeasure F ∧ F (Iio 0) = 0 ∧
      ∀ t, 0 ≤ t → φ t = ∫ r, Real.exp (-(r ^ 2 * t ^ 2)) ∂F := by
  refine ⟨fun h ↦ ?_,
    fun ⟨_, _, _, hF⟩ ↦ aemeasurable_id.mem_isotropicClassInf_of_eq_integral_exp hF⟩
  obtain ⟨h0, hcm⟩ := mem_isotropicClassInf_iff_completelyMonotone_sqrt.1 h
  have := isProbabilityMeasure_bernsteinMeasure hcm (by simpa using h0)
  -- `F` is the image of the Bernstein measure of `φ(√·)` under the square root
  have hm : Measurable fun p : ℝ≥0 ↦ √(p : ℝ) := by fun_prop
  refine ⟨(bernsteinMeasure fun t ↦ φ √t).map fun p : ℝ≥0 ↦ √(p : ℝ),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 this, ?_, fun t ht ↦ ?_⟩
  · rw [Measure.map_apply hm measurableSet_Iio]
    simp [preimage, (Real.sqrt_nonneg _).not_gt]
  · have := laplaceTransform_bernsteinMeasure hcm (sq_nonneg t)
    rw [Real.sqrt_sq ht, laplaceTransform_apply] at this
    rw [← this, integral_map hm.aemeasurable (by fun_prop)]
    simp only [Real.sq_sqrt (NNReal.coe_nonneg _), mul_comm]

/-- A member of `Φ_∞` is positive on `[0, ∞)`. -/
theorem pos_of_mem_isotropicClassInf (hφ : φ ∈ isotropicClassInf) {t : ℝ} (ht : 0 ≤ t) :
    0 < φ t := by
  obtain ⟨h0, hcm⟩ := mem_isotropicClassInf_iff_completelyMonotone_sqrt.1 hφ
  simpa [Real.sqrt_sq ht] using hcm.pos (by simp [h0]) (sq_nonneg t)

/-- A member of `Φ_∞` is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_of_mem_isotropicClassInf (hφ : φ ∈ isotropicClassInf) :
    AntitoneOn φ (Ici 0) := by
  intro s hs t ht hst
  have h := (mem_isotropicClassInf_iff_completelyMonotone_sqrt.1 hφ).2.antitoneOn
    (mem_Ici.2 (sq_nonneg s)) (mem_Ici.2 (sq_nonneg t)) (pow_le_pow_left₀ hs hst 2)
  simpa only [Real.sqrt_sq (mem_Ici.1 hs), Real.sqrt_sq (mem_Ici.1 ht)] using h

/-- A member of `Φ_∞` that is not constant on `[0, ∞)` is strictly decreasing there. -/
theorem strictAntiOn_of_mem_isotropicClassInf (hφ : φ ∈ isotropicClassInf)
    (h : ∃ t, 0 ≤ t ∧ φ t ≠ 1) : StrictAntiOn φ (Ici 0) := by
  obtain ⟨h0, hcm⟩ := mem_isotropicClassInf_iff_completelyMonotone_sqrt.1 hφ
  obtain ⟨u, hu, hne⟩ := h
  intro s hs t ht hst
  have h := hcm.strictAntiOn ⟨u ^ 2, sq_nonneg u, by simpa [Real.sqrt_sq hu, h0] using hne⟩
    (mem_Ici.2 (sq_nonneg s)) (mem_Ici.2 (sq_nonneg t)) (pow_lt_pow_left₀ hst hs two_ne_zero)
  simpa only [Real.sqrt_sq (mem_Ici.1 hs), Real.sqrt_sq (mem_Ici.1 ht)] using h

/-- A member of `Φ_∞` is smooth on `(0, ∞)`. -/
theorem contDiffOn_of_mem_isotropicClassInf (hφ : φ ∈ isotropicClassInf) :
    ContDiffOn ℝ ∞ φ (Ioi 0) := by
  have h := (mem_isotropicClassInf_iff_completelyMonotone_sqrt.1 hφ).2.isCompletelyMonotoneOnIoi
  refine (h.contDiffOn.comp (contDiff_id.pow 2).contDiffOn fun t ht ↦ ?_).congr fun t ht ↦ ?_
  · exact mem_Ioi.2 (pow_pos (mem_Ioi.1 ht) 2)
  · simp [Real.sqrt_sq (mem_Ioi.1 ht).le]

/-- **Properties of the members of `Φ_∞`**: they are positive and nonincreasing on `[0, ∞)`,
strictly decreasing there unless they are constant on `[0, ∞)`, and smooth on `(0, ∞)`. -/
theorem properties_of_mem_isotropicClassInf (hφ : φ ∈ isotropicClassInf) :
    (∀ t, 0 ≤ t → 0 < φ t) ∧ AntitoneOn φ (Ici 0) ∧
      ((∃ t, 0 ≤ t ∧ φ t ≠ 1) → StrictAntiOn φ (Ici 0)) ∧ ContDiffOn ℝ ∞ φ (Ioi 0) :=
  ⟨fun _ ↦ pos_of_mem_isotropicClassInf hφ, antitoneOn_of_mem_isotropicClassInf hφ,
    strictAntiOn_of_mem_isotropicClassInf hφ, contDiffOn_of_mem_isotropicClassInf hφ⟩

end TauCeti
