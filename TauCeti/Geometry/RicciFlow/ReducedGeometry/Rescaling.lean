/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Rescaling
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
import TauCeti.Algebra.Order.Group.Pointwise.Interval

/-!
# Parabolic invariance of reduced distance

Parabolic rescaling carries admissible square-time paths to admissible paths by positive
dilation of their parameter. It gives the same normalized action values and therefore the
same extended-real reduced distance. The affine time change also preserves admissible time
slabs, so the distance equality applies outside the allowed domain as well.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {T b : ℝ} {p q : M} {α : ℝ → M}

/-- Square-time dilation preserves the endpoint, regularity and integrability conditions
for admissible paths under parabolic rescaling. -/
theorem isReducedActionPath_parabolicRescale_iff (t₀ : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    IsReducedActionPath I (parabolicRescale g t₀ hQ) (Q * (T - t₀)) (Real.sqrt Q * b) p q
      (fun s ↦ α (s / Real.sqrt Q)) ↔ IsReducedActionPath I g T b p q α := by
  let c := Real.sqrt Q
  have hc : 0 < c := Real.sqrt_pos.2 hQ
  have hmul : ContDiff ℝ ∞ (fun s : ℝ ↦ c * s) := contDiff_const.mul contDiff_id
  have hdiv : ContDiff ℝ ∞ (fun s : ℝ ↦ s / c) := contDiff_id.div_const c
  have hm (s : ℝ) : Real.sqrt Q * s / Real.sqrt Q = s := mul_div_cancel_left₀ _ hc.ne'
  have hclosed : MapsTo (fun s ↦ c * s) (Icc 0 b) (Icc 0 (c * b)) :=
    fun _ hs ↦ ⟨mul_nonneg hc.le hs.1, mul_le_mul_of_nonneg_left hs.2 hc.le⟩
  have hopen : MapsTo (fun s ↦ c * s) (Ioo 0 b) (Ioo 0 (c * b)) :=
    fun _ hs ↦ ⟨mul_pos hc hs.1, mul_lt_mul_of_pos_left hs.2 hc⟩
  have hclosed' : MapsTo (fun s ↦ s / c) (Icc 0 (c * b)) (Icc 0 b) := by
    intro s hs
    exact ⟨div_nonneg hs.1 hc.le, (div_le_iff₀ hc).2 (by simpa only [mul_comm] using hs.2)⟩
  have hopen' : MapsTo (fun s ↦ s / c) (Ioo 0 (c * b)) (Ioo 0 b) := by
    intro s hs
    exact ⟨div_pos hs.1 hc, (div_lt_iff₀ hc).2 (by simpa only [mul_comm] using hs.2)⟩
  have hi := intervalIntegrable_regularizedReducedActionDensity_parabolicRescale_iff
    (g := g) t₀ T hQ α 0 b
  simp only [mul_zero] at hi
  constructor
  · intro h
    refine ⟨nonneg_of_mul_nonneg_right h.nonneg hc, ?_, ?_, ?_, ?_,
      hi.mp h.intervalIntegrable⟩
    · simpa only [zero_div] using h.source
    · simpa only [hm] using h.target
    · simpa only [Function.comp_def, c, hm] using
        h.continuousOn.comp hmul.continuous.continuousOn hclosed
    · simpa only [Function.comp_def, c, hm] using
        h.contMDiffOn.comp (hmul.of_le (by norm_num)).contMDiff.contMDiffOn hopen
  · intro h
    exact ⟨mul_nonneg hc.le h.nonneg, by simpa only [zero_div] using h.source,
      by simpa only [hm] using h.target, h.continuousOn.comp hdiv.continuous.continuousOn hclosed',
      h.contMDiffOn.comp (hdiv.of_le (by norm_num)).contMDiff.contMDiffOn hopen',
      hi.mpr h.intervalIntegrable⟩

/-- The sets of admissible square-time action values are related by multiplication by `√Q`. -/
theorem reducedActionValues_parabolicRescale (t₀ : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    reducedActionValues I (parabolicRescale g t₀ hQ) (Q * (T - t₀)) (Real.sqrt Q * b) p q =
      (fun r ↦ Real.sqrt Q * r) '' reducedActionValues I g T b p q := by
  have hc := (Real.sqrt_pos.2 hQ).ne'
  ext a
  constructor
  · intro ha
    obtain ⟨β, hβ, hval⟩ := mem_reducedActionValues_iff.mp ha
    let α : ℝ → M := fun s ↦ β (Real.sqrt Q * s)
    have hparam : (fun s ↦ α (s / Real.sqrt Q)) = β := by
      funext s
      simp only [α, ← mul_div_assoc, mul_div_cancel_left₀ _ hc]
    have hα := (isReducedActionPath_parabolicRescale_iff (α := α) t₀ hQ).mp (hparam.symm ▸ hβ)
    refine ⟨_, hα.action_mem, ?_⟩
    have hscaled := regularizedReducedAction_parabolicRescale (g := g) t₀ T hQ α 0 b
    rw [mul_zero, hparam] at hscaled
    exact hscaled.symm.trans hval
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨α, hα, rfl⟩ := mem_reducedActionValues_iff.mp hr
    apply mem_reducedActionValues_iff.mpr
    exact ⟨fun s ↦ α (s / Real.sqrt Q),
      (isReducedActionPath_parabolicRescale_iff t₀ hQ).mpr hα,
      by simpa only [mul_zero] using regularizedReducedAction_parabolicRescale t₀ T hQ α 0 b⟩

/-- The rescaled backward slab lies in the rescaled domain exactly when the original slab does. -/
private theorem parabolicRescale_backward_slab_iff (T : ℝ) {S : Set ℝ} {t₀ τ Q : ℝ}
    (hQ : 0 < Q) :
    Icc (Q * (T - t₀) - Q * τ) (Q * (T - t₀)) ⊆ (fun s ↦ t₀ + s / Q) ⁻¹' S ↔
      Icc (T - τ) T ⊆ S := by
  have hleft : Q * (T - t₀) - Q * τ = Q * (T - τ - t₀) := by ring
  have hmap : (fun s : ℝ ↦ t₀ + s / Q) = (Q⁻¹ * · + t₀) := by
    funext s
    rw [div_eq_inv_mul, add_comm]
  rw [hleft, hmap, Icc_subset_preimage_affine_iff (inv_pos.mpr hQ)]
  simp only [inv_mul_cancel_left₀ hQ.ne', sub_add_cancel]

/-- Parabolic rescaling leaves reduced distance unchanged, using the inverse image of the
original time domain under the affine change of time. -/
theorem reducedDistance_parabolicRescale (t₀ T : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (S : Set ℝ) (p q : M) (τ : ℝ) :
    reducedDistance I (parabolicRescale g t₀ hQ) ((fun s ↦ t₀ + s / Q) ⁻¹' S)
      (Q * (T - t₀)) p q (Q * τ) = reducedDistance I g S T p q τ := by
  have hslab := parabolicRescale_backward_slab_iff T (S := S) (t₀ := t₀) (τ := τ) hQ
  by_cases ht : 0 < τ ∧ Icc (T - τ) T ⊆ S
  · rw [reducedDistance_eq_iInf_of_pos_of_subset (mul_pos hQ ht.1) (hslab.mpr ht.2),
      reducedDistance_eq_iInf_of_pos_of_subset ht.1 ht.2, Real.sqrt_mul hQ.le,
      reducedActionValues_parabolicRescale t₀ hQ]
    simp only [iInf_subtype, iInf_image]
    refine iInf_congr fun r ↦ iInf_congr fun hr ↦ ?_
    obtain ⟨α, _, rfl⟩ := mem_reducedActionValues_iff.mp hr
    have hscale :=
      regularizedReducedAction_parabolicRescale (g := g) t₀ T hQ α 0 (Real.sqrt τ)
    rw [mul_zero] at hscale
    have hnorm :=
      regularizedReducedAction_parabolicRescale_div (g := g) t₀ T hQ α (Real.sqrt τ)
    rw [hscale] at hnorm
    exact congrArg (fun x : ℝ ↦ (x : EReal)) hnorm
  · by_cases hτ : 0 < τ
    · have hsub : ¬ Icc (T - τ) T ⊆ S := fun h ↦ ht ⟨hτ, h⟩
      rw [reducedDistance_eq_top_of_not_subset (fun h ↦ hsub (hslab.mp h)),
        reducedDistance_eq_top_of_not_subset hsub]
    · rw [reducedDistance_eq_top_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hQ.le (le_of_not_gt hτ)),
        reducedDistance_eq_top_of_nonpos (le_of_not_gt hτ)]

end TauCeti.Manifold
