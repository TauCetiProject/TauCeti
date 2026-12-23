/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Galilean

/-!
# The domain of dependence of a ball for a constant cone field

For a constant cone field `(c₀, v₀)` on the slab `[0, T) × E`, the domain of dependence of the ball
`{0} × B(y, R)` is the cone `‖x - t v₀ - y‖ < R - c₀ t`, whose slices move with the velocity `v₀`
and shrink at the speed `c₀`. The case `v₀ = 0` is computed directly, and the general case is its
image under a Galilean boost. The space `E` has to be nontrivial, since on a point every curve is
constant and the whole slab depends on the initial slice.
-/

public section

open Set Metric MeasureTheory

namespace TauCeti.CompressibleEuler.Examples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The segment into the past from `p` to the time `0` whose velocity has norm `c₀` is a
past-inextendible causal curve of the static field in the slab. -/
private theorem isPastCausalCurve_segment {c₀ T : ℝ} {u : E} (hu : ‖u‖ = c₀) {p : ℝ × E}
    (hp : p ∈ Ico 0 T ×ˢ (univ : Set E)) :
    IsPastCausalCurve (fun _ ↦ (c₀, (0 : E))) (Ico 0 T ×ˢ univ) p (Icc 0 p.1)
        (fun t ↦ p.2 + (t - p.1) • u) ∧
      IsPastInextendible (fun _ ↦ (c₀, (0 : E))) (Ico 0 T ×ˢ univ) p (Icc 0 p.1)
        fun t ↦ p.2 + (t - p.1) • u := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ p.2 + (t - p.1) • u) u t := by
    simpa using (((hasDerivAt_id t).sub_const p.1).smul_const u).const_add p.2
  have hC : ContDiff ℝ 1 fun t : ℝ ↦ p.2 + (t - p.1) • u := by fun_prop
  refine ⟨⟨⟨ordConnected_Icc, fun t ht ↦ ⟨⟨ht.1, ht.2.trans_lt hp.1.2⟩, mem_univ _⟩,
    hC.locallyLipschitz.locallyLipschitzOn, ?_⟩, isGreatest_Icc hp.1.1, by simp⟩,
    isPastInextendible_iff.2 fun J y hy hJ _ ↦
      Subset.antisymm (fun t ht ↦ ⟨(hy.mem t ht).1.1, hy.isGreatest.2 ht⟩) hJ⟩
  filter_upwards [Measure.ae_ne volume p.1] with t htp ht
  have h0 : 0 < p.1 := ht.1.trans_lt (lt_of_le_of_ne ht.2 htp)
  refine ⟨(hd t).differentiableAt.differentiableWithinAt, ?_⟩
  rw [(hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h0 t ht)]
  simp [hu]

/-- **The domain of dependence of a ball for a static field** `(c₀, 0)` is the backward cone over
the ball. -/
theorem futureDomainOfDependence_static_ball [FiniteDimensional ℝ E] [Nontrivial E] {c₀ : ℝ}
    (hc : 0 < c₀) (y : E) (R T : ℝ) :
    futureDomainOfDependence (fun _ ↦ (c₀, (0 : E))) (Ico 0 T ×ˢ univ) ({0} ×ˢ ball y R) =
      {p ∈ Ico 0 T ×ˢ univ | ‖p.2 - y‖ < R - c₀ * p.1} := by
  ext p
  rw [mem_futureDomainOfDependence]
  refine and_congr_right fun hp ↦ ⟨fun h ↦ ?_, fun h J x hx hinext ↦ ?_⟩
  · -- Move away from the centre at the speed `c₀`, backwards in time.
    obtain ⟨e, he, hey⟩ : ∃ e : E, ‖e‖ = 1 ∧ p.2 - y = ‖p.2 - y‖ • e := by
      rcases eq_or_ne (p.2 - y) 0 with h0 | h0
      · obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
        exact ⟨e, he, by simp [h0]⟩
      · exact ⟨‖p.2 - y‖⁻¹ • (p.2 - y), norm_smul_inv_norm h0,
          (smul_inv_smul₀ (norm_ne_zero_iff.2 h0) _).symm⟩
    obtain ⟨hx, hinext⟩ := isPastCausalCurve_segment (u := -(c₀ • e)) (c₀ := c₀)
      (by rw [norm_neg, norm_smul, he, mul_one, Real.norm_of_nonneg hc.le]) hp
    obtain ⟨t, -, ht, hball⟩ := h _ _ hx hinext
    obtain rfl : t = 0 := ht
    have heq : p.2 + (0 - p.1) • -(c₀ • e) - y = (‖p.2 - y‖ + c₀ * p.1) • e := by
      rw [add_smul, ← hey]
      module
    rw [mem_ball_iff_norm, heq, norm_smul, he, mul_one, Real.norm_of_nonneg
      (add_nonneg (norm_nonneg _) (mul_nonneg hc.le hp.1.1))] at hball
    linarith
  · have h0 : 0 ∈ J := hinext.left_mem_of_slab continuousOn_const (fun _ _ ↦ hc)
      (fun _ _ ↦ ⟨c₀, fun _ _ ↦ ⟨le_rfl, by simpa using hc.le⟩⟩) hx
    refine ⟨0, h0, rfl, mem_ball_iff_norm.2 ?_⟩
    have h₁ := hx.norm_sub_le (M := c₀) (by simp) h0 hx.isGreatest.1 hp.1.1
    rw [hx.apply_fst, norm_sub_rev, sub_zero] at h₁
    linarith [norm_sub_le_norm_sub_add_norm_sub (x 0) p.2 y]

/-- **The domain of dependence of a ball for a constant field** `(c₀, v₀)`: the cone with slices
moving at the velocity `v₀` and shrinking at the speed `c₀`. -/
theorem futureDomainOfDependence_const_ball [FiniteDimensional ℝ E] [Nontrivial E] {c₀ : ℝ}
    (hc : 0 < c₀) (v₀ y : E) (R T : ℝ) :
    futureDomainOfDependence (fun _ ↦ (c₀, v₀)) (Ico 0 T ×ˢ univ) ({0} ×ˢ ball y R) =
      {p ∈ Ico 0 T ×ˢ univ | ‖p.2 - p.1 • v₀ - y‖ < R - c₀ * p.1} := by
  -- The boost by `v₀` preserves the slab and its initial slice.
  set φ := galileanEquiv (.refl ℝ E) v₀ 0
  have himage (A : Set (ℝ × E)) (q : ℝ × E) : q ∈ φ '' A ↔ (q.1, q.2 - q.1 • v₀) ∈ A := by
    rw [φ.image_eq_preimage_symm, mem_preimage]
    simp [φ, show (LinearIsometryEquiv.refl ℝ E).symm = .refl ℝ E from rfl]
  have hD : φ '' (Ico 0 T ×ˢ univ) = Ico 0 T ×ˢ univ := by
    ext q
    simp [himage]
  have hS : φ '' ({0} ×ˢ ball y R) = {0} ×ˢ ball y R := by
    ext q
    rw [himage]
    refine and_congr_right fun h ↦ ?_
    simp [show q.1 = 0 from h]
  have h := futureDomainOfDependence_galilean (κ := fun _ ↦ (c₀, (0 : E)))
    (D := Ico 0 T ×ˢ univ) (S := {0} ×ˢ ball y R) (.refl ℝ E) v₀ 0
  rw [hD, hS, futureDomainOfDependence_static_ball hc] at h
  simp only [map_zero, zero_add] at h
  rw [h]
  ext q
  exact (himage _ q).trans (by simp)

end TauCeti.CompressibleEuler.Examples
