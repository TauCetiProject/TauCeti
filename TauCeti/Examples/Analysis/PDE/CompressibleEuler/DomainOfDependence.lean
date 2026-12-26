/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Galilean
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The domain of dependence of a ball for a constant cone field

Let `E` be nontrivial and finite-dimensional, and `c₀ > 0`. For the constant cone field `(c₀, v₀)`
on the slab `[0, T) × E`, the domain of dependence of the ball `{0} × B(y, R)` is the cone
`‖x - t v₀ - y‖ < R - c₀ t`, whose slices move with the velocity `v₀` and shrink at the speed `c₀`.
The case `v₀ = 0` is computed directly, and the general case is its image under a Galilean boost.
Nontriviality is needed, since on a point every curve is constant and the whole slab depends on the
initial slice.
-/

public section

open Set Metric

namespace TauCeti.CompressibleEuler.Examples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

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
      · exact ⟨NormedSpace.normalize (p.2 - y), NormedSpace.norm_normalize h0,
          (NormedSpace.norm_smul_normalize _).symm⟩
    have hx := isPastCausalCurve_segment (u := -(c₀ • e)) (v₀ := 0) (c₀ := c₀)
      (D := Ico 0 T ×ˢ univ) (by simp [norm_smul, he, abs_of_pos hc]) hp.1.1
      fun t ht ↦ ⟨⟨ht.1, ht.2.trans_lt hp.1.2⟩, mem_univ _⟩
    obtain ⟨t, -, ht, hball⟩ := h _ _ hx (isPastInextendible_Icc fun q hq ↦ hq.1.1)
    obtain rfl : t = 0 := mem_singleton_iff.1 ht
    have heq : p.2 + (0 - p.1) • -(c₀ • e) - y = (‖p.2 - y‖ + c₀ * p.1) • e := by
      rw [add_smul, ← hey]
      module
    rw [mem_ball_iff_norm, heq, norm_smul, he, mul_one, Real.norm_of_nonneg
      (add_nonneg (norm_nonneg _) (mul_nonneg hc.le hp.1.1))] at hball
    linarith
  · have h0 : 0 ∈ J := hinext.left_mem_of_slab continuousOn_const (fun _ _ ↦ hc)
      (fun _ _ ↦ ⟨c₀, fun _ _ ↦ ⟨le_rfl, by simpa using hc.le⟩⟩) hx
    refine ⟨0, h0, mem_singleton 0, mem_ball_iff_norm.2 ?_⟩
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
    have hsymm : φ.symm q = (q.1, q.2 - q.1 • v₀) := by
      rw [ContinuousAffineEquiv.symm_apply_eq]
      simp [φ]
    rw [φ.image_eq_preimage_symm, mem_preimage, hsymm]
  have hD : φ '' (Ico 0 T ×ˢ univ) = Ico 0 T ×ˢ univ := by
    ext q
    simp [himage]
  have hS : φ '' ({0} ×ˢ ball y R) = {0} ×ˢ ball y R := by
    ext q
    rw [himage, mem_prod, mem_prod, mem_singleton_iff]
    refine and_congr_right fun (h : q.1 = 0) ↦ ?_
    simp [h]
  have h := futureDomainOfDependence_galilean (κ := fun _ ↦ (c₀, (0 : E)))
    (D := Ico 0 T ×ˢ univ) (S := {0} ×ˢ ball y R) (.refl ℝ E) v₀ 0
  rw [hD, hS, futureDomainOfDependence_static_ball hc] at h
  simp only [map_zero, zero_add] at h
  rw [h]
  ext q
  exact (himage _ q).trans (by simp)

end TauCeti.CompressibleEuler.Examples
