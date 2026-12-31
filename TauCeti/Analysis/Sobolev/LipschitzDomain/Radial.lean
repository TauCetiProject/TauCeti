/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Gauge.BoxDomain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.StarConvex

/-!
# Bi-Lipschitz parametrizations of Lipschitz chart cylinders

To transfer compact embeddings from the open unit cube `TauCeti.PDE.boxDomain 0 1`,
we parametrize the entire region above a graph inside a product cylinder. Both the
parametrization and its inverse are globally Lipschitz on the ambient Euclidean space.

A boundary chart may have to be narrowed first. A graph reaching the top of a cylinder
can disconnect the part lying above it. For a centred chart (`φ 0 = 0`), let `L` be the graph's
Lipschitz bound and `a`, `b` the normal and tangential radii. If `3 L b < a`, a whole ball near
the top consists of star centres by `Set.IsLipschitzChart.starConvex_inter_preimage_normalCylinder`.
Radial rescaling then gives quantitative bounds for a patch with a flat upper face.
-/

public section

open Metric Set TauCeti TauCeti.PDE
open scoped NNReal

variable {ι : Type*} [Fintype ι] {Ω : Set (EuclideanSpace ℝ ι)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Set.IsLipschitzChartWith

variable {L : ℝ≥0} {e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)}
  {φ : E → ℝ} {a b : ℝ}

/-- In a centred chart of normal radius `a` and tangential radius `b` with `3 L b < a`, the
part above the graph is an ambient bi-Lipschitz image of the open unit cube.
The ball of star centres has radius `min b ((a - 3 L b) / 2)`. -/
theorem exists_homeomorph_image_boxDomain_zero_one
    (h : Ω.IsLipschitzChartWith L e φ a b) (hgap : 3 * L * b < a) :
    let r := (min b ((a - 3 * L * b) / 2)).toNNReal
    let R := (2 * (a + b)).toNNReal
    ∃ f : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι,
      f '' (boxDomain (0 : ι → ℝ) 1 : Set _) = Ω ∩ e ⁻¹' normalCylinder a b ∧
      LipschitzWith (2 * R * (2 + R * r⁻¹)) f ∧
      LipschitzWith (r⁻¹ * (NNReal.sqrt (Fintype.card ι) / 2) *
        (2 + NNReal.sqrt (Fintype.card ι))) f.symm := by
  intro r R
  have ha := h.toIsLipschitzChart.height_pos
  have hb := h.toIsLipschitzChart.radius_pos
  have hLb : 0 ≤ (L : ℝ) * b := by positivity
  let c := e.symm (WithLp.toLp 2 ((a + 3 * L * b) / 2, (0 : E)))
  have hc : e c ∈ normalCylinder a b := by
    simp only [c, e.apply_symm_apply, mem_normalCylinder, WithLp.toLp_fst, WithLp.toLp_snd,
      norm_zero]
    exact ⟨by linarith, by linarith, hb⟩
  have hΩ : c ∈ Ω := (h.mem_iff hc).mpr (by
    simp only [c, e.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd, h.apply_zero]
    positivity)
  have ho : IsOpen (Ω ∩ e ⁻¹' normalCylinder a b) := by
    rw [← e.toHomeomorph.isOpen_image, AffineIsometryEquiv.coe_toHomeomorph,
      image_inter_preimage, h.toIsLipschitzChart.image_inter_normalCylinder]
    simpa only [coe_normalEpigraph, ContinuousMap.coe_mk] using
      (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩).isOpen.inter (isOpen_normalCylinder a b)
  have hr : 0 < min b ((a - 3 * L * b) / 2) := lt_min hb (half_pos (sub_pos.mpr hgap))
  refine ho.exists_homeomorph_image_boxDomain_zero_one (p := c) ⟨c, hΩ, hc⟩
    (Real.toNNReal_pos.mpr hr) ?_ ?_
  · intro z hz
    have hd := mem_ball.mp hz
    rw [Real.coe_toNNReal _ hr.le, ← e.isometry.dist_eq] at hd
    have h₁ := (WithLp.dist_fst_le _ _).trans_lt (lt_min_iff.mp hd).2
    have h₂ := (WithLp.dist_snd_le _ _).trans_lt (lt_min_iff.mp hd).1
    simp only [c, e.apply_symm_apply, WithLp.toLp_fst, Real.dist_eq, abs_lt] at h₁
    simp only [c, e.apply_symm_apply, WithLp.toLp_snd, dist_zero_right] at h₂
    apply h.toIsLipschitzChart.starConvex_inter_preimage_normalCylinder
    · exact mem_normalCylinder.mpr ⟨by linarith, by linarith, h₂⟩
    · rw [h.apply_zero]; linarith
  · intro z hz
    rw [mem_closedBall, ← e.isometry.dist_eq, Real.coe_toNNReal _ (by positivity), two_mul]
    exact (dist_triangle_right _ _ 0).trans (add_le_add
      (mem_ball.mp (normalCylinder_subset_ball _ _ hz.2)).le
      (mem_ball.mp (normalCylinder_subset_ball _ _ hc)).le)

/-- Every centred chart admits a restriction of its tangential radius, preserving
its coordinates, graph and normal radius, whose entire domain patch is an ambient bi-Lipschitz
image of the open unit cube. -/
theorem exists_mono_radii_image_boxDomain_zero_one (h : Ω.IsLipschitzChartWith L e φ a b) :
    ∃ b' ≤ b, Ω.IsLipschitzChartWith L e φ a b' ∧ 3 * L * b' < a ∧
      ∃ (f : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι) (K : ℝ≥0),
        f '' (boxDomain (0 : ι → ℝ) 1 : Set _) = Ω ∩ e ⁻¹' normalCylinder a b' ∧
        LipschitzWith K f ∧ LipschitzWith K f.symm := by
  obtain ⟨r, hr, hc, hgap⟩ := h.exists_mono_radii_two_mul_lt
  have hr₀ := hc.toIsLipschitzChart.radius_pos
  have hc' := hc.mono_radii hc.toIsLipschitzChart.height_pos (half_pos hr₀)
    le_rfl (half_le_self hr₀.le)
  have hgap' : 3 * L * (r / 2) < a := by linarith [hc.toIsLipschitzChart.height_pos]
  obtain ⟨f, hf, hl, hl'⟩ := hc'.exists_homeomorph_image_boxDomain_zero_one hgap'
  exact ⟨r / 2, (half_le_self hr₀.le).trans hr, hc', hgap', f, max _ _, hf,
    hl.weaken (le_max_left _ _), hl'.weaken (le_max_right _ _)⟩

end Set.IsLipschitzChartWith
