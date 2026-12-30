/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Box
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Convex.Gauge.Lipschitz
import TauCeti.Analysis.Sobolev.LipschitzDomain.Epigraph
import TauCeti.Analysis.Sobolev.LipschitzDomain.StarConvex

/-!
# Bi-Lipschitz parametrizations of Lipschitz chart cylinders

To transfer compact embeddings from the open unit cube `TauCeti.PDE.boxDomain 0 1`,
we parametrize the entire region above a graph inside a product cylinder. Both the
parametrization and its inverse are globally Lipschitz on the ambient Euclidean space.

A boundary chart may have to be narrowed first. A graph reaching the top of a cylinder
can disconnect the part lying above it. When `3 L b < a`, where `L` is the graph bound
and `a`, `b` the normal and tangential radii, a whole ball near the top consists of star
centres by `Set.IsLipschitzChart.starConvex_inter_preimage_normalCylinder`. Radial rescaling
then gives quantitative bounds for a patch with a flat upper face.
-/

public section

open Metric Set TauCeti TauCeti.PDE
open scoped NNReal

variable {ι : Type*} [Fintype ι] {Ω : Set (EuclideanSpace ℝ ι)}

/-- A star-shaped patch with inner ball of star centres of radius `r` and outer radius
`R` is an ambient bi-Lipschitz image of the unit cube. The cube contains the
open ball of radius `1/2` about its centre and fits inside a ball of radius `√(card ι)/2`. -/
theorem IsOpen.exists_homeomorph_image_boxDomain_zero_one {p : EuclideanSpace ℝ ι}
    {r R : ℝ≥0} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hr : 0 < r)
    (hstar : ∀ z ∈ ball p r, StarConvex ℝ z Ω) (hb : Ω ⊆ closedBall p R) :
    ∃ e : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι,
      e '' (boxDomain (0 : ι → ℝ) 1 : Set _) = Ω ∧ LipschitzWith (2 * R * (2 + R * r⁻¹)) e ∧
      LipschitzWith (r⁻¹ * (NNReal.sqrt (Fintype.card ι) / 2) *
        (2 + NNReal.sqrt (Fintype.card ι))) e.symm := by
  let c : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ (1 : ℝ) / 2
  let Q := boxDomain (0 : ι → ℝ) 1
  have hs : ∀ z ∈ ball c ((1 / 2 : ℝ≥0) : ℝ), StarConvex ℝ z (Q : Set _) := by
    intro z hz x hx a b ha hb hab
    refine mem_boxDomain.mpr fun i ↦ ?_
    have hi := (PiLp.dist_apply_le z c i).trans_lt (mem_ball.mp hz)
    norm_num [c, Real.dist_eq, abs_lt] at hi
    have hz' : z i ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith
    exact convex_Ioo _ _ hz' (mem_boxDomain.mp hx i) ha hb hab
  have hQ : (Q : Set _) ⊆ closedBall c ((NNReal.sqrt (Fintype.card ι) / 2 : ℝ≥0) : ℝ) := by
    intro x hx
    rw [mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
    calc
      _ ≤ ∑ _i : ι, ((1 : ℝ) / 2) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg ?_ _
        have hi := mem_boxDomain.mp hx i
        norm_num [mem_Ioo] at hi
        rw [Real.dist_eq, abs_le]
        simp only [c]
        constructor <;> linarith
      _ = _ := by simp [div_eq_mul_inv, mul_pow]
  obtain ⟨e, -, he, hf, hg⟩ := Q.isOpen.exists_homeomorph_image_eq_of_forall_starConvex
    hΩ (nonempty_boxDomain (by simp)) hne (by norm_num : (0 : ℝ≥0) < 1 / 2) hr hs hstar hQ hb
  exact ⟨e, he, by simpa using hf, by simpa using hg⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Set.IsLipschitzChartWith

/-- For a centred chart the region inside the entire cylinder can be disconnected.
Here the graph `1 - |y - 1|` meets the ceiling at `y = 1`, separating the sections over
`0` and `2`. Consequently no continuous image of the cube can equal this chart region. -/
theorem exists_not_isPreconnected_inter_normalCylinder :
    ∃ (s : Set (WithLp 2 (ℝ × ℝ))) (φ : ℝ → ℝ), s.IsLipschitzDomainWith 1 ∧
      s.IsLipschitzChartWith 1 (AffineIsometryEquiv.refl ℝ _) φ 1 3 ∧
      ¬ IsPreconnected (s ∩ normalCylinder 1 3) := by
  let φ : ℝ → ℝ := fun y ↦ 1 - dist y 1
  have hφ : LipschitzWith 1 φ := by
    intro x y
    simpa [φ] using LipschitzWith.dist_left (1 : ℝ) x y
  let g : C(ℝ, ℝ) := ⟨φ, hφ.continuous⟩
  refine ⟨normalEpigraph g, φ, hφ.isLipschitzDomainWith_normalEpigraph (φ := g), ?_, ?_⟩
  · rw [coe_normalEpigraph]
    exact (isLipschitzChart_refl_setOf_lt_fst hφ zero_lt_one (by norm_num)).isLipschitzChartWith
      (by norm_num [φ, Real.dist_eq])
  · rw [coe_normalEpigraph]
    intro hc
    have hmem (y : ℝ) (hy : y = 0 ∨ y = 2) :
        WithLp.toLp 2 ((1 : ℝ) / 2, y) ∈
          {x : WithLp 2 (ℝ × ℝ) | g x.snd < x.fst} ∩ normalCylinder 1 3 := by
      rcases hy with rfl | rfl <;> norm_num [g, φ, Real.dist_eq]
    obtain ⟨x, ⟨hx, hx'⟩, hx1⟩ := hc.intermediate_value (hmem 0 (.inl rfl))
      (hmem 2 (.inr rfl)) (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd.continuousOn
      (by norm_num : (1 : ℝ) ∈ Icc _ _)
    have hs : x.snd = 1 := hx1
    have htop : 1 < x.fst := by simpa [g, φ, hs] using hx
    exact htop.not_ge (mem_normalCylinder.mp hx').2.1.le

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
    have heq : Ω ∩ e ⁻¹' normalCylinder a b =
        (chartEpigraph e h.lipschitzWith.continuous : Set _) ∩ e ⁻¹' normalCylinder a b :=
      inter_congr_right (fun _ hx ↦ (h.mem_iff hx.2).mpr (mem_chartEpigraph.mp hx.1))
        fun _ hx ↦ mem_chartEpigraph.mpr ((h.mem_iff hx.2).mp hx.1)
    rw [heq]
    exact (chartEpigraph _ _).isOpen.inter ((isOpen_normalCylinder _ _).preimage e.continuous)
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
