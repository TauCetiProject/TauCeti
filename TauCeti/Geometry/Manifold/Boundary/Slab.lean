/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.LocalModels

/-!
# Slabs of one-dimensional manifolds

Let `S` be a subspace of a topological space and `h` a real-valued function continuous on `S`. If
`S` has charts with values in a one-dimensional space at its points with `a < h < b`, and `h` itself
is a chart of `S` near its points with `h = a` or `h = b`, then the slab `S ∩ h⁻¹([a, b])` carries a
topological atlas modelled on the half-line, and the boundary of this atlas consists of the points
with `h = a` or `h = b`
(`TauCeti.exists_chartedSpace_euclideanHalfSpace_one_inter_preimage_Icc_boundary_eq`). No Hausdorff
or countability property is claimed; when the ambient space has them, the slab is a topological
manifold with boundary.

This is the topological form, in dimension one, of the statement that the preimage of an interval
under a function with regular values at its endpoints is a manifold with boundary. It applies to
spaces of solutions of a one-parameter family of problems, with `h` the parameter.

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  Section 2, Lemma 3.
-/

public section

open Filter Set Topology
open scoped Manifold

namespace TauCeti

variable {T : Type*} [TopologicalSpace T] {S : Set T} {h : T → ℝ} {a b : ℝ}

/-- Near a point `y` at which `h` is a chart of `S`, the slab `a ≤ h ≤ b` is a half-open interval,
if the values of `h` in `[a, b]` near `h y` are those on one side of `h y`: above it for `w = 1`,
below it for `w = -1`. -/
private theorem exists_homeomorph_Ico_of_eq_fun (y : ↥(S ∩ h ⁻¹' Icc a b))
    {φ : OpenPartialHomeomorph S ℝ} (hyφ : ⟨y, y.property.1⟩ ∈ φ.source)
    (hφ : ∀ z ∈ φ.source, φ z = h z) {w : ℝ} (hw : w * w = 1) {ε : ℝ} (hε : 0 < ε)
    (hI : ∀ t ∈ Ioo (-ε) ε, h y + t * w ∈ Icc a b ↔ 0 ≤ t) :
    ∃ N ∈ 𝓝 y, ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : ↥(S ∩ h ⁻¹' Icc a b)) = y := by
  let i : ↥(S ∩ h ⁻¹' Icc a b) → S := inclusion inter_subset_left
  have hi : IsEmbedding i := .inclusion inter_subset_left
  have hir : range i = {z : S | h z ∈ Icc a b} :=
    ext fun z ↦ ⟨by rintro ⟨x, rfl⟩; exact x.property.2, fun hz ↦ ⟨⟨z, z.property, hz⟩, rfl⟩⟩
  have hφy : φ (i y) = h y := hφ _ hyφ
  have hw1 : |w| = 1 := by rcases mul_self_eq_one_iff.1 hw with rfl | rfl <;> simp
  obtain ⟨δ, hδ, hδφ⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hyφ)
  -- For small `t` the point of `S` with chart value `φ y + t w` is in the slab exactly for `t ≥ 0`.
  have hline (t : ℝ) (ht : t ∈ Ioo (-min δ ε) (min δ ε)) :
      φ (i y) + t • w ∈ φ.target ∧ (φ.symm (φ (i y) + t • w) ∈ range i ↔ 0 ≤ t) := by
    have htφ : φ (i y) + t • w ∈ φ.target := hδφ (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, smul_eq_mul, abs_mul, hw1, mul_one]
      exact (abs_lt.2 ht).trans_le (min_le_left _ _))
    refine ⟨htφ, ?_⟩
    rw [hir, mem_ofPred_eq, ← hφ _ (φ.map_target htφ), φ.right_inv htφ, hφy, smul_eq_mul]
    exact hI t (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) ht)
  obtain ⟨N, δ', hδ', e, he, hN, hNy⟩ := exists_homeomorph_Ico_of_line (z := i y) hyφ
    (φ := w • .id ℝ ℝ) (by simpa using hw) (lt_min hδ hε) hline
    fun z _ _ ↦ ⟨(φ z - φ (i y)) * w, by rw [smul_eq_mul, mul_assoc, hw]; ring⟩
  -- Pull `N` back to the slab.
  let g : i ⁻¹' N ≃ₜ N :=
    (hi.homeomorphImage (i ⁻¹' N)).trans (.setCongr (image_preimage_eq_of_subset hN))
  refine ⟨i ⁻¹' N, mem_map.1 (hi.map_nhds_eq y ▸ hNy), δ', hδ', e.trans g.symm, hi.injective ?_⟩
  exact (congrArg Subtype.val (g.apply_symm_apply (e ⟨0, left_mem_Ico.2 hδ'⟩))).trans he

/-- **The slab of a one-dimensional space between two regular values has a half-line atlas.** Let
`h` be continuous on `S` and `a < b`. If the subspace `S` has a chart with values in a
one-dimensional space `F` at each of its points with `a < h < b`, and `h` is a chart of `S` near
each of its points with `h = a` or `h = b`, then `S ∩ h⁻¹([a, b])` carries an atlas modelled on the
half-line whose boundary consists of the points with `h = a` or `h = b`. The atlas is topological:
no compatibility of its charts, and no Hausdorff property of the slab, is claimed. -/
theorem exists_chartedSpace_euclideanHalfSpace_one_inter_preimage_Icc_boundary_eq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hF : Module.finrank ℝ F = 1) (hh : ContinuousOn h S)
    (hab : a < b)
    (hint : ∀ y : S, h y ∈ Ioo a b → ∃ φ : OpenPartialHomeomorph S F, y ∈ φ.source)
    (hbd : ∀ y : S, h y = a ∨ h y = b →
      ∃ φ : OpenPartialHomeomorph S ℝ, y ∈ φ.source ∧ ∀ z ∈ φ.source, φ z = h z) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 1) ↥(S ∩ h ⁻¹' Icc a b),
      (𝓡∂ 1).boundary ↥(S ∩ h ⁻¹' Icc a b) =
        {y : ↥(S ∩ h ⁻¹' Icc a b) | h y = a ∨ h y = b} := by
  refine exists_chartedSpace_euclideanHalfSpace_one_boundary_eq hF (fun y hy ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨φ, hyφ, hφ⟩ := hbd ⟨y, y.property.1⟩ hy
    rcases hy with hy | hy
    · refine exists_homeomorph_Ico_of_eq_fun y hyφ hφ (one_mul 1) (sub_pos.2 hab) fun t ht ↦ ?_
      rw [hy, mem_Icc]
      exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith [ht.2]⟩⟩
    · refine exists_homeomorph_Ico_of_eq_fun y hyφ hφ (w := -1) (by norm_num) (sub_pos.2 hab)
        fun t ht ↦ ?_
      rw [hy, mem_Icc]
      exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨by linarith [ht.2], by linarith⟩⟩
  · have hyI : h y ∈ Ioo a b := by
      obtain ⟨ha, hb⟩ := not_or.1 hy
      exact ⟨y.property.2.1.lt_of_ne' ha, y.property.2.2.lt_of_ne hb⟩
    obtain ⟨φ, hyφ⟩ := hint ⟨y, y.property.1⟩ hyI
    -- Near `y` the slab is open in `S`.
    let i : ↥(S ∩ h ⁻¹' Icc a b) → S := inclusion inter_subset_left
    have hi : IsEmbedding i := .inclusion inter_subset_left
    let U : Set S := φ.source ∩ {z | h z ∈ Ioo a b}
    have hU : IsOpen U :=
      φ.open_source.inter (isOpen_Ioo.preimage hh.domRestrict)
    have hiU : i '' (i ⁻¹' U) = U := image_preimage_eq_of_subset fun z hz ↦
      ⟨⟨z, z.property, Ioo_subset_Icc_self hz.2⟩, rfl⟩
    exact ⟨i ⁻¹' U, (hU.preimage hi.continuous).mem_nhds ⟨hyφ, hyI⟩, φ '' U,
      φ.isOpen_image_of_subset_source hU inter_subset_left,
      ⟨((hi.homeomorphImage (i ⁻¹' U)).trans ((Homeomorph.setCongr hiU).trans
        (φ.homeomorphOfImageSubsetSource inter_subset_left rfl))).symm⟩⟩

end TauCeti
