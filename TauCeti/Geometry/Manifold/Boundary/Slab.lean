/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.LocalModels

/-!
# Slabs of one-dimensional manifolds

Let `S` be a subspace of a topological space and `h` a continuous real-valued function. If `S` has
charts with values in a one-dimensional space at its points with `a < h < b`, and `h` itself is a
chart of `S` near its points with `h = a` or `h = b`, then the slab `S ∩ h⁻¹([a, b])` is a
one-dimensional topological manifold with boundary, and its boundary consists of the points with
`h = a` or `h = b`
(`TauCeti.exists_chartedSpace_euclideanHalfSpace_one_inter_preimage_Icc_boundary_eq`).

This is the topological form, in dimension one, of the statement that the preimage of an interval
under a function with regular values at its endpoints is a manifold with boundary. It applies to
spaces of solutions of a one-parameter family of problems, with `h` the parameter.

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  Section 2, Lemma 3.
-/

public section

open Set Topology
open scoped Manifold

namespace TauCeti

variable {T : Type*} [TopologicalSpace T] {S S' : Set T} {h : T → ℝ} {a b : ℝ}

/-- Near a point with `h = a` at which `h` is a chart of `S`, the slab `S'` of the points of `S`
with `a ≤ h ≤ b` is a half-open interval. -/
private theorem exists_homeomorph_Ico_of_eq_left (hh : Continuous h) (hab : a < b)
    (hS' : ∀ t, t ∈ S' ↔ t ∈ S ∧ h t ∈ Icc a b) (y : S') (hy : h y = a)
    (φ : OpenPartialHomeomorph S ℝ) (hyφ : ⟨y, ((hS' y).1 y.property).1⟩ ∈ φ.source)
    (hφ : ∀ z ∈ φ.source, φ z = h z) :
    ∃ N ∈ 𝓝 y, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : S') = y := by
  let i : S' → S := fun z ↦ ⟨z, ((hS' z).1 z.property).1⟩
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hφy : φ (i y) = a := (hφ _ hyφ).trans hy
  obtain ⟨δ, hδ, hδφ⟩ := Metric.isOpen_iff.1 φ.open_target a (hφy ▸ φ.map_source hyφ)
  set ε := min δ (b - a)
  have hε : 0 < ε := lt_min hδ (sub_pos.2 hab)
  have ht (t : Ico (0 : ℝ) ε) : a + t ∈ φ.target := hδφ (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg t.property.1]
    exact t.property.2.trans_le (min_le_left _ _))
  have hhs (t : Ico (0 : ℝ) ε) : h (φ.symm (a + t)) = a + t := by
    rw [← hφ _ (φ.map_target (ht t)), φ.right_inv (ht t)]
  have hmem (t : Ico (0 : ℝ) ε) : (φ.symm (a + t) : T) ∈ S' := by
    refine (hS' _).2 ⟨Subtype.property _, ?_⟩
    rw [hhs]
    exact ⟨by linarith [t.property.1], by linarith [t.property.2, min_le_right δ (b - a)]⟩
  let N : Set S' := {z | i z ∈ φ.source ∧ h z < a + ε}
  let e : Ico (0 : ℝ) ε ≃ₜ N :=
    { toFun t := ⟨⟨φ.symm (a + t), hmem t⟩, φ.map_target (ht t), by
        rw [hhs]
        linarith [t.property.2]⟩
      invFun z := ⟨h z - a, sub_nonneg.2 ((hS' _).1 z.val.property).2.1, by
        linarith [z.property.2]⟩
      left_inv t := Subtype.ext (by simp only [hhs, add_sub_cancel_left])
      right_inv z := Subtype.ext (Subtype.ext (by
        simp only [add_sub_cancel]
        rw [← hφ (i z) z.property.1, φ.left_inv z.property.1]))
      continuous_toFun := ((continuous_subtypeVal.comp (φ.continuousOn_symm.comp_continuous
        (continuous_const.add continuous_subtypeVal) ht)).subtype_mk _).subtype_mk _
      continuous_invFun := ((hh.comp (continuous_subtypeVal.comp continuous_subtypeVal)).sub
        continuous_const).subtype_mk _ }
  refine ⟨N, ((φ.open_source.preimage hi).inter (isOpen_lt (hh.comp continuous_subtypeVal)
    continuous_const)).mem_nhds ⟨hyφ, ?_⟩, ε, hε, e, Subtype.ext ?_⟩
  · exact (hy.trans_lt (lt_add_of_pos_right a hε) : h y < a + ε)
  · -- The underlying point of `e 0` is `φ.symm (a + 0)`.
    change (φ.symm (a + 0) : T) = y
    rw [add_zero, ← hφy, φ.left_inv hyφ]

/-- **The slab of a one-dimensional manifold between two regular values is a manifold with
boundary.** Let `h` be continuous and `a < b`. If the subspace `S` has a chart with values in a
one-dimensional space `F` at each of its points with `a < h < b`, and `h` is a chart of `S` near
each of its points with `h = a` or `h = b`, then `S ∩ h⁻¹([a, b])` carries an atlas modelled on the
half-line whose boundary consists of the points with `h = a` or `h = b`. The atlas is topological:
no compatibility of its charts is claimed. -/
theorem exists_chartedSpace_euclideanHalfSpace_one_inter_preimage_Icc_boundary_eq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hF : Module.finrank ℝ F = 1) (hh : Continuous h)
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
    · exact exists_homeomorph_Ico_of_eq_left (S := S) hh hab (fun _ ↦ .rfl) y hy φ hyφ hφ
    · -- Reflect the values of `h`.
      refine exists_homeomorph_Ico_of_eq_left (S := S) (S' := S ∩ h ⁻¹' Icc a b) hh.neg
        (neg_lt_neg hab)
        (fun t ↦ ⟨fun ht ↦ ⟨ht.1, neg_le_neg ht.2.2, neg_le_neg ht.2.1⟩,
          fun ht ↦ ⟨ht.1, neg_le_neg_iff.1 ht.2.2, neg_le_neg_iff.1 ht.2.1⟩⟩) y
        (neg_inj.2 hy) (φ.transHomeomorph (Homeomorph.neg ℝ)) (by simpa using hyφ) fun z hz ↦ ?_
      simpa using hφ z (by simpa using hz)
  · have hyI : h y ∈ Ioo a b := by
      obtain ⟨ha, hb⟩ := not_or.1 hy
      exact ⟨y.property.2.1.lt_of_ne' ha, y.property.2.2.lt_of_ne hb⟩
    obtain ⟨φ, hyφ⟩ := hint ⟨y, y.property.1⟩ hyI
    -- Near `y` the slab is open in `S`.
    let i : ↥(S ∩ h ⁻¹' Icc a b) → S := inclusion inter_subset_left
    have hi : IsEmbedding i := .inclusion inter_subset_left
    let U : Set S := φ.source ∩ {z | h z ∈ Ioo a b}
    have hU : IsOpen U :=
      φ.open_source.inter (isOpen_Ioo.preimage (hh.comp continuous_subtypeVal))
    have hiU : i '' (i ⁻¹' U) = U := image_preimage_eq_of_subset fun z hz ↦
      ⟨⟨z, z.property, Ioo_subset_Icc_self hz.2⟩, rfl⟩
    exact ⟨i ⁻¹' U, (hU.preimage hi.continuous).mem_nhds ⟨hyφ, hyI⟩, φ '' U,
      φ.isOpen_image_of_subset_source hU inter_subset_left,
      ⟨((hi.homeomorphImage (i ⁻¹' U)).trans ((Homeomorph.setCongr hiU).trans
        (φ.homeomorphOfImageSubsetSource inter_subset_left rfl))).symm⟩⟩

end TauCeti
