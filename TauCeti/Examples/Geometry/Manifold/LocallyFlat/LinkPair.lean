/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.LinkPair
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# A straight edge through a triangulated disk

The disk is the cone from the centre `0` on the square `1 2 3 4`, with the four triangles
`{0, i, i + 1}`. The edge is the path `1 0 3` through the centre. The edge is full in the disk,
and at the centre the link pair is the square with its two opposite corners `1` and `3`. The map
`y ↦ (y₁ - y₃, y₂ - y₄)`, normalized to the unit sphere of `ℝ × ℝ` (the boundary of the square
`[-1, 1]²` in the sup norm), identifies it with the standard sphere pair `(S¹, S⁰)`, the points
`(±1, 0)`. Hence the part of the edge in the open star of the centre is locally flat in the disk
with model `ℝ × ℝ` (`TauCeti.LinkPairExamples.isLocallyFlat_edge_openStar`).

The endpoints `1` and `3` of the edge lie on the boundary of the disk, where the link pair is an
arc with one end point marked, not a sphere pair; so the criterion is applied only at the centre.
-/

public section

noncomputable section

open Set Metric Topology AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike

namespace TauCeti.LinkPairExamples

/-- The four triangles of the disk, coned from `0` on the square `1 2 3 4`. -/
def triangles : Finset (Finset (Fin 5)) := {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 1}}

/-- The triangulated disk: the cone from `0` on the square `1 2 3 4`. -/
def disk : _root_.AbstractSimplicialComplex (Fin 5) :=
  TauCeti.AbstractSimplicialComplex.ofGenerators (triangles : Set (Finset (Fin 5)))
    fun v => by simpa using (by decide : ∀ v : Fin 5, ∃ t ∈ triangles, v ∈ t) v

/-- The straight edge `1 0 3` through the centre of the disk. -/
def edge : _root_.PreAbstractSimplicialComplex (Fin 5) :=
  TauCeti.PreAbstractSimplicialComplex.ofGenerators
    ((({{0, 1}, {0, 3}} : Finset (Finset (Fin 5)))) : Set (Finset (Fin 5)))

/-- The faces of the disk are the nonempty subsets of its triangles. -/
theorem mem_disk {σ : Finset (Fin 5)} : σ ∈ disk ↔ σ.Nonempty ∧ ∃ t ∈ triangles, σ ⊆ t := by
  simp [disk, TauCeti.AbstractSimplicialComplex.mem_ofGenerators]

/-- The faces of the edge are the nonempty subsets of its two segments. -/
theorem mem_edge {σ : Finset (Fin 5)} :
    σ ∈ edge ↔ σ.Nonempty ∧ ∃ t ∈ ({{0, 1}, {0, 3}} : Finset (Finset (Fin 5))), σ ⊆ t := by
  simp only [edge, TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators, Finset.mem_coe]

/-- The edge is a subcomplex of the disk. -/
theorem edge_le : edge ≤ disk.toPreAbstractSimplicialComplex := fun σ hσ => by
  change σ ∈ edge at hσ
  rw [mem_edge] at hσ
  change σ ∈ disk
  rw [mem_disk]
  revert hσ
  revert σ
  decide

/-- The centre is a vertex of the edge. -/
theorem singleton_zero_mem_edge : ({0} : Finset (Fin 5)) ∈ edge := mem_edge.mpr (by decide)

/-- The edge is full in the disk at the centre: the triangles through `0` are not spanned by
vertices of the edge. -/
theorem isFullAt_edge : edge.IsFullAt disk.toPreAbstractSimplicialComplex 0 := by
  rw [isFullAt_iff]
  intro τ (hτ : τ ∈ disk) h0 hτv
  rw [mem_disk] at hτ
  simp only [mem_edge] at hτv ⊢
  revert hτ h0 hτv
  revert τ
  decide

/-- Faces of the disk contain at most one of each pair of opposite corners. -/
private theorem not_opposite {σ : Finset (Fin 5)} (hσ : σ ∈ disk) :
    ¬(1 ∈ σ ∧ 3 ∈ σ) ∧ ¬(2 ∈ σ ∧ 4 ∈ σ) := by
  rw [mem_disk] at hσ
  revert hσ
  revert σ
  decide

/-- A set of corners with at most one of each opposite pair spans a triangle with the centre. -/
private theorem union_zero_mem {σ : Finset (Fin 5)} (h13 : ¬(1 ∈ σ ∧ 3 ∈ σ))
    (h24 : ¬(2 ∈ σ ∧ 4 ∈ σ)) : σ ∪ {0} ∈ disk := by
  rw [mem_disk]
  revert h13 h24
  revert σ
  decide

private theorem edge_iff {σ : Finset (Fin 5)} (hne : σ.Nonempty) (h0 : 0 ∉ σ)
    (h13 : ¬(1 ∈ σ ∧ 3 ∈ σ)) : σ ∈ edge ↔ 2 ∉ σ ∧ 4 ∉ σ := by
  rw [mem_edge]
  revert hne h0 h13
  revert σ
  decide

/-! ### Coordinates on the link of the centre -/

/-- The planar coordinates of a link point. -/
private def planar (a : Fin 5 →₀ ℝ) : ℝ × ℝ := (a 1 - a 3, a 2 - a 4)

private theorem coord_mul_eq_zero (x : Realization disk) :
    x.val 1 * x.val 3 = 0 ∧ x.val 2 * x.val 4 = 0 := by
  have h := not_opposite (support_mem disk x)
  simp only [Finsupp.mem_support_iff, not_and_or, not_not] at h
  constructor
  · rcases h.1 with h | h <;> simp [h]
  · rcases h.2 with h | h <;> simp [h]

private theorem abs_sub_eq_add {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p * q = 0) :
    |p - q| = p + q := by
  rcases mul_eq_zero.mp h with h | h <;> simp [h, abs_of_nonneg, hp, hq]

private theorem max_sub_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p * q = 0) :
    max (p - q) 0 = p ∧ max (-(p - q)) 0 = q := by
  rcases mul_eq_zero.mp h with h | h <;> simp [h, hp, hq]

private theorem link_sum (y : geometricLink disk 0) :
    y.val.val 1 + y.val.val 2 + y.val.val 3 + y.val.val 4 = 1 := by
  have h := Realization.sum_eq_one_of_support_subset disk y.val (Finset.subset_univ _)
  rw [Fin.sum_univ_five, geometricLink_apex] at h
  linarith

private theorem abs_planar (y : geometricLink disk 0) :
    |(planar y.val.val).1| + |(planar y.val.val).2| = 1 := by
  obtain ⟨h13, h24⟩ := coord_mul_eq_zero y.val
  simp only [planar, abs_sub_eq_add (Realization.nonneg disk _ _) (Realization.nonneg disk _ _) h13,
    abs_sub_eq_add (Realization.nonneg disk _ _) (Realization.nonneg disk _ _) h24]
  linarith [link_sum y]

private theorem planar_ne_zero (y : geometricLink disk 0) : planar y.val.val ≠ 0 := by
  intro h
  have := abs_planar y
  simp [h] at this

/-- The link of the centre, mapped to the unit sphere of `ℝ × ℝ` by normalized planar
coordinates. -/
private def toSphere (y : geometricLink disk 0) : sphere (0 : ℝ × ℝ) 1 :=
  ⟨‖planar y.val.val‖⁻¹ • planar y.val.val, by
    simpa using norm_smul_inv_norm (𝕜 := ℝ) (planar_ne_zero y)⟩

/-- Barycentric coordinates of the link point over a sphere point. -/
private def linkCoords (z : ℝ × ℝ) : Fin 5 → ℝ :=
  (|z.1| + |z.2|)⁻¹ • ![0, max z.1 0, max z.2 0, max (-z.1) 0, max (-z.2) 0]

private theorem abs_add_pos (z : sphere (0 : ℝ × ℝ) 1) : 0 < |z.val.1| + |z.val.2| := by
  have hz : (z : ℝ × ℝ) ≠ 0 := ne_zero_of_mem_unit_sphere z
  by_contra h
  apply hz
  have h1 := abs_nonneg z.val.1
  have h2 := abs_nonneg z.val.2
  exact Prod.ext (abs_eq_zero.mp (by linarith)) (abs_eq_zero.mp (by linarith))

private theorem max_eq_zero_or (r : ℝ) : max r 0 = 0 ∨ max (-r) 0 = 0 := by
  rcases le_total r 0 with h | h
  · exact Or.inl (max_eq_right h)
  · exact Or.inr (max_eq_right (neg_nonpos.mpr h))

private theorem support_linkCoords (z : ℝ × ℝ) :
    ¬(1 ∈ (Finsupp.equivFunOnFinite.symm (linkCoords z)).support ∧
        3 ∈ (Finsupp.equivFunOnFinite.symm (linkCoords z)).support) ∧
      ¬(2 ∈ (Finsupp.equivFunOnFinite.symm (linkCoords z)).support ∧
        4 ∈ (Finsupp.equivFunOnFinite.symm (linkCoords z)).support) ∧
      0 ∉ (Finsupp.equivFunOnFinite.symm (linkCoords z)).support := by
  refine ⟨?_, ?_, by simp [linkCoords]⟩
  · rcases max_eq_zero_or z.1 with h | h <;> simp [linkCoords, h]
  · rcases max_eq_zero_or z.2 with h | h <;> simp [linkCoords, h]

/-- The link point over a sphere point. -/
private def ofSphere (z : sphere (0 : ℝ × ℝ) 1) : geometricLink disk 0 := by
  let a := Finsupp.equivFunOnFinite.symm (linkCoords z.val)
  obtain ⟨h13, h24, -⟩ := support_linkCoords z.val
  have hpos := abs_add_pos z
  have hface := union_zero_mem h13 h24
  have hsum : a.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five]
    simp only [a, Finsupp.coe_equivFunOnFinite_symm, linkCoords]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val, ← mul_add]
    rw [show (0 : ℝ) + max z.val.1 0 + max z.val.2 0 + max (-z.val.1) 0 + max (-z.val.2) 0 =
      |z.val.1| + |z.val.2| by
        rw [← max_zero_add_max_neg_zero_eq_abs_self z.val.1,
          ← max_zero_add_max_neg_zero_eq_abs_self z.val.2]; ring]
    exact inv_mul_cancel₀ hpos.ne'
  have hmem : a ∈ (standardGeometricComplex disk).space := by
    refine TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨fun i => ?_, hsum,
      disk.isRelLowerSet_faces.mem_of_le hface Finset.subset_union_left ?_⟩
    · simp only [a, Finsupp.coe_equivFunOnFinite_symm, linkCoords, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hpos.le) (by fin_cases i <;> simp)
    · rw [Finsupp.support_nonempty_iff]
      intro h
      simp [h] at hsum
  refine ⟨⟨a, hmem⟩, (mem_geometricLink disk 0 _).mpr ⟨?_, ?_⟩⟩
  · simp [a, linkCoords]
  · exact (mem_closedStarRealization_iff disk).mpr hface

private theorem ofSphere_apply (z : sphere (0 : ℝ × ℝ) 1) (i : Fin 5) :
    (ofSphere z).val.val i = linkCoords z.val i := rfl

private theorem toSphere_apply (y : geometricLink disk 0) :
    (toSphere y : ℝ × ℝ) = ‖planar y.val.val‖⁻¹ • planar y.val.val := rfl

private theorem linkCoords_smul {c : ℝ} (hc : 0 < c) {p : ℝ × ℝ} (hp : |p.1| + |p.2| = 1) :
    linkCoords (c • p) = ![0, max p.1 0, max p.2 0, max (-p.1) 0, max (-p.2) 0] := by
  have hmax (x : ℝ) : max (c * x) 0 = c * max x 0 := by
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
  have habs : |c * p.1| + |c * p.2| = c := by
    rw [abs_mul, abs_mul, abs_of_pos hc, ← mul_add, hp, mul_one]
  rw [linkCoords, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, habs, ← mul_neg,
    ← mul_neg, hmax, hmax, hmax, hmax]
  ext i
  fin_cases i <;> simp [inv_mul_cancel_left₀ hc.ne']

private theorem ofSphere_toSphere (y : geometricLink disk 0) : ofSphere (toSphere y) = y := by
  have hc0 : 0 < ‖planar y.val.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (planar_ne_zero y))
  obtain ⟨h13, h24⟩ := coord_mul_eq_zero y.val
  have hn (i : Fin 5) := Realization.nonneg disk y.val i
  obtain ⟨h1, h3⟩ := max_sub_eq (hn 1) (hn 3) h13
  obtain ⟨h2, h4⟩ := max_sub_eq (hn 2) (hn 4) h24
  refine Subtype.ext (Subtype.ext (Finsupp.ext fun i => ?_))
  rw [ofSphere_apply, toSphere_apply, linkCoords_smul hc0 (abs_planar y)]
  fin_cases i
  · simp
  · simpa [planar] using h1
  · simpa [planar] using h2
  · simpa [planar] using h3
  · simpa [planar] using h4

private theorem toSphere_ofSphere (z : sphere (0 : ℝ × ℝ) 1) : toSphere (ofSphere z) = z := by
  have hpos := abs_add_pos z
  have hp : planar (ofSphere z).val.val = (|z.val.1| + |z.val.2|)⁻¹ • z.val := by
    simp only [planar, ofSphere_apply, linkCoords]
    ext <;> simp [← mul_sub]
  refine Subtype.ext ?_
  rw [toSphere_apply, hp, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos,
    mem_sphere_zero_iff_norm.mp z.property, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul]

private theorem continuous_toSphere : Continuous toSphere := by
  have hc (i : Fin 5) : Continuous fun y : geometricLink disk 0 => y.val.val i :=
    (continuous_apply i).comp ((continuous_realization_coe disk).comp continuous_subtypeVal)
  have hp : Continuous fun y : geometricLink disk 0 => planar y.val.val :=
    ((hc 1).sub (hc 3)).prodMk ((hc 2).sub (hc 4))
  exact ((hp.norm.inv₀ fun y => norm_ne_zero_iff.mpr (planar_ne_zero y)).smul hp).subtype_mk _

/-- The link of the centre of the disk is homeomorphic to the unit circle of `ℝ × ℝ`, the
boundary of the square `[-1, 1]²`, by normalized planar coordinates. -/
def linkHomeomorph : geometricLink disk 0 ≃ₜ sphere (0 : ℝ × ℝ) 1 :=
  letI := isCompact_iff_compactSpace.mp (disk.isCompact_geometricLink_of_finite 0 (Set.toFinite _))
  continuous_toSphere.homeoOfEquivCompactToT2
    (f := ⟨toSphere, ofSphere, ofSphere_toSphere, toSphere_ofSphere⟩)

/-- The link homeomorphism carries the two link points of the edge, the corners `1` and `3`,
exactly onto the slice `ℝ × {0}`: it is a homeomorphism of link pairs onto `(S¹, S⁰)`. -/
theorem linkHomeomorph_snd_eq_zero_iff (y : geometricLink disk 0) :
    (linkHomeomorph y : ℝ × ℝ).2 = 0 ↔ y.val.val.support ∈ edge := by
  have hc0 : ‖planar y.val.val‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (planar_ne_zero y))
  obtain ⟨-, h24⟩ := coord_mul_eq_zero y.val
  rw [edge_iff (support_nonempty disk y.val)
    (Finsupp.notMem_support_iff.mpr (geometricLink_apex disk 0 y))
    (not_opposite (support_mem disk y.val)).1, Finsupp.notMem_support_iff,
    Finsupp.notMem_support_iff]
  change (‖planar y.val.val‖⁻¹ • planar y.val.val).2 = 0 ↔ _
  rw [Prod.smul_snd, smul_eq_mul, mul_eq_zero, or_iff_right hc0]
  simp only [planar, sub_eq_zero]
  constructor
  · intro h
    rw [h] at h24 ⊢
    exact ⟨mul_self_eq_zero.mp h24, mul_self_eq_zero.mp h24⟩
  · rintro ⟨h, h'⟩
    rw [h, h']

/-- **A straight edge through a triangulated disk is locally flat at the centre.** The part of
the edge `1 0 3` in the open star of the centre `0` is a locally flat subspace of the disk, with
model `ℝ × ℝ`. The slice chart is the open-star ball model of the link-pair homeomorphism
`linkHomeomorph`. -/
theorem isLocallyFlat_edge_openStar :
    IsLocallyFlat ℝ ℝ (Subtype.val : {x : Realization disk //
      x.val.support ∈ edge ∧ x ∈ disk.openStarRealization 0} → Realization disk) := by
  have hK : IsCompact (closedStarRealization disk {0}) :=
    disk.isCompact_closedStarRealization (Set.toFinite _)
  have hφ := isSliceChart_iff.mp (isSliceChart_openStarBallChart hK isFullAt_edge
    singleton_zero_mem_edge linkHomeomorph_snd_eq_zero_iff)
  rw [isLocallyFlat_iff]
  refine ⟨IsEmbedding.subtypeVal, fun x => ⟨openStarBallChart hK linkHomeomorph,
    by simpa using x.property.2, fun y hy => ?_⟩⟩
  rw [openStarBallChart_source] at hy
  rw [Subtype.range_coe_subtype, mem_ofPred_eq, and_iff_left hy]
  simpa using hφ y (by simpa using hy)

end TauCeti.LinkPairExamples
