/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.LinkPair
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.Analysis.Normed.Group.Prod
import TauCeti.Analysis.Normed.Module.Normalize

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
arc with its interior vertex `0` marked, not a sphere pair; so the criterion is applied only at
the centre.
-/

public section

noncomputable section

open Set Metric Topology AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike

namespace TauCeti.LinkPairExamples

/-- The four triangles of the disk, coned from `0` on the square `1 2 3 4`. -/
def triangles : Finset (Finset (Fin 5)) := {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 1}}

/-- The four triangles of the disk, listed. -/
theorem mem_triangles {t : Finset (Fin 5)} :
    t ∈ triangles ↔ t = {0, 1, 2} ∨ t = {0, 2, 3} ∨ t = {0, 3, 4} ∨ t = {0, 4, 1} := by
  simp [triangles]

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
theorem edge_le : edge ≤ disk.toPreAbstractSimplicialComplex := by
  rw [edge, TauCeti.PreAbstractSimplicialComplex.ofGenerators_le_iff]
  intro t ht _
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_disk]
  revert t
  decide

/-- The centre is a vertex of the edge. -/
theorem singleton_zero_mem_edge : ({0} : Finset (Fin 5)) ∈ edge := mem_edge.mpr (by decide)

/-- The edge is full in the disk at the centre: the triangles through `0` are not spanned by
vertices of the edge. -/
theorem isFullAt_edge : edge.IsFullAt disk.toPreAbstractSimplicialComplex 0 := by
  rw [isFullAt_iff]
  intro τ hτ h0 hτv
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_disk] at hτ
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

/-- Adjoining the centre to a set of corners with at most one of each opposite pair gives a face of
the disk. -/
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
  simpa only [Finsupp.mem_support_iff, not_and_or, not_not, mul_eq_zero] using
    not_opposite (support_mem disk x)

private theorem link_sum (y : geometricLink disk 0) :
    y.val.val 1 + y.val.val 2 + y.val.val 3 + y.val.val 4 = 1 := by
  have h := Realization.sum_eq_one_of_support_subset disk y.val (Finset.subset_univ _)
  rw [Fin.sum_univ_five, geometricLink_apex] at h
  linarith

private theorem abs_planar (y : geometricLink disk 0) :
    |(planar y.val.val).1| + |(planar y.val.val).2| = 1 := by
  obtain ⟨h13, h24⟩ := coord_mul_eq_zero y.val
  have hn (i : Fin 5) := Realization.nonneg disk y.val i
  have hs := link_sum y
  rcases mul_eq_zero.mp h13 with h1 | h1 <;> rcases mul_eq_zero.mp h24 with h2 | h2 <;>
    simp only [planar, h1, h2, zero_sub, sub_zero, abs_neg, abs_of_nonneg (hn _)] <;> linarith

private theorem planar_ne_zero (y : geometricLink disk 0) : planar y.val.val ≠ 0 := by
  intro h
  have := abs_planar y
  simp [h] at this

private theorem continuous_planar :
    Continuous fun y : geometricLink disk 0 => planar y.val.val := by
  have hc (i : Fin 5) : Continuous fun y : geometricLink disk 0 => y.val.val i :=
    (continuous_apply i).comp ((continuous_realization_coe disk).comp continuous_subtypeVal)
  exact ((hc 1).sub (hc 3)).prodMk ((hc 2).sub (hc 4))

/-- The link of the centre, mapped to the unit sphere of `ℝ × ℝ` by normalized planar
coordinates. -/
private def toSphere : C(geometricLink disk 0, sphere (0 : ℝ × ℝ) 1) :=
  normalizeToSphere _ continuous_planar planar_ne_zero

/-- Barycentric coordinates of the link point over a sphere point. -/
private def linkCoords (z : ℝ × ℝ) : Fin 5 → ℝ :=
  (|z.1| + |z.2|)⁻¹ • ![0, max z.1 0, max z.2 0, max (-z.1) 0, max (-z.2) 0]

/-- `Prod.norm_fst_pow_add_norm_snd_pow_pos` with exponent one on the unit sphere of `ℝ × ℝ`, so
the barycentric normalization below is defined. -/
private theorem abs_add_abs_pos (z : sphere (0 : ℝ × ℝ) 1) : 0 < |z.val.1| + |z.val.2| := by
  simpa only [Real.norm_eq_abs, pow_one] using
    Prod.norm_fst_pow_add_norm_snd_pow_pos (ne_zero_of_mem_unit_sphere z) 1

private theorem support_linkCoords (z : ℝ × ℝ) :
    ¬(1 ∈ (Finsupp.equivFunOnFinite.symm (linkCoords z)).support ∧
        3 ∈ (Finsupp.equivFunOnFinite.symm (linkCoords z)).support) ∧
      ¬(2 ∈ (Finsupp.equivFunOnFinite.symm (linkCoords z)).support ∧
        4 ∈ (Finsupp.equivFunOnFinite.symm (linkCoords z)).support) ∧
      0 ∉ (Finsupp.equivFunOnFinite.symm (linkCoords z)).support := by
  refine ⟨?_, ?_, by simp [linkCoords]⟩
  · rcases le_total z.1 0 with h | h <;> simp [linkCoords, h]
  · rcases le_total z.2 0 with h | h <;> simp [linkCoords, h]

/-- The barycentric coordinates over a sphere point are a point of the disk. -/
private theorem linkCoords_mem_space (z : sphere (0 : ℝ × ℝ) 1) :
    Finsupp.equivFunOnFinite.symm (linkCoords z.val) ∈ (standardGeometricComplex disk).space := by
  set a := Finsupp.equivFunOnFinite.symm (linkCoords z.val)
  obtain ⟨h13, h24, -⟩ := support_linkCoords z.val
  have hpos := abs_add_abs_pos z
  have hsum : a.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five]
    simp only [a, Finsupp.coe_equivFunOnFinite_symm, linkCoords]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val, ← mul_add]
    rw [show (0 : ℝ) + max z.val.1 0 + max z.val.2 0 + max (-z.val.1) 0 + max (-z.val.2) 0 =
      |z.val.1| + |z.val.2| by
        rw [← max_zero_add_max_neg_zero_eq_abs_self z.val.1,
          ← max_zero_add_max_neg_zero_eq_abs_self z.val.2]; ring]
    exact inv_mul_cancel₀ hpos.ne'
  refine TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨fun i => ?_, hsum,
    disk.isRelLowerSet_faces.mem_of_le (union_zero_mem h13 h24) Finset.subset_union_left ?_⟩
  · simp only [a, Finsupp.coe_equivFunOnFinite_symm, linkCoords, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (by fin_cases i <;> simp)
  · rw [Finsupp.support_nonempty_iff]
    intro h
    simp [h] at hsum

/-- The point of the disk over a sphere point lies in the link of the centre. -/
private theorem linkCoords_mem_geometricLink (z : sphere (0 : ℝ × ℝ) 1) :
    (⟨_, linkCoords_mem_space z⟩ : Realization disk) ∈ geometricLink disk 0 := by
  obtain ⟨h13, h24, h0⟩ := support_linkCoords z.val
  exact (mem_geometricLink disk 0 _).mpr ⟨Finsupp.notMem_support_iff.mp h0,
    (mem_closedStarRealization_iff disk).mpr (union_zero_mem h13 h24)⟩

/-- The link point over a sphere point. -/
private def ofSphere (z : sphere (0 : ℝ × ℝ) 1) : geometricLink disk 0 :=
  ⟨⟨_, linkCoords_mem_space z⟩, linkCoords_mem_geometricLink z⟩

private theorem ofSphere_apply (z : sphere (0 : ℝ × ℝ) 1) (i : Fin 5) :
    (ofSphere z).val.val i = linkCoords z.val i := by
  simp only [ofSphere, Finsupp.coe_equivFunOnFinite_symm]

private theorem toSphere_apply (y : geometricLink disk 0) :
    (toSphere y : ℝ × ℝ) = NormedSpace.normalize (planar y.val.val) :=
  coe_normalizeToSphere_apply _ _ _ y

private theorem linkCoords_smul {c : ℝ} (hc : 0 < c) {p : ℝ × ℝ} (hp : |p.1| + |p.2| = 1) :
    linkCoords (c • p) = ![0, max p.1 0, max p.2 0, max (-p.1) 0, max (-p.2) 0] := by
  have hmax (x : ℝ) : max (c * x) 0 = c * max x 0 := by
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
  have habs : |c * p.1| + |c * p.2| = c := by
    rw [abs_mul, abs_mul, abs_of_pos hc, ← mul_add, hp, mul_one]
  rw [linkCoords, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, habs]
  ext i
  fin_cases i <;> simp [← mul_neg, hmax, inv_mul_cancel_left₀ hc.ne']

private theorem ofSphere_toSphere (y : geometricLink disk 0) : ofSphere (toSphere y) = y := by
  have hc0 : 0 < ‖planar y.val.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (planar_ne_zero y))
  obtain ⟨h13, h24⟩ := coord_mul_eq_zero y.val
  have hn (i : Fin 5) := Realization.nonneg disk y.val i
  refine Subtype.ext (Subtype.ext (Finsupp.ext fun i => ?_))
  rw [ofSphere_apply, toSphere_apply, NormedSpace.normalize, linkCoords_smul hc0 (abs_planar y)]
  rcases mul_eq_zero.mp h13 with h1 | h1 <;> rcases mul_eq_zero.mp h24 with h2 | h2 <;>
    fin_cases i <;> simp [planar, h1, h2, hn]

private theorem toSphere_ofSphere (z : sphere (0 : ℝ × ℝ) 1) : toSphere (ofSphere z) = z := by
  have hpos := abs_add_abs_pos z
  have hp : planar (ofSphere z).val.val = (|z.val.1| + |z.val.2|)⁻¹ • z.val := by
    simp only [planar, ofSphere_apply, linkCoords]
    ext <;> simp [← mul_sub]
  refine Subtype.ext ?_
  rw [toSphere_apply, hp, NormedSpace.normalize_smul_of_pos (inv_pos.mpr hpos),
    NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp z.property)]

/-- The link of the centre of the disk is homeomorphic to the unit circle of `ℝ × ℝ`, the
boundary of the square `[-1, 1]²`, by normalized planar coordinates. -/
def linkHomeomorph : geometricLink disk 0 ≃ₜ sphere (0 : ℝ × ℝ) 1 :=
  letI := isCompact_iff_compactSpace.mp (disk.isCompact_geometricLink_of_finite 0 (Set.toFinite _))
  toSphere.continuous.homeoOfEquivCompactToT2
    (f := ⟨toSphere, ofSphere, ofSphere_toSphere, toSphere_ofSphere⟩)

/-- The forward map of the link homeomorphism is `toSphere`, by
`Continuous.toEquiv_homeoOfEquivCompactToT2`. -/
private theorem linkHomeomorph_eq_toSphere (y : geometricLink disk 0) :
    linkHomeomorph y = toSphere y := by
  have := isCompact_iff_compactSpace.mp (disk.isCompact_geometricLink_of_finite 0 (Set.toFinite _))
  rw [← Homeomorph.coe_toEquiv, linkHomeomorph, Continuous.toEquiv_homeoOfEquivCompactToT2,
    Equiv.coe_fn_mk]

/-- The inverse of the link homeomorphism is `ofSphere`. -/
private theorem linkHomeomorph_symm_eq (z : sphere (0 : ℝ × ℝ) 1) :
    linkHomeomorph.symm z = ofSphere z := by
  rw [Homeomorph.symm_apply_eq, linkHomeomorph_eq_toSphere, toSphere_ofSphere]

/-- The link homeomorphism is the normalized planar coordinate map
`y ↦ (y₁ - y₃, y₂ - y₄) / ‖(y₁ - y₃, y₂ - y₄)‖`. -/
theorem linkHomeomorph_apply (y : geometricLink disk 0) :
    (linkHomeomorph y : ℝ × ℝ) =
      NormedSpace.normalize (y.val.val 1 - y.val.val 3, y.val.val 2 - y.val.val 4) := by
  rw [linkHomeomorph_eq_toSphere, toSphere_apply]
  rfl

/-- The inverse of the link homeomorphism: the link point with barycentric coordinates
proportional to the positive and negative parts of the two planar coordinates. -/
theorem linkHomeomorph_symm_apply (z : sphere (0 : ℝ × ℝ) 1) (i : Fin 5) :
    (linkHomeomorph.symm z).val.val i = (|z.val.1| + |z.val.2|)⁻¹ *
      ![0, max z.val.1 0, max z.val.2 0, max (-z.val.1) 0, max (-z.val.2) 0] i := by
  simp [linkHomeomorph_symm_eq, ofSphere_apply, linkCoords]

/-- The link homeomorphism carries the two link points of the edge, the corners `1` and `3`,
exactly onto the points `(±1, 0)` of the circle in the slice `ℝ × {0}`: it is a homeomorphism of
link pairs onto `(S¹, S⁰)`. -/
theorem linkHomeomorph_snd_eq_zero_iff (y : geometricLink disk 0) :
    (linkHomeomorph y : ℝ × ℝ).2 = 0 ↔ y.val.val.support ∈ edge := by
  have hc0 : ‖(y.val.val 1 - y.val.val 3, y.val.val 2 - y.val.val 4)‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (planar_ne_zero y))
  obtain ⟨-, h24⟩ := coord_mul_eq_zero y.val
  rw [edge_iff (support_nonempty disk y.val)
    (Finsupp.notMem_support_iff.mpr (geometricLink_apex disk 0 y))
    (not_opposite (support_mem disk y.val)).1, Finsupp.notMem_support_iff,
    Finsupp.notMem_support_iff]
  rw [linkHomeomorph_apply, NormedSpace.normalize, Prod.smul_snd, smul_eq_mul, mul_eq_zero,
    or_iff_right hc0]
  simp only [sub_eq_zero]
  constructor
  · intro h
    rw [h] at h24 ⊢
    exact ⟨mul_self_eq_zero.mp h24, mul_self_eq_zero.mp h24⟩
  · rintro ⟨h, h'⟩
    rw [h, h']

/-- **A straight edge through a triangulated disk is locally flat at the centre.** The part of
the edge `1 0 3` in the open star of the centre `0` is a locally flat subspace of the disk, with
model `ℝ × ℝ`: `isLocallyFlat_openStar_of_linkPair` applies to the link-pair homeomorphism
`linkHomeomorph`. -/
theorem isLocallyFlat_edge_openStar :
    IsLocallyFlat ℝ ℝ (Subtype.val : {x : Realization disk //
      x.val.support ∈ edge ∧ x ∈ disk.openStarRealization 0} → Realization disk) :=
  isLocallyFlat_openStar_of_linkPair (disk.isCompact_closedStarRealization (Set.toFinite _))
    isFullAt_edge singleton_zero_mem_edge linkHomeomorph_snd_eq_zero_iff

end TauCeti.LinkPairExamples
