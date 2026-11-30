/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.Algebra.Module.ZLattice.Dual
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Lattice covering radius

The covering radius of an additive subgroup is the supremum of the distances to it. It is
allowed to be infinite, even in finite dimension. For a full lattice it is a maximum, by
periodicity on a compact fundamental parallelepiped. A closed subgroup in a proper space
covers the ambient space by closed balls at its covering radius, provided the radius is finite.

For a Euclidean lattice, a nonzero reciprocal lattice vector gives a lower bound: the point
halfway between two consecutive integral pairing levels is separated from every lattice point.

## References

* O. Regev, *Lattices in Computer Science*, Lecture 11, *Transference Theorems*,
  Definition 2 and Claim 3.
-/

public section

open Metric
open scoped ENNReal Pointwise

namespace AddSubgroup

variable {E : Type*} [NormedAddCommGroup E]

/-- The covering radius of an additive subgroup, possibly infinite. -/
noncomputable def coveringRadius (L : AddSubgroup E) : ℝ≥0∞ :=
  ⨆ x : E, infEDist x (L : Set E)

/-- The covering radius is the supremum of the point-to-subgroup distances. -/
theorem coveringRadius_def (L : AddSubgroup E) :
    L.coveringRadius = ⨆ x : E, infEDist x (L : Set E) := (rfl)

/-- The distance to a subgroup is periodic under translation by its elements. -/
theorem infEDist_add_mem (L : AddSubgroup E) (x : E) {v : E} (hv : v ∈ L) :
    infEDist (x + v) (L : Set E) = infEDist x (L : Set E) := by
  have h : (fun y : E ↦ y + v) '' (L : Set E) = (L : Set E) := by
    ext y
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ L.add_mem hz hv,
      fun hy ↦ ⟨y - v, L.sub_mem hy hv, sub_add_cancel y v⟩⟩
  calc
    infEDist (x + v) (L : Set E) = infEDist (x + v) ((fun y ↦ y + v) '' (L : Set E)) :=
      congrArg (infEDist (x + v)) h.symm
    _ = infEDist x (L : Set E) := infEDist_image (isometry_add_right v)

/-- Every point-to-subgroup distance is at most the covering radius. -/
theorem infEDist_le_coveringRadius (L : AddSubgroup E) (x : E) :
    infEDist x (L : Set E) ≤ L.coveringRadius := by
  rw [coveringRadius_def]
  exact le_iSup (fun y : E ↦ infEDist y (L : Set E)) x

/-- The covering radius is zero in dimension zero. -/
@[simp]
theorem coveringRadius_eq_zero_of_subsingleton [Subsingleton E] (L : AddSubgroup E) :
    L.coveringRadius = 0 := by
  rw [coveringRadius_def]
  refine le_antisymm (iSup_le fun x ↦ ?_) bot_le
  have h : x ∈ L := (Subsingleton.elim (0 : E) x) ▸ L.zero_mem
  exact (infEDist_zero_of_mem (s := (L : Set E)) h).le

/-- A bound on the covering radius is equivalent to coverage by closed balls, for a closed
subgroup in a proper space. This also includes an infinite bound. -/
theorem coveringRadius_le_iff (L : AddSubgroup E) [ProperSpace E] (hL : IsClosed (L : Set E))
    {r : ℝ≥0∞} : L.coveringRadius ≤ r ↔ ∀ x : E, ∃ y ∈ L, edist x y ≤ r := by
  rw [coveringRadius_def, iSup_le_iff]
  have hne : (L : Set E).Nonempty := ⟨0, L.zero_mem⟩
  refine forall_congr' fun x ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy, hyr⟩ ↦
    (infEDist_le_edist_of_mem hy).trans hyr⟩
  obtain ⟨y, hy, hxy⟩ := hL.exists_infDist_eq_dist hne x
  exact ⟨y, hy, by rwa [edist_dist, ← hxy, infDist,
    ENNReal.ofReal_toReal (infEDist_ne_top hne)]⟩

/-- Nonzero dilation multiplies the covering radius by the scalar's absolute value.
No discreteness or spanning assumption is needed. -/
theorem coveringRadius_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (L : AddSubgroup E) {c : 𝕜} (hc : c ≠ 0) :
    (c • L).coveringRadius = (‖c‖₊ : ℝ≥0∞) * L.coveringRadius := by
  have hsurj : Function.Surjective (fun x : E ↦ c • x) := fun x ↦
    ⟨c⁻¹ • x, by simp [smul_smul, hc]⟩
  rw [coveringRadius_def, ← hsurj.iSup_comp, AddSubgroup.coe_pointwise_smul,
    coveringRadius_def, ENNReal.mul_iSup]
  exact iSup_congr fun x ↦ by
    simpa only [ENNReal.smul_def, smul_eq_mul] using (infEDist_smul₀ hc (L : Set E) x)

variable [NormedSpace ℝ E]

/-- The covering radius is attained in the closed parallelepiped of any finite real basis
contained in the subgroup; the basis need not generate the subgroup over `ℤ`. -/
theorem exists_mem_parallelepiped_infEDist_eq_coveringRadius (L : AddSubgroup E)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (hb : ∀ i, b i ∈ L) :
    ∃ x ∈ parallelepiped b, infEDist x (L : Set E) = L.coveringRadius := by
  have hne : (parallelepiped b).Nonempty := ⟨0, by simp [parallelepiped_basis_eq]⟩
  obtain ⟨x, hx, hmax⟩ := b.parallelepiped.isCompact.exists_isMaxOn
    hne (continuous_infEDist (s := (L : Set E))).continuousOn
  refine ⟨x, hx, (L.infEDist_le_coveringRadius x).antisymm ?_⟩
  rw [coveringRadius_def, iSup_le_iff]
  intro y
  have hspan : Submodule.span ℤ (Set.range b) ≤ L.toIntSubmodule :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hb)
  have hsub : -(ZSpan.floor b y : E) ∈ L := L.neg_mem (hspan (ZSpan.floor b y).property)
  rw [← L.infEDist_add_mem y hsub]
  apply hmax
  rw [← sub_eq_add_neg, ← ZSpan.fract_apply]
  exact ZSpan.fundamentalDomain_subset_parallelepiped b (ZSpan.fract_mem_fundamentalDomain b y)

/-- In finite dimension a spanning subgroup has finite covering radius, even if it is not
closed or discrete. -/
theorem coveringRadius_ne_top [FiniteDimensional ℝ E] (L : AddSubgroup E)
    (hL : Submodule.span ℝ (L : Set E) = ⊤) : L.coveringRadius ≠ ∞ := by
  classical
  let b := Module.Basis.ofSpan hL.ge
  let := FiniteDimensional.fintypeBasisIndex b
  obtain ⟨x, -, hx⟩ := L.exists_mem_parallelepiped_infEDist_eq_coveringRadius b
    (fun i ↦ Module.Basis.ofSpan_subset hL.ge ⟨i, rfl⟩)
  rw [← hx]
  exact infEDist_ne_top ⟨0, L.zero_mem⟩

end AddSubgroup

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A reciprocal vector gives a lower bound on the covering radius. For a nonzero vector the
witnessing point has pairing `1/2`, whereas every lattice point has integral pairing. At zero the
bound is zero. -/
theorem ofReal_one_div_two_mul_norm_le_coveringRadius {L : Submodule ℤ E} {u : E}
    (hu : u ∈ dual L) :
    ENNReal.ofReal (1 / (2 * ‖u‖)) ≤ L.toAddSubgroup.coveringRadius := by
  by_cases hu₀ : u = 0
  · simp [hu₀]
  let x := (1 / (2 * ‖u‖ ^ 2)) • u
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu₀
  have hx : inner ℝ u x = 1 / 2 := by
    simp only [x, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine (le_trans ?_ (L.toAddSubgroup.infEDist_le_coveringRadius x))
  refine Metric.le_infEDist.2 fun y hy ↦ ?_
  obtain ⟨n, hn'⟩ := mem_dual.1 hu y hy
  have hhalf : (1 / 2 : ℝ) ≤ |1 / 2 - (n : ℝ)| := by
    rcases le_or_gt n 0 with h | h
    · have h' : (n : ℝ) ≤ 0 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have h' : (1 : ℝ) ≤ n := by exact_mod_cast (Int.add_one_le_iff.mpr h)
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hcs := abs_real_inner_le_norm u (x - y)
  rw [inner_sub_right, hx, hn'] at hcs
  rw [edist_dist, dist_eq_norm]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (mul_pos two_pos hn)).2
  nlinarith only [hhalf.trans hcs]

open Module

/-- The lower covering transference bound: the covering radius times the first Euclidean
minimum of the reciprocal lattice is at least `1/2`. -/
theorem one_half_le_coveringRadius_mul_successiveMin_dual [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hd : 0 < finrank ℝ E) :
    1 / 2 ≤ L.toAddSubgroup.coveringRadius.toReal *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, hd⟩ := by
  let B := ConvexBody.closedUnitBall E
  have hB : (0 : E) ∈ interior (B : Set E) :=
    ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall
  have hmin := successiveMin_nonneg (dual L) B ⟨0, hd⟩
  obtain ⟨u, hu, hu₀, huB⟩ := (successiveMin_zero_le_iff (dual L) hB hd hmin).1 le_rfl
  have hnorm := (ConvexBody.mem_smul_iff_norm_le_of_coe_eq_closedBall
    ConvexBody.coe_closedUnitBall hmin).1 huB
  have hfin := L.toAddSubgroup.coveringRadius_ne_top (IsZLattice.span_top (K := ℝ) (L := L))
  have h := ENNReal.toReal_mono hfin (ofReal_one_div_two_mul_norm_le_coveringRadius hu)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  calc
    (1 / 2 : ℝ) ≤ L.toAddSubgroup.coveringRadius.toReal * ‖u‖ := by
      have h' := (div_le_iff₀ (by positivity : 0 < 2 * ‖u‖)).1 h
      nlinarith only [h']
    _ ≤ L.toAddSubgroup.coveringRadius.toReal * successiveMin (dual L) B ⟨0, hd⟩ := by gcongr

end ZLattice
