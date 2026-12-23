/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.EulerCharacteristic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Analysis.Complex.Fuchsian.MinimalArea
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.SignDet
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree

/-!
# Indices of discrete overgroups of a closed hyperbolic surface group

For a discrete torsion-free cocompact subgroup `Γ ≤ PSL(2, ℝ)`, the compactified quotient has
topological genus `g` and hyperbolic area `4π (g - 1)`. A discrete overgroup has finite index,
and Siegel's lower bound `π / 21` for its covolume bounds the index by `84 (g - 1)`.

For a discrete subgroup `Λ ≤ PGL(2, ℝ)` containing the image of `Γ`, its positive part
`Λ ∩ range(toPGL)` pulls back to a discrete subgroup of `PSL(2, ℝ)`. The positive part has index
at most two in `Λ`, giving the bound `168 (g - 1)` for the full index. A proper overgroup has
index at least two. Neither the overgroup nor its positive part needs to be torsion free or to
normalize `Γ`.

The compact coarse quotient and compactified quotient are biholomorphic: the cocompact group has
no cusps (`Subgroup.CompactifiedQuotient.ofQuotientBiholomorph`). Thus `g` is the genus of the
original closed quotient. Cofiniteness and finite index are derived before applying the
index-multiplicativity formula for covolume.

The standalone natural-number upper bounds also hold for nondiscrete overgroups:
`Subgroup.relIndex` is zero for an infinite index, and a finite-index overgroup of a discrete
subgroup is discrete. The finite-index theorem and final two-sided bound require a discrete
overgroup.

## References

The geometric index/area and positive-subgroup arguments are also formulated in
`fuchsian_subgroup_fundamentalDomain_index_area` and `fullMobiusPositiveSubgroup_index_two` in
[shuxuezhuyi/lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology),
revision `32410dd4a6d25ba4f63e21e4a71680a7dfb45d85`, respectively
`LowDimensionalTopology/Geometry/Fuchsian/TriangleGroup/TriangleSupergroups.lean` and
`LowDimensionalTopology/Geometry/Mobius/Full/FullIsometryGroups.lean` (Apache 2.0).
Here the proofs use the native projective groups and covolume APIs.
-/

public section

open MeasureTheory MulAction UpperHalfPlane TauCeti
open Matrix.ProjectiveSpecialLinearGroup
open scoped MatrixGroups Real

namespace Subgroup

variable (Γ : Subgroup PSL(2, ℝ))

/-- A discrete overgroup of a cofinite Fuchsian group, embedded in `PGL(2, ℝ)`, contains its
image with finite index. -/
theorem IsCofinite.isFiniteRelIndex_map_toPGL {Γ : Subgroup PSL(2, ℝ)} (hΓ : Γ.IsCofinite)
    (Λ : Subgroup PGL(2, ℝ)) [DiscreteTopology Λ] (h : Γ.map toPGL ≤ Λ) :
    (Γ.map toPGL).IsFiniteRelIndex Λ := by
  let f := toPGL (n := Fin 2) (R := ℝ)
  let Δ := Λ.comap f
  have : DiscreteTopology Δ :=
    DiscreteTopology.preimage_of_continuous_injective (Λ : Set PGL(2, ℝ))
      continuous_toPGL toPGL_injective
  have hΓΔ : Γ ≤ Δ := (map_le_iff_le_comap).mp h
  have hfin : Γ.IsFiniteRelIndex Δ := isFiniteRelIndex_iff_finiteIndex.mpr
    ((isCofinite_iff_isCofinite_and_finiteIndex hΓΔ).mp hΓ).2
  have hpos : (Γ.map f).IsFiniteRelIndex (Λ ⊓ f.range) := by
    rw [inf_comm, ← map_comap_eq]
    exact hfin.map f
  exact hpos.trans (IsFiniteRelIndex.inf inferInstance inferInstance)

variable [DiscreteTopology Γ] [CompactSpace (orbitRel.Quotient Γ ℍ)]

/-- The natural relative index of a freely acting cocompact Fuchsian group in an overgroup is at
most `84 (g - 1)`, where `g` is the topological genus of the compactified surface quotient.
An infinite index has natural relative index zero. -/
theorem relIndex_le_eightyFour_mul_genus_sub_one [IsCancelSMul Γ ℍ]
    {Δ : Subgroup PSL(2, ℝ)} (h : Γ ≤ Δ) :
    Γ.relIndex Δ ≤ 84 * (RiemannSurface.genus Γ.CompactifiedQuotient - 1) := by
  by_cases hfin : Γ.IsFiniteRelIndex Δ
  swap
  · have hz : Γ.relIndex Δ = 0 := by
      simpa only [isFiniteRelIndex_iff_relIndex_ne_zero, not_not] using hfin
    rw [hz]
    exact Nat.zero_le _
  have : DiscreteTopology Δ := (discreteTopology_iff_of_isFiniteRelIndex h).mp inferInstance
  have harea := Γ.covolume_eq_four_pi_mul_genus_sub_one
  have harea_pos : 0 < 4 * π * ((RiemannSurface.genus Γ.CompactifiedQuotient : ℝ) - 1) := by
    simpa only [harea, ENNReal.ofReal_pos] using Γ.covolume_pos
  have hgenus : 1 ≤ RiemannSurface.genus Γ.CompactifiedQuotient := by
    have : (1 : ℝ) < RiemannSurface.genus Γ.CompactifiedQuotient :=
      sub_pos.mp (pos_of_mul_pos_right harea_pos (by positivity))
    exact_mod_cast this.le
  have hbound : ENNReal.ofReal ((Γ.relIndex Δ : ℝ) * (π / 21)) ≤ covolume Γ ℍ := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      covolume_eq_index_mul_covolume (α := ℍ) h]
    exact mul_le_mul_right pi_div_twentyOne_le_covolume _
  rw [harea, ENNReal.ofReal_le_ofReal_iff harea_pos.le] at hbound
  have hreal : (Γ.relIndex Δ : ℝ) ≤
      84 * ((RiemannSurface.genus Γ.CompactifiedQuotient : ℝ) - 1) := by
    apply (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < π / 21)).mp
    nlinarith
  exact_mod_cast (show (Γ.relIndex Δ : ℝ) ≤
    (84 : ℝ) * ((RiemannSurface.genus Γ.CompactifiedQuotient - 1 : ℕ) : ℝ) by
      simpa only [Nat.cast_sub hgenus, Nat.cast_one] using hreal)

variable [IsCancelSMul Γ ℍ]

/-- The image of a discrete freely acting cocompact Fuchsian group has natural relative index at
most `84 (g - 1)` in the positive part of any projective overgroup.
An infinite index has natural relative index zero. -/
theorem relIndex_map_toPGL_inf_range_le_eightyFour_mul_genus_sub_one
    (Λ : Subgroup PGL(2, ℝ)) (h : Γ.map toPGL ≤ Λ) :
    (Γ.map toPGL).relIndex (Λ ⊓ (toPGL (n := Fin 2) (R := ℝ)).range) ≤
      84 * (RiemannSurface.genus Γ.CompactifiedQuotient - 1) := by
  rw [inf_comm, ← map_comap_eq, relIndex_map_map_of_injective _ _ toPGL_injective]
  exact Γ.relIndex_le_eightyFour_mul_genus_sub_one ((map_le_iff_le_comap).mp h)

/-- The image of a discrete freely acting cocompact Fuchsian group has natural relative index at
most `168 (g - 1)` in any projective overgroup.
An infinite index has natural relative index zero. -/
theorem relIndex_map_toPGL_le_oneHundredSixtyEight_mul_genus_sub_one
    (Λ : Subgroup PGL(2, ℝ)) (h : Γ.map toPGL ≤ Λ) :
    (Γ.map toPGL).relIndex Λ ≤ 168 * (RiemannSurface.genus Γ.CompactifiedQuotient - 1) := by
  have hpos : Γ.map toPGL ≤ Λ ⊓ (toPGL (n := Fin 2) (R := ℝ)).range :=
    le_inf h (map_le_range _ _)
  rw [← relIndex_mul_relIndex _ _ _ hpos inf_le_left]
  calc
    _ ≤ (84 * (RiemannSurface.genus Γ.CompactifiedQuotient - 1)) * 2 :=
      Nat.mul_le_mul (Γ.relIndex_map_toPGL_inf_range_le_eightyFour_mul_genus_sub_one Λ h)
        Λ.inf_range_toPGL_relIndex_le_two
    _ = _ := by omega

omit [IsCancelSMul Γ ℍ] in
/-- The image of a discrete torsion-free cocompact Fuchsian group has finite relative index
between `2` and `168 (g - 1)` in any proper discrete projective overgroup. -/
theorem isFiniteRelIndex_map_toPGL_and_relIndex_bounds
    [IsMulTorsionFree Γ] (Λ : Subgroup PGL(2, ℝ)) [DiscreteTopology Λ] (h : Γ.map toPGL < Λ) :
    (Γ.map toPGL).IsFiniteRelIndex Λ ∧ 2 ≤ (Γ.map toPGL).relIndex Λ ∧
      (Γ.map toPGL).relIndex Λ ≤ 168 * (RiemannSurface.genus Γ.CompactifiedQuotient - 1) := by
  have : IsCancelSMul Γ ℍ :=
    ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  have : (Γ.map toPGL).IsFiniteRelIndex Λ :=
    (isCofinite_of_compactSpace (Γ := Γ)).isFiniteRelIndex_map_toPGL Λ h.le
  refine ⟨this, ?_, Γ.relIndex_map_toPGL_le_oneHundredSixtyEight_mul_genus_sub_one Λ h.le⟩
  have hpos := relIndex_pos (H := Γ.map toPGL) (K := Λ)
  have hne : (Γ.map toPGL).relIndex Λ ≠ 1 := fun he ↦ h.not_ge (relIndex_eq_one.mp he)
  omega

end Subgroup
