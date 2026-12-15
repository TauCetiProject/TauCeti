/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Extension

/-!
# Open charts of relative effective Cartier divisors

In a separated scheme over a base, extension by `map` and restriction by `comap`
give inverse operations between finite relative effective Cartier divisors on an open
chart and those supported in it. They preserve the rank of the divisor over the base.

## Main results

* `TauCeti.AlgebraicGeometry.finiteRelativeEffectiveCartierOpenChartEquiv`
  gives the chart equivalence for divisors with a prescribed rank function.

## References

* The Stacks Project, *Hilbert scheme of points*, Tag 0B9A.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {S X Y : Scheme.{u}}

section Extension

variable (D : X.IdealSheafData) (j : X ⟶ Y) [IsOpenImmersion j] (g : Y ⟶ S)

/-- An effective Cartier divisor with closed image remains Cartier after extension
through an open immersion. -/
lemma IsEffectiveCartier.map_of_isClosedImmersion_comp
    [IsClosedImmersion (D.subschemeι ≫ j)] (hD : D.IsEffectiveCartier) :
    (D.map j).IsEffectiveCartier := by
  apply isEffectiveCartier_of_forall_exists_isOpenImmersion
  intro y
  by_cases hy : y ∈ Set.range j
  · refine ⟨X, j, inferInstance, hy, ?_⟩
    rw [D.comap_map_of_isClosedImmersion_comp j]
    exact hD
  · let U : Y.Opens := (D.map j).support.compl
    have hU : y ∈ U := fun hs ↦ hy (D.support_map_subset_range_of_isClosedImmersion_comp j hs)
    refine ⟨U.toScheme, U.ι, inferInstance, ⟨⟨y, hU⟩, rfl⟩, ?_⟩
    have htop : (D.map j).comap U.ι = ⊤ := (comap_eq_top_iff _ _).mpr
      (eq_top_iff.mpr fun z _ ↦ z.property)
    rw [htop]
    exact isEffectiveCartier_top _

/-- A relative effective Cartier divisor with closed image extends through an open immersion
as a relative effective Cartier divisor. -/
lemma IsRelativeEffectiveCartier.map_of_isClosedImmersion_comp
    [IsClosedImmersion (D.subschemeι ≫ j)] (hD : D.IsRelativeEffectiveCartier (j ≫ g)) :
    (D.map j).IsRelativeEffectiveCartier g :=
  letI := hD.flat
  (isRelativeEffectiveCartier_iff _ _).mpr
    ⟨IsEffectiveCartier.map_of_isClosedImmersion_comp D j hD.isEffectiveCartier,
      D.flat_map_subschemeι_comp_of_isClosedImmersion_comp j g⟩

end Extension

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {S X : Scheme.{u}}

/-- If `Y` is separated over `S`, finite relative effective Cartier divisors of rank function
`r` on an open chart correspond to those on `Y` whose support lies in the chart. -/
noncomputable def finiteRelativeEffectiveCartierOpenChartEquiv
    {Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (g : Y ⟶ S) [IsSeparated g] (r : S → ℕ) :
    {I : X.IdealSheafData // I.IsRelativeEffectiveCartier (j ≫ g) ∧
      IsFinite (I.subschemeι ≫ j ≫ g) ∧ (I.subschemeι ≫ j ≫ g).finrank = r} ≃
    {J : Y.IdealSheafData // J.IsRelativeEffectiveCartier g ∧
      IsFinite (J.subschemeι ≫ g) ∧ (J.subschemeι ≫ g).finrank = r ∧
      (J.support : Set Y) ⊆ Set.range j} where
  toFun I :=
    letI := I.property.2.1
    letI := I.val.isClosedImmersion_subschemeι_comp_of_universallyClosed j g
    letI := I.property.1.flat
    ⟨I.val.map j, Scheme.IdealSheafData.IsRelativeEffectiveCartier.map_of_isClosedImmersion_comp
      I.val j g I.property.1, I.val.isFinite_map_subschemeι_comp_of_isClosedImmersion_comp j g,
      (I.val.finrank_map_subschemeι_comp_of_isClosedImmersion_comp j g).trans I.property.2.2,
      I.val.support_map_subset_range_of_isClosedImmersion_comp j⟩
  invFun J := by
    have := J.property.2.1
    have := J.property.1.flat
    exact ⟨J.val.comap j, J.property.1.comap_of_flat j,
      J.val.isFinite_comap_subschemeι_comp_of_support_subset_range j J.property.2.2.2 g,
      (J.val.finrank_comap_subschemeι_comp_of_support_subset_range j g
        J.property.2.2.2).trans J.property.2.2.1⟩
  left_inv I := by
    have := I.property.2.1
    have := I.val.isClosedImmersion_subschemeι_comp_of_universallyClosed j g
    exact Subtype.ext (I.val.comap_map_of_isClosedImmersion_comp j)
  right_inv J := by
    apply Subtype.ext
    -- The subtype projections are the underlying restriction and image operations.
    change (J.val.comap j).map j = J.val
    exact J.val.map_comap_of_support_subset_range j J.property.2.2.2

/-- The forward chart equivalence extends the divisor to the ambient scheme. -/
@[simp]
lemma finiteRelativeEffectiveCartierOpenChartEquiv_apply
    {Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (g : Y ⟶ S) [IsSeparated g] (r : S → ℕ)
    (I : {I : X.IdealSheafData // I.IsRelativeEffectiveCartier (j ≫ g) ∧
      IsFinite (I.subschemeι ≫ j ≫ g) ∧ (I.subschemeι ≫ j ≫ g).finrank = r}) :
    (finiteRelativeEffectiveCartierOpenChartEquiv j g r I).val = I.val.map j :=
  (rfl)

/-- The inverse chart equivalence restricts the divisor to the chart. -/
@[simp]
lemma finiteRelativeEffectiveCartierOpenChartEquiv_symm_apply
    {Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (g : Y ⟶ S) [IsSeparated g] (r : S → ℕ)
    (J : {J : Y.IdealSheafData // J.IsRelativeEffectiveCartier g ∧
      IsFinite (J.subschemeι ≫ g) ∧ (J.subschemeι ≫ g).finrank = r ∧
      (J.support : Set Y) ⊆ Set.range j}) :
    ((finiteRelativeEffectiveCartierOpenChartEquiv j g r).symm J).val = J.val.comap j :=
  (rfl)

end TauCeti.AlgebraicGeometry
