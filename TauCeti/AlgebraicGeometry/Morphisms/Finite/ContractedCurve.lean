/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Topology.NoetherianSpace.ClosedPoints

/-!
# Proper morphisms that are not finite contract curves

Let `f : X ⟶ Y` be a proper morphism to a quasi-compact scheme. By Zariski's main theorem in the
form `AlgebraicGeometry.exists_isFinite_morphismRestrict_of_finite_preimage_singleton`, the
morphism `f` is finite over a neighbourhood of every point with finite fibre. Every point of a
quasi-compact scheme specializes to a closed point, so `f` is finite as soon as its fibres over the
closed points of `Y` are finite
(`Scheme.Hom.isFinite_iff_forall_isClosed_finite_preimage_singleton`).

If `f` is not finite, some fibre `X_y` over a closed point `y` is therefore infinite. It is of
finite type over the residue field `κ(y)`, so it has a point that is not closed, and hence a point
of height one. The reduced closure of that point is an integral closed curve in `X_y`
(`Scheme.Hom.exists_curve_in_fiber_of_not_isFinite`), which `f` contracts to the point `y`. This
is the geometric input of the ampleness criterion
`TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated.isAmple_mk`: a line bundle
pulled back along `f` has degree zero on such a curve.

## References

* [The Stacks Project, Lemma 37.44.1, Tag 02UP](https://stacks.math.columbia.edu/tag/02UP).
* R. Hartshorne, *Algebraic Geometry*, Chapter III, Exercise 11.2.
* The two statements are adapted from
  [QPainleve's curves in fibres of proper morphisms](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Morphisms/Finite.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [CompactSpace Y]

/-- **Finiteness is tested on the fibres over closed points.** A proper morphism to a
quasi-compact scheme is finite exactly when its fibres over the closed points are finite. -/
theorem isFinite_iff_forall_isClosed_finite_preimage_singleton :
    IsFinite f ↔ ∀ y : Y, IsClosed ({y} : Set Y) → (f ⁻¹' {y}).Finite := by
  refine ⟨fun _ y _ ↦ f.finite_preimage_singleton y, fun h ↦ ?_⟩
  -- Over a neighbourhood of each closed point the morphism is finite.
  choose V hyV hV using fun y : closedPoints Y ↦
    exists_isFinite_morphismRestrict_of_finite_preimage_singleton f y.val (h y.val y.property)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite) V ?_ hV
  -- These neighbourhoods cover `Y`, since every point specializes to a closed point.
  refine top_unique fun x _ ↦ Opens.mem_iSup.mpr ?_
  obtain ⟨y, hy, hyClosed⟩ := isClosed_closure.exists_closed_singleton
    ⟨x, subset_closure (Set.mem_singleton x)⟩
  exact ⟨⟨y, hyClosed⟩, (specializes_iff_mem_closure.mpr hy).mem_open (V _).isOpen (hyV _)⟩

attribute [local instance] specializationOrder

/-- **A proper morphism that is not finite contracts a curve.** If a proper morphism `f` to a
quasi-compact scheme is not finite, then some fibre `X_y` over a closed point `y` contains an
integral closed subscheme `C` of dimension one. -/
theorem exists_curve_in_fiber_of_not_isFinite (hf : ¬ IsFinite f) :
    ∃ y : Y, IsClosed ({y} : Set Y) ∧ ∃ (C : Scheme.{u}) (i : C ⟶ f.fiber y),
      IsClosedImmersion i ∧ IsIntegral C ∧ topologicalKrullDim C = 1 := by
  obtain ⟨y, hy, hyinf⟩ : ∃ y : Y, IsClosed ({y} : Set Y) ∧ ¬ (f ⁻¹' {y}).Finite := by
    simpa using mt f.isFinite_iff_forall_isClosed_finite_preimage_singleton.mpr hf
  let F := f.fiber y
  let : F.Over (Spec (Y.residueField y)) := f.fiberOverSpecResidueField y
  have : LocallyOfFiniteType (F ↘ Spec (Y.residueField y)) :=
    inferInstanceAs (LocallyOfFiniteType (f.fiberToSpecResidueField y))
  have : IsNoetherian F :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (f.fiberToSpecResidueField y)
  -- The fibre is infinite and Noetherian, so not all of its points are closed.
  obtain ⟨z, hz⟩ : ∃ z : F, ¬ IsClosed ({z} : Set F) := by
    by_contra! hall
    have : T1Space F := ⟨hall⟩
    have : Finite F := TopologicalSpace.NoetherianSpace.finite_of_t1Space
    exact hyinf ((f.fiberHomeo y).finite_iff.mp ‹_›)
  have hzpos : 0 < Order.height z := by
    rw [Order.height_pos]
    intro hmin
    refine hz (closure_eq_iff_isClosed.mp (Set.Subset.antisymm (fun w hw ↦ ?_) subset_closure))
    have hwz : w ≤ z := specializes_iff_mem_closure.mpr hw
    exact Set.mem_singleton_iff.mpr (le_antisymm hwz (hmin hwz))
  have hfin : Order.height z < ⊤ := by
    rw [TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField (Y.residueField y) z]
    exact ENat.natCast_lt_top _
  -- A point of height one generalizing `z`, or `z` itself, is the generic point of a curve.
  obtain ⟨w, hw⟩ : ∃ w : F, Order.height w = 1 := by
    by_cases hz₁ : Order.height z ≤ 1
    · exact ⟨z, le_antisymm hz₁ (Order.one_le_iff_pos.mpr hzpos)⟩
    · obtain ⟨w, -, hw⟩ := (Order.coe_lt_height_iff (n := 1) hfin).mp
        (by simpa using lt_of_not_ge hz₁)
      exact ⟨w, hw⟩
  let I := IdealSheafData.vanishingIdeal (X := F) ⟨closure {w}, isClosed_closure⟩
  refine ⟨y, hy, I.subscheme, I.subschemeι, inferInstance, inferInstance, ?_⟩
  rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion I.subschemeι,
    I.range_subschemeι, IdealSheafData.coe_support_vanishingIdeal,
    Closeds.coe_mk, ← TauCeti.height_eq_topologicalKrullDim_closure_singleton, hw]
  rfl

end AlgebraicGeometry.Scheme.Hom
