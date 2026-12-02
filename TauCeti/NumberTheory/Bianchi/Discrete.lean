/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.NumberTheory.Bianchi.Basic
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Discreteness of Bianchi groups

`isDiscrete_bianchi` proves discreteness of the integral projective image for a number field
with one infinite place, in particular an imaginary quadratic field.
`InfinitePlace.one_le_of_lt_one` gives a lower bound for the norm of every nonzero algebraic
integer. The resulting discrete scalar range gives a discrete matrix range by
`RingHom.discreteTopology_range_specialLinearGroup_map`, before passing to the projective quotient.
-/

public section

open Matrix NumberField
open scoped MatrixGroups

namespace TauCeti

/-- If `F` has only one infinite place, the subgroup `bianchi F ι` of `PSL(2, ℂ)` is discrete. -/
theorem isDiscrete_bianchi {F : Type*} [Field F] [NumberField F]
    (ι : F →+* ℂ) (hF : Fintype.card (InfinitePlace F) = 1) :
    IsDiscrete (bianchi F ι : Set PSL(2, ℂ)) := by
  classical
  have hplace : ∀ w : InfinitePlace F, w = InfinitePlace.mk ι :=
    let h := Fintype.card_le_one_iff_subsingleton.mp hF.le
    fun w ↦ h.elim w _
  let f : 𝓞 F →+* ℂ := ι.comp (algebraMap (𝓞 F) F)
  let m : SL(2, 𝓞 F) →* SL(2, ℂ) := SpecialLinearGroup.map f
  let q := QuotientGroup.mk' (Subgroup.center SL(2, ℂ))
  have hnorm (a : 𝓞 F) (ha : ‖f a‖ < 1) : a = 0 := by
    by_contra hne
    have h : 1 ≤ InfinitePlace.mk ι (a : F) :=
      InfinitePlace.one_le_of_lt_one hne (fun w hw ↦ (hw (hplace w)).elim)
    exact ha.not_ge (by simpa only [InfinitePlace.apply, RingOfIntegers.coe_eq_algebraMap,
      f, RingHom.comp_apply] using h)
  have hf : DiscreteTopology (Set.range f) := by
    have hrange : DiscreteTopology f.toAddMonoidHom.range := by
      rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
      refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
      obtain ⟨a, ha⟩ := z.property
      have hza : f a = (z : ℂ) := ha
      have hdist : dist (z : ℂ) 0 < 1 := hz
      have hsmall : ‖f a‖ < 1 := by
        simpa only [← hza, dist_zero_right] using hdist
      have hzero : f a = 0 := (congrArg f (hnorm a hsmall)).trans (map_zero f)
      exact Subtype.ext (hza.symm.trans hzero)
    exact hrange
  have hdiscrete : DiscreteTopology m.range := f.discreteTopology_range_specialLinearGroup_map hf
  have hpre : (bianchi F ι).comap q = m.range := by
    rw [bianchi_def, bianchiMap_def, MonoidHom.range_comp,
      QuotientGroup.comap_map_mk', sup_eq_right]
    intro c hc
    rcases SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hc with rfl | rfl
    · exact m.range.one_mem
    · exact ⟨-1, SpecialLinearGroup.map_neg_one _⟩
  let : DiscreteTopology ((bianchi F ι).comap q) := hpre ▸ hdiscrete
  exact isDiscrete_iff_discreteTopology.mpr
    (IsOpenMap.discreteTopology_of_subgroup_comap (f := q) QuotientGroup.isOpenMap_coe)

end TauCeti
