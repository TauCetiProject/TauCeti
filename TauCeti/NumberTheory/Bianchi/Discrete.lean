/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.Bianchi.Basic
public import TauCeti.NumberTheory.Bianchi.Component
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Discreteness of Bianchi groups

`discreteTopology_bianchi` proves discreteness of the integral projective image for a number field
with one infinite place. `discreteTopology_bianchi_of_isTotallyComplex` specializes this to
imaginary quadratic fields. `Gamma0Component.discreteTopology_map_bianchiGLMap` gives
discreteness for every projective component group over a field with one infinite place.

When `F` has one infinite place, `NumberField.one_le_norm_of_card_infinitePlace_eq_one` shows
that every nonzero algebraic integer has norm at least one under `ι`. The resulting discrete scalar
range gives a discrete matrix range by `RingHom.discreteTopology_range_specialLinearGroup_map`,
before passing to the projective quotient.
-/

public section

open Matrix NumberField
open scoped MatrixGroups

namespace TauCeti

/-- If `F` has only one infinite place, the subgroup `bianchi F ι` of `PSL(2, ℂ)` is discrete. -/
theorem discreteTopology_bianchi {F : Type*} [Field F] [NumberField F]
    (ι : F →+* ℂ) (hF : Fintype.card (InfinitePlace F) = 1) :
    DiscreteTopology (bianchi F ι) := by
  classical
  let f : 𝓞 F →+* ℂ := ι.comp (algebraMap (𝓞 F) F)
  let m : SL(2, 𝓞 F) →* SL(2, ℂ) := SpecialLinearGroup.map f
  let q := QuotientGroup.mk' (Subgroup.center SL(2, ℂ))
  have hnorm (a : 𝓞 F) (ha : a ≠ 0) : 1 ≤ ‖f a‖ :=
    one_le_norm_of_card_infinitePlace_eq_one hF ι ha
  have hf : DiscreteTopology (Set.range f) := by
    have hset : (f.toAddMonoidHom.range : Set ℂ) = Set.range f :=
      AddMonoidHom.coe_range f.toAddMonoidHom
    rw [← hset]
    refine .of_forall_le_norm (E := f.toAddMonoidHom.range) zero_lt_one fun z hz ↦ ?_
    obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.mp z.property
    have hne : a ≠ 0 := fun h ↦
      hz (Subtype.ext (by rw [← ha, h, map_zero, AddSubgroup.coe_zero]))
    rw [AddSubgroup.coe_norm, ← ha]
    exact hnorm a hne
  have hdiscrete : DiscreteTopology m.range := f.discreteTopology_range_specialLinearGroup_map hf
  have hpre : (bianchi F ι).comap q = m.range := by
    rw [← Subgroup.liftSL_def, bianchi_def, bianchiMap_def, MonoidHom.range_comp]
    exact SpecialLinearGroup.liftSL_map_of_neg_one_mem ⟨-1, SpecialLinearGroup.map_neg_one _⟩
  let : DiscreteTopology ((bianchi F ι).comap q) := hpre ▸ hdiscrete
  exact IsOpenMap.discreteTopology_of_subgroup_comap (f := q) QuotientGroup.isOpenMap_coe

/-- If `F` is totally complex of degree two, the subgroup `bianchi F ι` of
`PSL(2, ℂ)` is discrete. -/
theorem discreteTopology_bianchi_of_isTotallyComplex {F : Type*} [Field F] [NumberField F]
    [IsTotallyComplex F] (ι : F →+* ℂ) (hF : Module.finrank ℚ F = 2) :
    DiscreteTopology (bianchi F ι) :=
  discreteTopology_bianchi ι (by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero,
      InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hF])

namespace Gamma0Component

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ)

/-- With one infinite place the projective component group is discrete, also when the
level or fractional ideal vanishes. -/
theorem discreteTopology_map_bianchiGLMap (hK : Fintype.card (InfinitePlace K) = 1)
    (𝔫 : Ideal (𝓞 K)) (𝔞 : FractionalIdeal (𝓞 K)⁰ K) :
    DiscreteTopology ((Gamma0Component 𝔫 𝔞).map (bianchiGLMap ι)) := by
  have full (𝔟 : FractionalIdeal (𝓞 K)⁰ K) (h𝔟 : 𝔟 ≠ 0) :
      DiscreteTopology ((Gamma0Component ⊤ 𝔟).map (bianchiGLMap ι)) :=
    (commensurable_map_bianchiGLMap_bianchi ι top_ne_bot h𝔟).discreteTopology_iff.mpr
      (discreteTopology_bianchi ι hK)
  by_cases h𝔞 : 𝔞 = 0
  · -- Both off-diagonal entries vanish, so the integral group suffices.
    subst 𝔞
    refine DiscreteTopology.of_subset (full 1 one_ne_zero) (Subgroup.map_mono ?_)
    intro γ hγ
    obtain ⟨ha, hd, hb, hc, hdet⟩ := mem_iff.mp hγ
    simp only [_root_.inv_zero, zero_mul, FractionalIdeal.mem_zero_iff] at hb hc
    exact mem_iff.mpr ⟨ha, hd, by simp [hb], by simp [hc], hdet⟩
  exact DiscreteTopology.of_subset (full 𝔞 h𝔞)
    (Subgroup.map_mono (Gamma0Component_mono_left 𝔞 le_top))

end Gamma0Component

end TauCeti
