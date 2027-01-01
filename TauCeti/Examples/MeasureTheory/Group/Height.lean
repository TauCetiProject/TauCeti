/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.MeasureTheory.Group.Height
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Heights with an integrable negative power on noncompact groups

* On a finite-dimensional real vector space `E`, written multiplicatively, `1 + ‖x‖` is a height
  with an integrable negative power for every Haar measure. So the condition holds on groups which
  are not compact.
* On a locally compact group of units of a finite-dimensional real normed algebra, for instance a
  closed subgroup of `GL_n(ℝ)`, `1 + ‖x‖ + ‖x⁻¹‖` has an integrable negative power for
  every left Haar measure.
* The height of the trivial homomorphism on a group of infinite volume has no integrable negative
  power, so `TauCeti.GroupHeight.hasIntegrableInvPow_ofMonoidHom` needs a homomorphism inducing the
  topology.
-/

public section

open MeasureTheory Measure Module Topology

namespace TauCeti.Examples.GroupHeight

variable (E : Type*) [NormedAddCommGroup E]

/-- The height `1 + ‖x‖` on the additive group of a normed space. -/
noncomputable def oneAddNorm : GroupHeight (Multiplicative E) where
  toFun x := 1 + ‖x.toAdd‖
  continuous' := by fun_prop
  one_le' x := le_add_of_nonneg_right (norm_nonneg _)
  exists_mul_le' := ⟨1, fun x y ↦ by
    simpa only [toAdd_mul, one_mul] using TauCeti.one_add_norm_add_le x.toAdd y.toAdd⟩
  exists_inv_le' := ⟨1, 1, fun x ↦ by simp⟩

theorem oneAddNorm_ofAdd (x : E) : oneAddNorm E (.ofAdd x) = 1 + ‖x‖ :=
  (rfl)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The height `1 + ‖x‖` has an integrable negative power for every Haar measure. -/
theorem hasIntegrableInvPow_oneAddNorm (μ : Measure E) [μ.IsAddHaarMeasure] :
    (oneAddNorm E).HasIntegrableInvPow (μ.map Multiplicative.ofAdd) := by
  refine GroupHeight.hasIntegrableInvPow_iff_exists_rpow.2 ⟨finrank ℝ E + 1, ?_⟩
  refine (integrable_map_measure ((oneAddNorm E).continuous.measurable.pow_const
    _).aestronglyMeasurable measurable_ofAdd.aemeasurable).2 ?_
  exact (integrable_one_add_norm (μ := μ) (lt_add_one (finrank ℝ E : ℝ))).congr
    (.of_forall fun x ↦ by simp only [Function.comp_apply, oneAddNorm_ofAdd])

/-- The height `1 + ‖x‖ + ‖x⁻¹‖` on a group of units of a finite-dimensional real normed algebra has
an integrable negative power for every left Haar measure, if the group is locally compact. -/
example {A : Type*} [NormedRing A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]
    (S : Subgroup Aˣ) [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S] (μ : Measure S)
    [μ.IsHaarMeasure] :
    (GroupHeight.ofMonoidHom ((Units.coeHom A).comp S.subtype)
      (Units.continuous_val.comp continuous_subtypeVal)).HasIntegrableInvPow μ := by
  have h : IsInducing ((Units.coeHom A).comp S.subtype) :=
    Units.isOpenEmbedding_val.isInducing.comp .subtypeVal
  exact GroupHeight.hasIntegrableInvPow_ofMonoidHom h

/-- The height of the trivial homomorphism has no integrable negative power on a group of infinite
volume. -/
example {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) (hμ : μ Set.univ = ⊤) :
    ¬ (GroupHeight.ofMonoidHom (1 : G →* ℝ) continuous_const).HasIntegrableInvPow μ := by
  intro h
  obtain ⟨r, hr⟩ := GroupHeight.hasIntegrableInvPow_iff_exists_rpow.1 h
  have hc (x : G) : GroupHeight.ofMonoidHom (1 : G →* ℝ) continuous_const x = 3 :=
    (GroupHeight.ofMonoidHom_apply _ _ x).trans (by norm_num)
  have h₃ : (3 : ℝ) ^ (-r) ≠ 0 := (Real.rpow_pos_of_pos three_pos _).ne'
  have : IsFiniteMeasure μ := by simpa only [hc, integrable_const_iff, h₃, false_or] using hr
  exact measure_ne_top μ _ hμ

end TauCeti.Examples.GroupHeight
