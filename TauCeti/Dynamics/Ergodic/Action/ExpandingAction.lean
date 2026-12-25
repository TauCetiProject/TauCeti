/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ContractingReturns
public import TauCeti.Dynamics.Ergodic.Action.Leaf.Measure
public import TauCeti.MeasureTheory.Group.Contracting

/-!
# Scaling on a leaf

This file defines `ExpandingAction`. The map `T` expands the leaf and `T.symm` is
the contracting transformation. The induced automorphism `D` expands the leaf group.
The finer label is `a ∘ T`. The Haar character `ExpandingAction.haarChar` of `D` gives
the volume factor in the entropy bound.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TauCeti

variable {V X Y : Type*} [Group V] [TopologicalSpace V] [MulAction V X]
  [MeasurableSpace X] {μ : Measure X}

/-- An invertible measure-preserving map which expands the leaf group. -/
structure ExpandingAction (μ : Measure X) (V : Type*) [Group V] [TopologicalSpace V]
    [MulAction V X] where
  /-- The map that expands the leaf. -/
  T : X ≃ᵐ X
  /-- The corresponding automorphism of the acting group. -/
  D : V ≃ₜ* V
  /-- The inverse automorphism contracts the group. -/
  contracting : ∀ v, Tendsto (fun n ↦ D.symm^[n] v) atTop (𝓝 1)
  /-- The transformation respects the group action. -/
  equivariant : ∀ (v : V) (x : X), T (v • x) = D v • T x
  /-- The transformation preserves the measure. -/
  preserving : MeasurePreserving T μ μ

namespace ExpandingAction

variable (A : ExpandingAction μ V)

/-- The inverse map intertwines the action through the inverse automorphism `D.symm`. -/
theorem equivariant_symm (v : V) (x : X) : A.T.symm (v • x) = A.D.symm v • A.T.symm x := by
  apply A.T.injective
  rw [A.T.apply_symm_apply, A.equivariant, A.D.apply_symm_apply, A.T.apply_symm_apply]

theorem preserving_symm : MeasurePreserving A.T.symm μ μ :=
  MeasurePreserving.symm A.T A.preserving

include A in
/-- Discreteness of stabilizers makes almost every contracting leaf free. -/
theorem ae_smul_left_injective [IsFiniteMeasure μ] [TopologicalSpace X] [T2Space X]
    [OpensMeasurableSpace X] [T2Space V] [LocallyCompactSpace V]
    [SecondCountableTopology V] [ContinuousSMul V X]
    (hd : ∀ᵐ x ∂μ, DiscreteTopology (MulAction.stabilizer V x)) :
    ∀ᵐ x ∂μ, Function.Injective (fun v : V ↦ v • x) := by
  filter_upwards [A.preserving_symm.conservative.ae_smul_left_injective_of_tendsto_iterate
    A.equivariant_symm A.D.symm.injective A.contracting, hd] with x hx hdx
  exact hx (isDiscrete_iff_discreteTopology.mpr hdx)

variable [IsTopologicalGroup V] [LocallyCompactSpace V]
  [MeasurableSpace V] [BorelSpace V] (m : Measure V) [m.IsHaarMeasure] [m.Regular]

/-- Factor by which the expanding automorphism multiplies leaf volumes. -/
noncomputable def haarChar : ℝ≥0∞ := mulEquivHaarChar A.D

theorem haarChar_def : A.haarChar = mulEquivHaarChar A.D := (rfl)

@[simp] theorem haarChar_ne_zero : A.haarChar ≠ 0 := by
  unfold haarChar
  exact_mod_cast (mulEquivHaarChar_pos A.D).ne'

@[simp] theorem haarChar_ne_top : A.haarChar ≠ ∞ := by
  rw [haarChar_def]
  exact ENNReal.coe_ne_top

theorem one_le_haarChar : 1 ≤ A.haarChar :=
  TauCeti.one_le_mulEquivHaarChar_of_tendsto_iterate_symm (D := A.D) A.contracting

omit [m.Regular] in
include A in
/-- A Haar measure on a group with a contracting automorphism is right invariant. -/
theorem isMulRightInvariant : m.IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_tendsto_iterate_symm m (D := A.D) A.contracting

/-- The expanding automorphism divides preimage measures by its Haar character. -/
theorem measure_preimage_D (s : Set V) : m (A.D ⁻¹' s) = m s / A.haarChar := by
  rw [A.haarChar_def, Measure.measure_preimage_mulEquiv]

/-- The leaf volume of `a ∘ A.T` at `x` equals the leaf volume of `a` at `A.T x`
divided by the Haar character of `A.D`. -/
theorem leafVolume_comp (a : X → Y) (x : X) :
    leafVolume m (a ∘ A.T) x = leafVolume m a (A.T x) / A.haarChar := by
  have he : leafSet V (a ∘ A.T) x = A.D ⁻¹' leafSet V a (A.T x) := by
    ext v
    simp [A.equivariant]
  rw [leafVolume_def, he, A.measure_preimage_D m, leafVolume_def]

variable [MeasurableSMul₂ V X]

/-- The expanding map takes the normalized leaf law of `a ∘ A.T` at `x`
to the normalized leaf law of `a` at `A.T x`. -/
theorem normalizedLeaf_comp_preimage (a : X → Y) (x : X) {s : Set X} (hs : MeasurableSet s) :
    normalizedLeaf m (a ∘ A.T) x (A.T ⁻¹' s) = normalizedLeaf m a (A.T x) s := by
  have he : {v : V | v • x ∈ A.T ⁻¹' s ∧ (a ∘ A.T) (v • x) = (a ∘ A.T) x} =
      A.D ⁻¹' {v : V | v • A.T x ∈ s ∧ a (v • A.T x) = a (A.T x)} := by
    ext v
    simp [A.equivariant]
  rw [normalizedLeaf_apply m _ _ (A.T.measurable hs), normalizedLeaf_apply m _ _ hs,
    A.leafVolume_comp, he, A.measure_preimage_D m]
  exact ENNReal.div_div_div_cancel_right A.haarChar_ne_zero A.haarChar_ne_top

variable [MeasurableSpace Y] [MeasurableEq Y] {a : X → Y}

/-- If the translated partition refines the original one at `x`, then the
comparison mass at `x` is a ratio of successive leaf volumes. -/
theorem normalizedLeaf_comp_atom (ha : Measurable a) {x : X}
    (h : (a ∘ A.T) ⁻¹' {(a ∘ A.T) x} ⊆ a ⁻¹' {a x}) :
    normalizedLeaf m a x ((a ∘ A.T) ⁻¹' {(a ∘ A.T) x}) =
      leafVolume m a (A.T x) / (A.haarChar * leafVolume m a x) := by
  rw [normalizedLeaf_preimage_singleton m (ha.comp A.T.measurable) h, A.leafVolume_comp,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl A.haarChar_ne_zero) (Or.inl A.haarChar_ne_top), mul_assoc]

end ExpandingAction

end TauCeti
