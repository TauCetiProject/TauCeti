/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The hard-sphere collision kernel and particle exchange

The incoming collision rate is the positive part of the normal relative velocity. It is continuous
and lies between `0` and the relative speed.
Exchanging the particle labels also reverses the normal direction and preserves this rate.

See Gallagher, Saint-Raymond and Texier, *From Newton to Boltzmann*,
Chapter 2, lines 432–437 and 674.
-/

public section

open Function MeasureTheory Metric
open scoped InnerProductSpace

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E]

/-- Exchange both particle labels and reverse the oriented line of centers. -/
def collisionSwap (z : (E × E) × sphere (0 : E) 1) : (E × E) × sphere (0 : E) 1 :=
  (z.1.swap, -z.2)

/-- Particle exchange swaps the velocity pair and negates the normal. -/
theorem collisionSwap_def (z : (E × E) × sphere (0 : E) 1) :
    collisionSwap z = (z.1.swap, -z.2) := by
  unfold collisionSwap
  rfl

/-- The first exchanged velocity is the original second velocity. -/
@[simp]
theorem collisionSwap_fst_fst (z : (E × E) × sphere (0 : E) 1) :
    (collisionSwap z).1.1 = z.1.2 := by rw [collisionSwap_def]; rfl

/-- The second exchanged velocity is the original first velocity. -/
@[simp]
theorem collisionSwap_fst_snd (z : (E × E) × sphere (0 : E) 1) :
    (collisionSwap z).1.2 = z.1.1 := by rw [collisionSwap_def]; rfl

/-- The exchanged normal is the negative of the original normal. -/
@[simp]
theorem collisionSwap_snd (z : (E × E) × sphere (0 : E) 1) :
    (collisionSwap z).2 = -z.2 := by rw [collisionSwap_def]

/-- Exchanging the labels twice gives the original collision variables. -/
theorem collisionSwap_involutive : Involutive (collisionSwap (E := E)) := by
  rintro ⟨⟨v, w⟩, ω⟩
  simp [collisionSwap]

section InnerProduct

variable [InnerProductSpace ℝ E]

/-- The positive incoming normal relative velocity for two velocities and a unit normal. -/
noncomputable def collisionKernel (z : (E × E) × sphere (0 : E) 1) : ℝ :=
  max ⟪z.1.2 - z.1.1, (z.2 : E)⟫_ℝ 0

/-- The collision kernel is the positive part of the signed normal component. -/
theorem collisionKernel_def (z : (E × E) × sphere (0 : E) 1) :
    collisionKernel z = max ⟪z.1.2 - z.1.1, (z.2 : E)⟫_ℝ 0 := by
  unfold collisionKernel
  rfl

/-- The collision kernel is nonnegative. -/
theorem collisionKernel_nonneg (z : (E × E) × sphere (0 : E) 1) : 0 ≤ collisionKernel z := by
  rw [collisionKernel_def]
  exact le_max_right _ _

/-- The collision kernel is at most the relative speed. -/
theorem collisionKernel_le (z : (E × E) × sphere (0 : E) 1) :
    collisionKernel z ≤ ‖z.1.2 - z.1.1‖ := by
  rw [collisionKernel_def]
  refine max_le ((real_inner_le_norm _ _).trans_eq ?_) (norm_nonneg _)
  rw [norm_eq_of_mem_sphere z.2, mul_one]

/-- The collision kernel depends continuously on the velocities and the normal. -/
@[fun_prop]
theorem continuous_collisionKernel : Continuous (collisionKernel (E := E)) := by
  simp_rw [funext collisionKernel_def]
  fun_prop

/-- Simultaneously exchanging the velocities and reversing the normal preserves the
signed incoming component. -/
theorem collisionSwap_inner (z : (E × E) × sphere (0 : E) 1) :
    ⟪(collisionSwap z).1.2 - (collisionSwap z).1.1, ((collisionSwap z).2 : E)⟫_ℝ =
      ⟪z.1.2 - z.1.1, (z.2 : E)⟫_ℝ := by
  obtain ⟨⟨v, w⟩, ω⟩ := z
  simp only [collisionSwap, Prod.swap_prod_mk, coe_neg_sphere, inner_neg_right, inner_sub_left,
    neg_sub]

/-- Exchanging particle labels preserves the hard-sphere collision kernel. -/
@[simp]
theorem collisionKernel_collisionSwap (z : (E × E) × sphere (0 : E) 1) :
    collisionKernel (collisionSwap z) = collisionKernel z := by
  rw [collisionKernel_def, collisionKernel_def, collisionSwap_inner]

end InnerProduct

/-- Particle exchange swaps the two velocity laws and preserves an antipodally invariant
normal law. In particular it preserves the collision measure for equal velocity laws. -/
theorem measurePreserving_collisionSwap [MeasurableSpace E] (μ ν : Measure E)
    [SFinite μ] [SFinite ν]
    (σ : Measure (sphere (0 : E) 1)) [σ.IsNegInvariant] [SFinite σ]
    [MeasurableNeg (sphere (0 : E) 1)] :
    MeasurePreserving collisionSwap ((μ.prod ν).prod σ) ((ν.prod μ).prod σ) :=
  (Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (σ.measurePreserving_neg)

/-- Particle exchange preserves the product of ambient volume on the velocities and its
unit-sphere surface measure on the normal. -/
theorem measurePreserving_collisionSwap_volume [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] :
    MeasurePreserving collisionSwap
      ((volume.prod volume).prod (volume : Measure E).toSphere)
      ((volume.prod volume).prod (volume : Measure E).toSphere) :=
  measurePreserving_collisionSwap volume volume (volume : Measure E).toSphere

/-- Particle exchange as a change of variables in an integral: it swaps the two velocity laws, for
an antipodally invariant normal law. -/
theorem integral_comp_collisionSwap [MeasurableSpace E] (μ ν : Measure E) [SFinite μ] [SFinite ν]
    (σ : Measure (sphere (0 : E) 1)) [σ.IsNegInvariant] [SFinite σ]
    [MeasurableNeg (sphere (0 : E) 1)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (E × E) × sphere (0 : E) 1 → F) :
    ∫ z, f (collisionSwap z) ∂(μ.prod ν).prod σ = ∫ z, f z ∂(ν.prod μ).prod σ := by
  have h := measurePreserving_collisionSwap μ ν σ
  have he : ⇑(MeasurableEquiv.ofInvolutive _ collisionSwap_involutive h.measurable) =
      collisionSwap :=
    funext (MeasurableEquiv.ofInvolutive_apply _ collisionSwap_involutive h.measurable)
  exact h.integral_comp (he ▸ MeasurableEquiv.measurableEmbedding _) f

end TauCeti.HardSphere
