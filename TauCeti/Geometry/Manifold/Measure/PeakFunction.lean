/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Smooth peak functions on manifolds

On a manifold modelled on a finite-dimensional real space, with a measure positive on nonempty
open sets and finite on compact sets, every neighbourhood of a point carries a nonnegative smooth
compactly supported function of unit integral whose support closure lies in the neighbourhood: a
smooth bump function, normalized by its integral. Such functions are the building blocks of
smooth approximate identities.

## Main results

* `TauCeti.exists_contMDiff_nonneg_tsupport_subset_integral_eq_one`: every neighbourhood of a
  point carries a nonnegative smooth compactly supported function of unit integral.
* `TauCeti.exists_seq_hasCompactSupport_tendsto_integral_smul`: there is a sequence of
  smooth compactly supported functions whose integrals against every continuous function `h`
  converge to the value of `h` at a given point.
-/

public section

open Filter MeasureTheory Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M]

variable (I : ModelWithCorners ℝ E H) in
/-- **Smooth peak functions exist.** On a manifold modelled on a finite-dimensional space, with a
measure positive on nonempty open sets and finite on compact sets, every neighbourhood `U` of a
point carries a nonnegative smooth compactly supported function of unit integral whose support
closure lies in `U`: a smooth bump function, normalized by its integral. -/
theorem exists_contMDiff_nonneg_tsupport_subset_integral_eq_one [FiniteDimensional ℝ E]
    [T2Space M] [IsManifold I ∞ M] [OpensMeasurableSpace M] (μ : Measure M)
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {x₀ : M} {U : Set M} (hU : U ∈ 𝓝 x₀) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ tsupport f ⊆ U ∧
      ∫ x, f x ∂μ = 1 := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1 hU
  have hpos : 0 < ∫ x, b x ∂μ :=
    b.contMDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero b.hasCompactSupport
      (fun _ ↦ b.nonneg) (x := x₀) (by simp)
  refine ⟨fun x ↦ (∫ x, b x ∂μ)⁻¹ * b x,
    (contDiff_const_smul (∫ x, b x ∂μ)⁻¹).contMDiff.comp b.contMDiff,
    b.hasCompactSupport.mul_left, fun x ↦ mul_nonneg (inv_nonneg.2 hpos.le) b.nonneg,
    tsupport_mul_subset_right.trans hb, ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

variable (I : ModelWithCorners ℝ E H) in
/-- **Smooth approximate identities at a point.** On a Hausdorff manifold modelled on a
finite-dimensional space, with a measure positive on nonempty open sets and finite on compact sets,
there is a sequence of smooth compactly supported functions `f j` such that `∫ f j • h` converges
to `h x₀` for every continuous function `h` with values in a Banach space, compactly supported or
not. -/
theorem exists_seq_hasCompactSupport_tendsto_integral_smul [FiniteDimensional ℝ E]
    [T2Space M] [IsManifold I ∞ M] [OpensMeasurableSpace M] (μ : Measure M)
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] (x₀ : M) :
    ∃ f : ℕ → C^∞⟮I, M; ℝ⟯, (∀ j, HasCompactSupport (f j)) ∧
      ∀ {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {h : M → Z},
        Continuous h → Tendsto (fun j ↦ ∫ y, f j y • h y ∂μ) atTop (𝓝 (h x₀)) := by
  have : FirstCountableTopology H := I.isClosedEmbedding.isInducing.firstCountableTopology
  have := ChartedSpace.firstCountableTopology (H := H) (X := M)
  obtain ⟨U, hU⟩ := (𝓝 x₀).exists_antitone_basis
  choose f hf hfc hf0 hfU hf1 using fun j ↦
    exists_contMDiff_nonneg_tsupport_subset_integral_eq_one I μ (hU.mem j)
  refine ⟨fun j ↦ ⟨f j, hf j⟩, hfc, fun {Z} _ _ _ {h} hh ↦ ?_⟩
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- From some index on, `h` is within `ε / 2` of `h x₀` on the support of `f j`.
  have hball := hh.continuousAt (Metric.closedBall_mem_nhds (h x₀) (half_pos hε))
  filter_upwards [hU.eventually_subset hball] with j hj
  rw [dist_eq_norm]
  exact (CompactlySupportedContinuousMap.norm_integral_smul_sub_le
    (φ := ⟨⟨f j, (hf j).continuous⟩, hfc j⟩) (hf0 j) (hf1 j) hh fun y hy ↦ by
      simpa [dist_eq_norm] using hj (hfU j hy)).trans_lt (half_lt_self hε)

end TauCeti
