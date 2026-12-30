/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Foelner.Expanding
public import TauCeti.MeasureTheory.Group.Doubling.Maximal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Group.Contracting
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Maximal inequalities for expanding windows

For increasing images of a compact identity neighborhood under
expanding automorphisms, the maximal inequality holds with constant `m (B⁻¹ * B) / m B`.
Pointwise contraction of the inverses gives σ-compactness and right invariance of Haar measure.
Theorem `maximal_ineq_of_expanding` applies to almost everywhere measurable `ℝ≥0∞`-valued functions.
Theorem `maximal_ineq_integral_of_expanding` bounds the norm of each window integral
`‖∫ u in e j '' B, f (u • x) ∂m‖ₑ` for `f : X → E`. It requires only that the norm
of `f` is measurable almost everywhere. It does not require integrability.

## References

* E. Lindenstrauss, *Pointwise theorems for amenable groups*, §3.
* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §7, pp. 370–372.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise symmDiff

variable {H X : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [T2Space H]
  [MeasurableSpace X] [MulAction H X] [MeasurableSMul₂ H X]

namespace TauCeti.MeasureTheory

variable {e : ℕ → H ≃ₜ* H} {B : Set H}

omit [T2Space H] in
/-- Increasing automorphic images of a compact identity neighborhood
form a doubling family with the doubling ratio of the original neighborhood. -/
theorem isDoublingFamily_image (m : Measure H) [m.IsHaarMeasure] [m.Regular]
    (hb : IsCompact B) (h1 : B ∈ 𝓝 1)
    (hmono : Monotone (fun n ↦ e n '' B)) :
    IsDoublingFamily m (fun n ↦ e n '' B) (m (B⁻¹ * B) / m B) := by
  have := hb.locallyCompactSpace_of_mem_nhds_of_group h1
  have hnh (n) : e n '' B ∈ 𝓝 1 := by
    have ho : IsOpenMap (e n) := (e n).toHomeomorph.isOpenMap
    simpa only [map_one] using ho.image_mem_nhds h1
  refine ⟨hmono, fun n ↦ hb.image (e n).continuous, hnh, ?_⟩
  intro n
  rw [ContinuousMulEquiv.div_mul_measure_image m (e n) (B⁻¹ * B) B
    (m.measure_pos_of_mem_nhds (hnh n)).ne' (hb.image (e n).continuous).measure_lt_top.ne,
    Set.image_mul, Set.image_inv]

/-- Maximal inequality for expanding windows, including conjugates by powers
of an expanding element. The constant is the doubling ratio for these
nested windows. All indices, including zero, enter the supremum. -/
theorem maximal_ineq_of_expanding (m : Measure H) [m.IsHaarMeasure]
    (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1))
    (hb : IsCompact B) (h1 : B ∈ 𝓝 1)
    (hmono : Monotone (fun n ↦ e n '' B))
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (r : ℝ≥0∞) :
    r * μ {x | ∃ j, r * m (e j '' B) < ∫⁻ u in e j '' B, f (u • x) ∂m} ≤
      (m (B⁻¹ * B) / m B) * ∫⁻ x, f x ∂μ := by
  have := hb.locallyCompactSpace_of_mem_nhds_of_group h1
  have := hb.sigmaCompactSpace_of_tendsto_symm (e := fun n ↦ (e n).toHomeomorph) h1 he
  have := m.regular_of_isMulLeftInvariant_of_sigmaCompactSpace
  have := m.isMulRightInvariant_of_tendsto_symm he
  have hd := isDoublingFamily_image m hb h1 hmono
  exact hd.maximal_ineq_of_tendsto_measure_mul_symmDiff
    (fun _ hk h ↦ tendsto_measure_mul_symmDiff_image m he hb (m.measure_pos_of_mem_nhds h1) hk h)
    μ hf r

/-- The weak maximal inequality for the norm of window averages has constant
the doubling ratio whenever the norm is measurable almost everywhere.
The inequality does not require integrability. -/
theorem maximal_ineq_integral_of_expanding (m : Measure H) [m.IsHaarMeasure]
    (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1))
    (hb : IsCompact B) (h1 : B ∈ 𝓝 1)
    (hmono : Monotone (fun n ↦ e n '' B))
    {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) (r : ℝ≥0∞) :
    r * μ {x | ∃ j, r * m (e j '' B) < ‖∫ u in e j '' B, f (u • x) ∂m‖ₑ} ≤
      (m (B⁻¹ * B) / m B) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have := hb.locallyCompactSpace_of_mem_nhds_of_group h1
  have := hb.sigmaCompactSpace_of_tendsto_symm (e := fun n ↦ (e n).toHomeomorph) h1 he
  have := m.regular_of_isMulLeftInvariant_of_sigmaCompactSpace
  have := m.isMulRightInvariant_of_tendsto_symm he
  have hd := isDoublingFamily_image m hb h1 hmono
  exact hd.maximal_ineq_integral_of_tendsto_measure_mul_symmDiff
    (fun _ hk h ↦ tendsto_measure_mul_symmDiff_image m he hb (m.measure_pos_of_mem_nhds h1) hk h)
    μ hf r

end TauCeti.MeasureTheory
