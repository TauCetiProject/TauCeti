/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Path
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Topology.Algebra.Group.Telescoping
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField

/-!
# Transformed paths from ordered interval limits

For a process with a backward limit, the existence of a transformed path is equivalent
to almost everywhere convergence of the two-ended truncations, with the two endpoints
tending independently to infinity. In a Banach target, the interval limit constructs
the path at every integer time. Strong measurability of the input levels and of the
coefficient evaluations suffices to make the resulting path and terminal value almost
everywhere strongly measurable; this need not be assumed of the limits.

This connects convergence of the defining series with the path formulation used for
maximal martingale transform estimates.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.5.a, pp. 223–226.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace TauCeti

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y} {f : ℤ → Ω → E}
  {c : Ω → E} {g : ℤ → Ω → Y} {t : Ω → Y}

/-- Starting the finite transform at the current input level, instead of at its backward
limit, gives the same limiting path as the lower cutoff tends to minus infinity. -/
theorem IsTransformPath.ae_tendsto_martingaleTransform (h : IsTransformPath μ z v f g t)
    (j : ℤ) :
    ∀ᵐ ω ∂μ, Tendsto (fun a ↦ martingaleTransform z v a f j ω) atBot (𝓝 (g j ω)) := by
  filter_upwards [h.ae_tendsto] with ω ⟨c, hc, hg, _⟩
  have hs := (hg j).sub_const (z ω c)
  simp only [add_sub_cancel_left] at hs
  simpa only [martingaleTransform_apply, Function.comp_apply, add_sub_cancel] using
    (((z ω).continuous.tendsto c).comp hc).add hs

/-- The change of a transformed path across a finite interval is precisely the sum of
the transformed jumps in that interval. -/
theorem IsTransformPath.ae_sub_eq_sum_Ioc (h : IsTransformPath μ z v f g t)
    {i j : ℤ} (hij : i ≤ j) :
    (g j - g i) =ᵐ[μ] fun ω ↦ ∑ k ∈ Ioc i j, v k ω (f k ω - f (k - 1) ω) := by
  filter_upwards [h.ae_tendsto] with ω ⟨c, _, hg, _⟩
  rw [Pi.sub_apply, sub_eq_iff_eq_add']
  refine tendsto_nhds_unique (hg j) (((hg i).add_const _).congr' ?_)
  filter_upwards [eventually_le_atBot i] with a ha
  rw [add_assoc, sum_Ioc_add_sum_Ioc _ ha hij]

/-- Each jump of a transformed path is the corresponding operator applied to the
input jump. -/
theorem IsTransformPath.ae_sub_eq_clm_apply (h : IsTransformPath μ z v f g t) (j : ℤ) :
    (g j - g (j - 1)) =ᵐ[μ] fun ω ↦ v j ω (f j ω - f (j - 1) ω) := by
  have hj : Ioc (j - 1) j = {j} := by
    ext k
    simp only [mem_Ioc, mem_singleton]
    omega
  simpa only [hj, sum_singleton] using h.ae_sub_eq_sum_Ioc (show j - 1 ≤ j by omega)

/-- At minus infinity the transformed path converges to the tail coefficient applied to
the backward limit of the input. -/
theorem IsTransformPath.ae_tendsto_atBot (h : IsTransformPath μ z v f g t)
    (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) :
    ∀ᵐ ω ∂μ, Tendsto (g · ω) atBot (𝓝 (z ω (c ω))) := by
  filter_upwards [h.ae_tendsto, hc, ae_all_iff.2 fun i ↦
    eventually_imp_distrib_left.2 (fun hi : i ≤ 0 ↦ h.ae_sub_eq_sum_Ioc hi)]
    with ω ⟨c', hc', hg, _⟩ hcω he
  rw [tendsto_nhds_unique hc' hcω] at hg
  have hs := (hg 0).sub_const (z ω (c ω))
  simp only [add_sub_cancel_left] at hs
  have ht := hs.const_sub (g 0 ω)
  rw [sub_sub_cancel] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℤ)] with i hi
  rw [← he i hi, Pi.sub_apply, sub_sub_cancel]

/-- Operator contractions give differential subordination, including at the backward
limit. Bounds almost everywhere on each fixed vector suffice for both inequalities.
The input and output need not be martingales for this pathwise conclusion. -/
theorem IsTransformPath.differential_subordination (h : IsTransformPath μ z v f g t)
    (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hz : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ ‖x‖) (hv : ∀ j x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ ‖x‖)
    {d : Ω → Y} (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω)))
    (hd : ∀ᵐ ω ∂μ, Tendsto (g · ω) atBot (𝓝 (d ω))) :
    (∀ᵐ ω ∂μ, ‖d ω‖ ≤ ‖c ω‖) ∧
      ∀ j, ∀ᵐ ω ∂μ, ‖g j ω - g (j - 1) ω‖ ≤ ‖f j ω - f (j - 1) ω‖ := by
  constructor
  · have hm := aestronglyMeasurable_of_tendsto_ae atBot hf hc
    have h₀ := hm.ae_norm_clm_apply_le_of_forall (A := z) (c := fun _ ↦ 1) (by simpa using hz)
    filter_upwards [hd, h.ae_tendsto_atBot hc, h₀] with ω hdω hgω hω
    simpa only [tendsto_nhds_unique hdω hgω, one_mul] using hω
  · intro j
    have hj := ((hf j).sub (hf (j - 1))).ae_norm_clm_apply_le_of_forall
      (A := v j) (c := fun _ ↦ 1) (by simpa using hv j)
    filter_upwards [h.ae_sub_eq_clm_apply j, hj] with ω he hω
    simp only [Pi.sub_apply] at he hω
    simpa only [he, one_mul] using hω

/-- A transformed path gives the ordered two-ended limit of the defining series,
including the transformed backward value. The endpoints tend independently. -/
theorem IsTransformPath.tendsto_sum_Ioc (h : IsTransformPath μ z v f g t)
    (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℤ × ℤ ↦ z ω (c ω) +
      ∑ k ∈ Ioc p.1 p.2, v k ω (f k ω - f (k - 1) ω)) (atBot ×ˢ atTop) (𝓝 (t ω)) := by
  filter_upwards [h.ae_tendsto, hc] with ω ⟨c', hc', hg, ht⟩ hcω
  have hcc : c' = c ω := tendsto_nhds_unique hc' hcω
  rw [hcc] at hg
  have hsum (j : ℤ) : Tendsto
      (fun a ↦ ∑ k ∈ Ioc a j, v k ω (f k ω - f (k - 1) ω)) atBot
      (𝓝 (g j ω - z ω (c ω))) := by
    simpa only [add_sub_cancel_left] using (hg j).sub_const (z ω (c ω))
  have hlim := tendsto_sum_Ioc_of_tendsto_atBot hsum (ht.sub_const (z ω (c ω)))
  simpa only [← add_sub_assoc, add_sub_cancel_left] using hlim.const_add (z ω (c ω))

/-- For a process with a given backward limit and almost everywhere strongly measurable
levels and coefficient evaluations, existence of a transformed path with terminal value `t`
is equivalent to almost everywhere convergence of the ordered two-ended truncations to `t`.
Completeness of the target constructs the intermediate path values. -/
theorem exists_isTransformPath_iff_tendsto_sum_Ioc [CompleteSpace Y]
    (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    (hv : ∀ j x, AEStronglyMeasurable (fun ω ↦ v j ω x) μ)
    (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) :
    (∃ g : ℤ → Ω → Y, IsTransformPath μ z v f g t) ↔
      ∀ᵐ ω ∂μ, Tendsto (fun p : ℤ × ℤ ↦ z ω (c ω) +
        ∑ k ∈ Ioc p.1 p.2, v k ω (f k ω - f (k - 1) ω))
        (atBot ×ˢ atTop) (𝓝 (t ω)) := by
  classical
  refine ⟨fun ⟨g, hg⟩ ↦ hg.tendsto_sum_Ioc hc, fun h ↦ ?_⟩
  have hex : ∀ᵐ ω ∂μ, ∃ q : ℤ → Y,
      (∀ j, Tendsto (fun a ↦ z ω (c ω) +
        ∑ k ∈ Ioc a j, v k ω (f k ω - f (k - 1) ω)) atBot (𝓝 (q j))) ∧
      Tendsto q atTop (𝓝 (t ω)) := by
    filter_upwards [h] with ω hω
    have hs := hω.sub_const (z ω (c ω))
    simp only [add_sub_cancel_left] at hs
    obtain ⟨q, hq, hqt⟩ := Filter.Tendsto.exists_tendsto_sum_Ioc_atBot hs
    refine ⟨fun j ↦ z ω (c ω) + q j, fun j ↦ (hq j).const_add _, ?_⟩
    simpa only [← add_sub_assoc, add_sub_cancel_left] using hqt.const_add (z ω (c ω))
  obtain ⟨q, hq⟩ := Filter.skolem.1 hex
  let g (j : ℤ) (ω : Ω) := q ω j
  have hzc : AEStronglyMeasurable (fun ω ↦ z ω (c ω)) μ :=
    (aestronglyMeasurable_of_tendsto_ae atBot hf hc).clm_apply_of_forall hz
  have hgm (j : ℤ) : AEStronglyMeasurable (g j) μ :=
    aestronglyMeasurable_of_tendsto_ae atBot
      (fun a ↦ hzc.add (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        ((hf k).sub (hf (k - 1))).clm_apply_of_forall (hv k))) (hq.mono fun _ hω ↦ hω.1 j)
  refine ⟨g, hgm, aestronglyMeasurable_of_tendsto_ae atTop hgm
    (hq.mono fun _ hω ↦ hω.2), ?_⟩
  filter_upwards [hc, hq] with ω hcω hω
  exact ⟨c ω, hcω, hω⟩

/-- **Existence of transformed paths.** In a Banach target, a process with almost everywhere
strongly measurable levels and coefficient evaluations has a transformed path as soon as, almost
everywhere, it has a limit at `-∞` and its transformed differences have convergent two-ended
interval sums. -/
theorem exists_isTransformPath_of_tendsto_sum_Ioc [CompleteSpace Y]
    (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    (hv : ∀ j x, AEStronglyMeasurable (fun ω ↦ v j ω x) μ)
    (hc : ∀ᵐ ω ∂μ, ∃ l, Tendsto (f · ω) atBot (𝓝 l))
    (hs : ∀ᵐ ω ∂μ, ∃ y, Tendsto (fun p : ℤ × ℤ ↦ ∑ k ∈ Ioc p.1 p.2, v k ω (f k ω - f (k - 1) ω))
      (atBot ×ˢ atTop) (𝓝 y)) :
    ∃ (g : ℤ → Ω → Y) (t : Ω → Y), IsTransformPath μ z v f g t := by
  obtain ⟨g, hg⟩ := (exists_isTransformPath_iff_tendsto_sum_Ioc
    (c := fun ω ↦ limUnder atBot (f · ω))
    (t := fun ω ↦ z ω (limUnder atBot (f · ω)) + limUnder (atBot ×ˢ atTop)
      fun p : ℤ × ℤ ↦ ∑ k ∈ Ioc p.1 p.2, v k ω (f k ω - f (k - 1) ω))
    hf hz hv (hc.mono fun _ ↦ tendsto_nhds_limUnder)).2
    (hs.mono fun _ hω ↦ (tendsto_nhds_limUnder hω).const_add _)
  exact ⟨g, _, hg⟩

end TauCeti
