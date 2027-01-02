/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Path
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

The transforms on the windows `(a, b]` converge to the same limit when they start from the value of
the process at time `a` instead of its backward limit
(`TauCeti.IsTransformPath.tendsto_martingaleTransform`).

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

/-- The martingale transforms of the input on the windows `(a, b]`, started from its value at time
`a` instead of its backward limit, converge almost everywhere to the terminal transform as
`a → -∞` and `b → ∞` independently. -/
theorem IsTransformPath.tendsto_martingaleTransform (h : IsTransformPath μ z v f g t) :
    ∀ᵐ ω ∂μ, Tendsto (fun s : ℤ × ℤ ↦ martingaleTransform z v s.1 f s.2 ω) (atBot ×ˢ atTop)
      (𝓝 (t ω)) := by
  obtain ⟨c, hc⟩ := Filter.skolem.1 (h.ae_tendsto.mono fun ω ⟨x, hx, _⟩ ↦
    (⟨x, hx⟩ : ∃ x, Tendsto (f · ω) atBot (𝓝 x)))
  filter_upwards [h.tendsto_sum_Ioc hc, hc] with ω hsum hcω
  have herr : Tendsto (fun s : ℤ × ℤ ↦ z ω (f s.1 ω - c ω)) (atBot ×ˢ atTop) (𝓝 0) := by
    have h := ((z ω).continuous.tendsto _).comp (hcω.sub_const (c ω))
    rw [sub_self, map_zero] at h
    exact h.comp tendsto_fst
  have hlim := herr.add hsum
  rw [zero_add] at hlim
  refine hlim.congr fun s ↦ ?_
  rw [martingaleTransform_apply, map_sub]
  abel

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
