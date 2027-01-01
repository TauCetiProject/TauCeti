/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.MeasureTheory.Density
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Geometry.Euclidean.Volume.Density
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.LocallyClosed
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Parametrization
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz

/-!
# Hausdorff measure on an embedded submanifold of a normed space

Let `S` be a subset of a real normed space `E` that is, near each of its points, a `C^r` embedded
`k`-submanifold with `r ≥ 1` (`TauCeti.IsEmbeddedSubmanifoldAt`). It need not be closed.

* The `k`-dimensional Hausdorff measure of `S` is locally finite at the points where `S` is a
  submanifold, in particular at the points of `S`
  (`TauCeti.IsEmbeddedSubmanifoldAt.exists_mem_nhds_euclideanHausdorffMeasure_inter_lt_top`),
  although it can be infinite on compact neighbourhoods of limit points of `S` outside `S`.
* It charges every neighbourhood of every point of `S`
  (`TauCeti.IsEmbeddedSubmanifoldAt.euclideanHausdorffMeasure_inter_pos`), so `S` lies in the
  support of `μHE[k]⌞S`.
* If `E` is second countable, `S` is a countable union of images of local parametrizations
  (`TauCeti.exists_countable_cover_isLocalParametrization`), hence countably `k`-rectifiable
  (`TauCeti.countablyRectifiable_of_forall_isEmbeddedSubmanifoldAt`).
* If `E` is an inner product space, `μHE[k]⌞S` has `k`-dimensional density one at every point of `S`
  (`TauCeti.IsEmbeddedSubmanifoldAt.hasDensity_euclideanHausdorffMeasure_restrict`). For a countably
  `k`-rectifiable set this holds at almost every point only.

The first two hold because a local parametrization and its retraction are Lipschitz near a point.
The last one holds because a local parametrization `ψ` is, near a point `t`, within arbitrarily
small relative error of its derivative, an injective linear map.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §11.
-/

public section

open Filter Function MeasureTheory Measure Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {r : ℕ∞ω} {k : ℕ} {S N : Set E} {x : E}

/-- **The Hausdorff measure of a submanifold is finite near each of its points.** -/
theorem IsEmbeddedSubmanifoldAt.exists_mem_nhds_euclideanHausdorffMeasure_inter_lt_top
    (h : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) (hr : r ≠ 0) :
    ∃ N ∈ 𝓝 x, μHE[k] (S ∩ N) < ⊤ := by
  by_cases hx : x ∈ S
  swap
  · obtain ⟨N, hN, hNS⟩ := isLocallyClosedAt_iff_exists_inter_closure_subset.1 h.isLocallyClosedAt
    have hxS : x ∉ closure S := fun hxS ↦ hx (hNS ⟨mem_of_mem_nhds hN, hxS⟩)
    exact ⟨(closure S)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hxS, by
      simp [(disjoint_compl_right_iff_subset.2 subset_closure).inter_eq]⟩
  obtain ⟨ψ, ρ, O, ε, hxO, -, hψ⟩ := h.exists_isLocalParametrization hx univ_mem
  have hρx : ρ x ∈ ball (ρ x) ε := hψ.mapsTo_retraction hxO
  have hr' : 1 ≤ r := ENat.one_le_iff_ne_zero_withTop.2 hr
  -- `ψ` is Lipschitz on a ball around `ρ x`, and a neighbourhood of `x` in `S` is in its image.
  obtain ⟨C, t, ht, hC⟩ := ((hψ.contDiffAt hρx).of_le hr').exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨O ∩ ρ ⁻¹' ball (ρ x) δ, inter_mem (hψ.isOpen_target.mem_nhds hxO)
    ((hψ.contDiffAt_retraction hxO).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ)), ?_⟩
  refine (measure_mono (t := ψ '' ball (ρ x) δ)
    fun y (hy : y ∈ S ∩ (O ∩ ρ ⁻¹' ball (ρ x) δ)) ↦
      ⟨ρ y, hy.2.2, hψ.apply_retraction ⟨hy.1, hy.2.1⟩⟩).trans_lt ?_
  rw [euclideanHausdorffMeasure_lt_top_iff]
  simpa only [finrank_euclideanSpace_fin] using
    (hC.mono hδt).hausdorffMeasure_image_lt_top isBounded_ball

/-- **The Hausdorff measure of a submanifold charges every neighbourhood of every point.** -/
theorem IsEmbeddedSubmanifoldAt.euclideanHausdorffMeasure_inter_pos
    (h : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) (hr : r ≠ 0) (hx : x ∈ S) (hN : N ∈ 𝓝 x) :
    0 < μHE[k] (S ∩ N) := by
  obtain ⟨ψ, ρ, O, ε, hxO, hON, hψ⟩ := h.exists_isLocalParametrization hx hN
  have hρx : ρ x ∈ ball (ρ x) ε := hψ.mapsTo_retraction hxO
  have hψx : ψ (ρ x) = x := hψ.apply_retraction ⟨hx, hxO⟩
  -- `ρ` is Lipschitz near `x` and maps `S ∩ N` near `x` onto a neighbourhood of `ρ x`.
  obtain ⟨C, t, ht, hC⟩ := ((hψ.contDiffAt_retraction hxO).of_le
    (ENat.one_le_iff_ne_zero_withTop.2 hr)).exists_lipschitzOnWith
  have hG : ball (ρ x) ε ∩ ψ ⁻¹' t ∈ 𝓝 (ρ x) := inter_mem (isOpen_ball.mem_nhds hρx)
    ((hψ.contDiffAt hρx).continuousAt.preimage_mem_nhds (by rwa [hψx]))
  have hsub : ball (ρ x) ε ∩ ψ ⁻¹' t ⊆ ρ '' (S ∩ N ∩ t) := fun s hs ↦
    ⟨ψ s, ⟨⟨(hψ.apply_mem hs.1).1, hON (hψ.apply_mem hs.1).2⟩, hs.2⟩, hψ.leftInvOn hs.1⟩
  refine pos_iff_ne_zero.2 fun h0 ↦ (measure_pos_of_mem_nhds volume hG).ne' ?_
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  refine measure_mono_null hsub (nonpos_iff_eq_zero.1 ?_)
  refine ((hC.mono inter_subset_right).euclideanHausdorffMeasure_image_le k).trans_eq ?_
  rw [measure_mono_null inter_subset_left h0, mul_zero]

/-- A set that is a `k`-dimensional embedded submanifold near each of its points is countably
`k`-rectifiable. -/
theorem countablyRectifiable_of_forall_isEmbeddedSubmanifoldAt [SecondCountableTopology E]
    (hr : r ≠ 0) (h : ∀ x ∈ S, IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) :
    CountablyRectifiable k S := by
  obtain ⟨I, ψ, ρ, O, ε, -, hI, hS, -, hψ⟩ := exists_countable_cover_isLocalParametrization h
  have := hI.to_subtype
  rw [← IsLocalParametrization.iUnion_image_eq (fun x : I ↦ hψ x x.property) (by simpa using hS)]
  exact .iUnion fun x ↦ .of_hasFDerivWithinAt fun t ht ↦
    (((hψ x x.property).contDiffAt ht).differentiableAt hr).hasFDerivAt.hasFDerivWithinAt

/-! ### The density of a submanifold -/

section Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {S : Set E} {x : E}

/-- For a relative error `0 < ε < 1`, a submanifold has upper density at most
`((1 - ε)⁻¹ (1 + ε)) ^ k` and lower density at least the inverse at each of its points. -/
private theorem IsEmbeddedSubmanifoldAt.density_bounds
    (h : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) (hr : r ≠ 0) (hx : x ∈ S) {ε : ℝ≥0} (hε0 : 0 < ε)
    (hε : ε < 1) :
    limsup (fun r ↦ μHE[k] (S ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) ≤
        (((1 - ε)⁻¹ * (1 + ε) : ℝ≥0) : ℝ≥0∞) ^ k ∧
    ((((1 - ε)⁻¹ * (1 + ε) : ℝ≥0) : ℝ≥0∞) ^ k)⁻¹ ≤
      liminf (fun r ↦ μHE[k] (S ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) := by
  obtain ⟨ψ, ρ, O, δ, hxO, -, hψ⟩ := h.exists_isLocalParametrization hx univ_mem
  have ht : ρ x ∈ ball (ρ x) δ := hψ.mapsTo_retraction hxO
  have hψx : ψ (ρ x) = x := hψ.apply_retraction ⟨hx, hxO⟩
  set A := fderiv ℝ ψ (ρ x)
  have hA : Injective (A : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E) := hψ.injective_fderiv hr ht
  -- Near `ρ x`, the map `ψ` is within relative error `ε` of its derivative `A`.
  obtain ⟨c, hc, hcA⟩ :=
    (A : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E).injective_iff_antilipschitz.1 hA
  have hstrict := (hψ.contDiffAt ht).hasStrictFDerivAt_fderiv hr
  obtain ⟨s, hs, happ⟩ :=
    hstrict.approximates_deriv_on_nhds (c := ε / c) (.inr (div_pos hε0 hc))
  set P := s ∩ ball (ρ x) δ
  have hP : P ∈ 𝓝 (ρ x) := inter_mem hs (isOpen_ball.mem_nhds ht)
  have happ' : ∀ u ∈ P, ∀ v ∈ P, ‖ψ u - ψ v - A (u - v)‖ ≤ ε * ‖A (u - v)‖ := fun u hu v hv ↦ by
    have hc' : ‖u - v‖ ≤ c * ‖A (u - v)‖ := by simpa using hcA.le_mul_norm (map_zero _) (u - v)
    calc ‖ψ u - ψ v - A (u - v)‖ ≤ (ε / c : ℝ≥0) * ‖u - v‖ := happ u hu.1 v hv.1
      _ ≤ (ε / c : ℝ≥0) * (c * ‖A (u - v)‖) := by gcongr
      _ = ε * ‖A (u - v)‖ := by
        rw [NNReal.coe_div, ← mul_assoc, div_mul_cancel₀ _ (NNReal.coe_pos.2 hc).ne']
  -- Near `x`, the sets `S` and `ψ '' P` agree.
  have hN : O ∩ ρ ⁻¹' P ∈ 𝓝 x := inter_mem (hψ.isOpen_target.mem_nhds hxO)
    ((hψ.contDiffAt_retraction hxO).continuousAt.preimage_mem_nhds hP)
  have heq : (fun r ↦ μHE[k] (S ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) =ᶠ[𝓝[>] 0]
      fun r ↦ μHE[k] (ψ '' P ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_closedBall_subset hN)] with q hq
    have hset : S ∩ closedBall x q = ψ '' P ∩ closedBall x q := by
      refine Subset.antisymm (fun y hy ↦ ?_)
        (inter_subset_inter_left _ (image_subset_iff.2 fun u hu ↦ (hψ.apply_mem hu.2).1))
      exact ⟨⟨ρ y, (hq hy.2).2, hψ.apply_retraction ⟨hy.1, (hq hy.2).1⟩⟩, hy.2⟩
    rw [hset]
  rw [limsup_congr heq, liminf_congr heq]
  simpa only [hψx] using
    hA.limsup_le_and_le_liminf_euclideanHausdorffMeasure_image_inter_closedBall_div hP hε happ'

/-- **A submanifold has density one at each of its points.** If `S` is, near `x ∈ S`, a `C^r`
embedded `k`-submanifold of an inner product space with `r ≥ 1`, then
`μHE[k] (S ∩ B_ρ(x)) / (ω_k ρ ^ k) → 1` as `ρ → 0⁺`. -/
theorem IsEmbeddedSubmanifoldAt.hasDensity_euclideanHausdorffMeasure_restrict
    (h : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) (hr : r ≠ 0) (hx : x ∈ S) :
    (μHE[k].restrict S).HasDensity k x 1 := by
  have hlim : Tendsto (fun ε : ℝ≥0 ↦ (((1 - ε)⁻¹ * (1 + ε) : ℝ≥0) : ℝ≥0∞) ^ k) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun ε : ℝ≥0 ↦ (1 - ε)⁻¹ * (1 + ε)) (𝓝 0) (𝓝 ((1 - 0)⁻¹ * (1 + 0))) :=
      ((tendsto_const_nhds.sub tendsto_id).inv₀ (by simp)).mul (tendsto_const_nhds.add tendsto_id)
    simpa [Function.comp_def] using ((ENNReal.continuous_pow k).tendsto _).comp
      ((ENNReal.continuous_coe.tendsto _).comp (h.mono_left nhdsWithin_le_nhds))
  have hε : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  have hone : Tendsto (fun r ↦ μHE[k] (S ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_of_le_liminf_of_limsup_le
      (le_of_tendsto (by simpa using tendsto_inv_iff.2 hlim)
        (hε.mono fun ε hε ↦ (h.density_bounds hr hx hε.1 hε.2).2))
      (ge_of_tendsto hlim (hε.mono fun ε hε ↦ (h.density_bounds hr hx hε.1 hε.2).1))
  refine hasDensity_iff_tendsto_closedEBall.2 (hone.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  rw [closedEBall_ofReal hq.le, Measure.restrict_apply measurableSet_closedBall, inter_comm,
    volume_closedBall_eq_unitBallVolume_mul _ hq.le, finrank_euclideanSpace_fin]

end Density

end TauCeti
