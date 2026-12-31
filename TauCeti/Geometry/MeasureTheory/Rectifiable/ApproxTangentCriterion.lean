/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.ApproximateTangentSpace
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Geometry.MeasureTheory.Rectifiable.ConeCriterion
import TauCeti.Geometry.MeasureTheory.Rectifiable.RadonNikodym

/-!
# The rectifiability criterion for measures with approximate tangent spaces

Let `μ` be a measure on a finite-dimensional real inner product space `E`, and let `Γ` be the set of
points at which `μ` has a `k`-dimensional approximate tangent space, with some multiplicity in
`(0, ∞)`. Then `Γ` is countably `k`-rectifiable, for every measure `μ`
(`MeasureTheory.Measure.countablyRectifiable_setOf_hasApproxTangentSpace`). If `μ`-almost every
point is in `Γ`, then `Γ` is `μHE[k]`-measurable and `μ = θ μHE[k]⌞Γ`, where the multiplicity
`θ` is the `k`-dimensional density of `μ`
(`MeasureTheory.Measure.eq_withDensity_of_ae_hasApproxTangentSpace`).

The measure `μ` is not assumed to be locally finite: it is finite near every point of `Γ`
(`MeasureTheory.Measure.HasApproxTangentSpace.finiteAt_nhds`). So the criterion applies as it stands
to a locally finite measure on an open subset of `E`, extended by `0` to `E`.

## Implementation notes

The rectifiability of `Γ` follows from the cone criterion for sets. Suppose that
`μ (B_r(y)) ≥ c r ^ k` for all `y` in a part `A` of `Γ` and all small `r`. If `x, y ∈ A` are at a
small distance `d` and `y - x` has distance more than `d / 2` from the tangent space `T` at `x`,
then the ball `B_{d/4}(y)` lies in the part of `B_{2d}(x)` where the distance of `z - x` to `T` is
at least `d / 4`. That part has mass `o(d ^ k)`, so this is impossible for small `d`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Theorem 11.8.
-/

public section

open Filter Metric MeasureTheory Set Module TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {k : ℕ} {x y : E} {T : Submodule ℝ E}
  {θ : ℝ≥0}

/-- The blow-up masses of a bounded region away from the approximate tangent space tend to `0`. -/
private theorem HasApproxTangentSpace.tendsto_blowUp_far (h : μ.HasApproxTangentSpace x T θ) :
    Tendsto (fun r ↦ μ.blowUp (finrank ℝ T) x r (closedBall 0 2 ∩ {z | 1 / 4 ≤ infDist z T}))
      (𝓝[>] 0) (𝓝 0) := by
  have hcl : IsClosed (closedBall (0 : E) 2 ∩ {z | 1 / 4 ≤ infDist z T}) :=
    isClosed_closedBall.inter (isClosed_le continuous_const (continuous_infDist_pt _))
  have hnull : μHE[finrank ℝ T].restrict (T : Set E)
      (closedBall 0 2 ∩ {z | 1 / 4 ≤ infDist z T}) = 0 := by
    rw [restrict_apply hcl.measurableSet]
    refine measure_mono_null (t := ∅) (fun z hz ↦ ?_) measure_empty
    have h1 : 1 / 4 ≤ infDist z (T : Set E) := hz.1.2
    rw [infDist_zero_of_mem hz.2] at h1
    norm_num at h1
  have hlim := h.tendsto_blowUp_apply hcl.measurableSet
    (isBounded_closedBall.subset inter_subset_left) (measure_mono_null hcl.frontier_subset hnull)
  rwa [hnull, mul_zero] at hlim

omit [FiniteDimensional ℝ E] in
/-- If `y` is at distance `d > 0` from `x` and `y - x` is at distance more than `d / 2` from `T`,
then the ball `B_{d/4}(y)` lies in the region near `x` that is far from `T`. -/
private theorem blowUp_ball_le_of_lt_infDist (hyx : y ≠ x)
    (hT : 1 / 2 * dist y x < infDist (y - x) (T : Set E)) :
    μ.blowUp k y (dist y x / 4) (ball 0 1) ≤
      4 ^ k * μ.blowUp k x (dist y x) (closedBall 0 2 ∩ {z | 1 / 4 ≤ infDist z T}) := by
  set d := dist y x
  have hd : 0 < d := dist_pos.2 hyx
  have hcl : IsClosed (closedBall (0 : E) 2 ∩ {z | 1 / 4 ≤ infDist z T}) :=
    isClosed_closedBall.inter (isClosed_le continuous_const (continuous_infDist_pt _))
  have hsub : ball y (d / 4) ⊆
      (fun w ↦ d⁻¹ • (w - x)) ⁻¹' (closedBall 0 2 ∩ {z | 1 / 4 ≤ infDist z T}) := by
    intro w hw
    have hwy : dist w y < d / 4 := hw
    constructor
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hd.le,
        inv_mul_le_iff₀ hd, ← dist_eq_norm]
      linarith [dist_triangle w y x]
    · have h1 : infDist (y - x) (T : Set E) ≤ infDist (w - x) T + dist w y := by
        simpa [dist_comm] using infDist_le_infDist_add_dist (s := (T : Set E)) (x := y - x)
          (y := w - x)
      have h2 : infDist (w - x) (T : Set E) ≤ d * infDist (d⁻¹ • (w - x)) T := by
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨t, ht, hlt⟩ := (infDist_lt_iff ⟨0, T.zero_mem⟩).1
          (lt_add_of_pos_right (infDist (d⁻¹ • (w - x)) (T : Set E)) (div_pos hε hd))
        calc infDist (w - x) (T : Set E) ≤ dist (w - x) (d • t) :=
              infDist_le_dist_of_mem (T.smul_mem d ht)
          _ = d * dist (d⁻¹ • (w - x)) t := by
              rw [← Real.norm_of_nonneg hd.le, ← dist_smul₀, Real.norm_of_nonneg hd.le,
                smul_inv_smul₀ hd.ne']
          _ < d * (infDist (d⁻¹ • (w - x)) (T : Set E) + ε / d) := by gcongr
          _ = _ := by rw [mul_add, mul_div_cancel₀ _ hd.ne']
      rw [mem_ofPred_eq, ← mul_le_mul_iff_right₀ hd]
      linarith
  rw [blowUp_apply_ball (by positivity), mul_one, blowUp_apply hcl.measurableSet, ← mul_assoc,
    ← mul_pow, ENNReal.ofReal_div_of_pos four_pos, ENNReal.inv_div (by simp) (by simp),
    ENNReal.ofReal_ofNat, div_eq_mul_inv]
  gcongr

/-- **The set of points with a `k`-dimensional approximate tangent space is countably
`k`-rectifiable**, for every measure `μ`. -/
theorem countablyRectifiable_setOf_hasApproxTangentSpace (μ : Measure E) (k : ℕ) :
    CountablyRectifiable k {x | ∃ T : Submodule ℝ E, finrank ℝ T = k ∧
      ∃ θ, μ.HasApproxTangentSpace x T θ} := by
  -- Cut the set into countably many parts with a uniform lower bound for the mass of small balls.
  let A (n : ℕ) : Set E := {x | (∃ T : Submodule ℝ E, finrank ℝ T = k ∧
    ∃ θ, μ.HasApproxTangentSpace x T θ) ∧
      ∀ r ∈ Ioo (0 : ℝ) (1 / (n + 1)), (n + 1 : ℝ≥0∞)⁻¹ ≤ μ.blowUp k x r (ball 0 1)}
  suffices hA : ∀ n, CountablyRectifiable k (A n) by
    refine (CountablyRectifiable.iUnion hA).mono ?_
    rintro x ⟨T, rfl, θ, h⟩
    have hlim : (0 : ℝ≥0∞) < θ * volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ T))) 1) :=
      ENNReal.mul_pos (ENNReal.coe_ne_zero.2 h.ne_zero) (measure_ball_pos volume _ one_pos).ne'
    obtain ⟨c, hc0, hc⟩ := exists_between hlim
    obtain ⟨δ, hδ, hδc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (h.tendsto_blowUp_ball.eventually_const_lt hc)
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hc0.ne'
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
    refine mem_iUnion.2 ⟨max m n, ⟨T, rfl, θ, h⟩, fun r hr ↦ ?_⟩
    have hrδ : r < δ := hr.2.trans <| hn.trans_le' <| by
      gcongr
      exact le_max_right m n
    refine le_trans ?_ (show c < _ from hδc ⟨hr.1, hrδ⟩).le
    refine hm.le.trans' (ENNReal.inv_le_inv.2 ?_)
    exact_mod_cast (le_max_left m n).trans (Nat.le_succ _)
  refine fun n ↦ CountablyRectifiable.of_forall_exists_submodule_infDist_sub_le ?_
  rintro x ⟨⟨T, rfl, θ, h⟩, -⟩
  refine ⟨T, inferInstance, le_rfl, 1 / 2, by norm_num, ?_⟩
  have hpos : (0 : ℝ≥0∞) < (n + 1 : ℝ≥0∞)⁻¹ / 4 ^ finrank ℝ T :=
    ENNReal.div_pos (by simp) (by simp)
  obtain ⟨δ, hδ, hδlt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (h.tendsto_blowUp_far.eventually_lt_const hpos)
  refine ⟨min δ (1 / (n + 1)), lt_min hδ (by positivity), fun y hy hyx ↦ ?_⟩
  rcases eq_or_ne y x with rfl | hne
  · simp [infDist_zero_of_mem T.zero_mem]
  have hd : 0 < dist y x := dist_pos.2 hne
  by_contra! hlt
  have h1 := hy.2 (dist y x / 4) ⟨by positivity, by linarith [hyx.trans_le (min_le_right _ _)]⟩
  have h2 := mem_ofPred_eq.mp (hδlt ⟨hd, hyx.trans_le (min_le_left _ _)⟩)
  rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp), mul_comm] at h2
  exact (h1.trans (blowUp_ball_le_of_lt_infDist hne hlt)).not_gt h2

/-- If `μ` has a `k`-dimensional approximate tangent space at `μ`-almost every point, then the set
of points at which it has one is `μHE[k]`-measurable. -/
theorem nullMeasurableSet_setOf_hasApproxTangentSpace
    (h : ∀ᵐ x ∂μ, ∃ T : Submodule ℝ E, finrank ℝ T = k ∧ ∃ θ, μ.HasApproxTangentSpace x T θ) :
    NullMeasurableSet {x | ∃ T : Submodule ℝ E, finrank ℝ T = k ∧
      ∃ θ, μ.HasApproxTangentSpace x T θ} μHE[k] := by
  set Γ := {x | ∃ T : Submodule ℝ E, finrank ℝ T = k ∧ ∃ θ, μ.HasApproxTangentSpace x T θ}
  obtain ⟨S, hS, hSμ, hΓS⟩ := exists_countable_isOpen_measure_lt_top_cover (μ := μ) (s := Γ)
    fun x ⟨_, _, _, hx⟩ ↦ hx.finiteAt_nhds
  -- Up to a null set, `Γ` is the set of points of `⋃₀ S` where the upper density is not zero.
  have hm : MeasurableSet (⋃₀ S ∩ {x | μ.upperDensity k x ≠ 0}) :=
    (isOpen_sUnion fun G hG ↦ (hSμ G hG).1).measurableSet.inter
      (measurable_upperDensity μ k (measurableSet_singleton 0).compl)
  refine hm.nullMeasurableSet.congr ?_
  have hnull : ∀ᵐ x ∂μHE[k], ∀ G ∈ S, x ∈ Γᶜ → x ∈ G → μ.upperDensity k x = 0 := by
    refine (ae_ball_iff hS).2 fun G hG ↦ ?_
    have : IsFiniteMeasure (μ.restrict G) := isFiniteMeasure_restrict.2 (hSμ G hG).2.ne
    have h0 : μ.restrict G Γᶜ = 0 := ae_restrict_of_ae h
    filter_upwards [ae_upperDensity_eq_zero_of_measure_eq_zero (μ.restrict G) k h0]
      with x hx hxΓ hxG
    rw [← upperDensity_restrict ((hSμ G hG).1.mem_nhds hxG), hx hxΓ]
  filter_upwards [hnull] with x hx
  refine ⟨fun ⟨⟨G, hG, hxG⟩, hx0⟩ ↦ ?_, fun hxΓ ↦ ⟨hΓS hxΓ, ?_⟩⟩
  · by_contra hxΓ
    exact hx0 (hx G hG hxΓ hxG)
  · obtain ⟨T, rfl, θ, hT⟩ := hxΓ
    exact hT.hasDensity.upperDensity_eq.trans_ne (ENNReal.coe_ne_zero.2 hT.ne_zero)

/-- **The rectifiability criterion** (Simon, *Lectures on Geometric Measure Theory*, 11.8). If `μ`
has a `k`-dimensional approximate tangent space at `μ`-almost every point, then
`μ = θ μHE[k]⌞Γ`, where `Γ` is the set of points with an approximate tangent space and `θ` is the
`k`-dimensional density of `μ`, which on `Γ` is the multiplicity of the approximate tangent space.
The set `Γ` is countably `k`-rectifiable
(`MeasureTheory.Measure.countablyRectifiable_setOf_hasApproxTangentSpace`) and measurable
(`MeasureTheory.Measure.nullMeasurableSet_setOf_hasApproxTangentSpace`). -/
theorem eq_withDensity_of_ae_hasApproxTangentSpace
    (h : ∀ᵐ x ∂μ, ∃ T : Submodule ℝ E, finrank ℝ T = k ∧ ∃ θ, μ.HasApproxTangentSpace x T θ) :
    μ = (μHE[k].restrict {x | ∃ T : Submodule ℝ E, finrank ℝ T = k ∧
      ∃ θ, μ.HasApproxTangentSpace x T θ}).withDensity (μ.upperDensity k) := by
  refine (countablyRectifiable_setOf_hasApproxTangentSpace μ k).eq_withDensity_upperDensity
    (fun x ⟨_, _, _, hx⟩ ↦ hx.finiteAt_nhds) h ?_
  filter_upwards [h] with x ⟨T, hT, θ, hx⟩
  rw [← hT, hx.hasDensity.upperDensity_eq]
  exact ENNReal.coe_ne_top

end MeasureTheory.Measure
