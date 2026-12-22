/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Sublevel
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmallBalls

/-!
# Riemannian volume of sublevels near an isotropic minimum

At the unique minimum of a function on a compact surface, a positive isotropic Hessian gives
the leading coefficient of the sublevel area. The proof uses quadratic bounds in normal
coordinates and the volume comparison for small geodesic balls.

## References

* [frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
* [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

local instance instIsContinuousRiemannianBundleSublevel :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

variable [CompactSpace M] {f : M → ℝ} {p : M} {a : ℝ}

/-- The area ratio of sublevels near an isotropic minimum lies within the squared
multiplicative margins from the Taylor and Jacobian estimates. -/
private theorem eventually_riemannianVolume_strictSublevel_div_sub_bounds_of_finrank_eq_two
    (hdim : Module.finrank ℝ E = 2) (hf : Continuous f) (hfp : ContMDiffAt I 𝓘(ℝ) 2 f p)
    (hmin : ∀ x, f p ≤ f x) (huniq : ∀ x, f x = f p → x = p) (ha : 0 < a)
    (hhess : ∀ v : TangentSpace I p, hessian I f p v v = a * ‖v‖ ^ 2)
    {b : ℝ} (hb : 1 < b) :
    ∀ᶠ t in 𝓝[>] f p,
      (2 * Real.pi / a) / b ^ 2 ≤ (riemannianVolume I M {x | f x < t}).toReal / (t - f p) ∧
      (riemannianVolume I M {x | f x < t}).toReal / (t - f p) ≤ b ^ 2 * (2 * Real.pi / a) := by
    let c := 2 * Real.pi / a
    let l := a / (2 * b)
    let u := a * b / 2
    have hl : 0 < l := by dsimp [l]; positivity
    have hu : 0 < u := by dsimp [u]; positivity
    have hla : l < a / 2 := by
      apply (div_lt_iff₀ (show 0 < 2 * b by positivity)).mpr
      nlinarith [mul_pos ha (sub_pos.mpr hb)]
    have hau : a / 2 < u := by
      dsimp [u]
      nlinarith [mul_pos ha (sub_pos.mpr hb)]
    have hsub := eventually_ball_subset_strictSublevel_subset_ball_of_hessian_eq_mul_norm_sq
      (I := I) hf hfp hmin huniq hhess hl hla hau
    have hr {k : ℝ} (hk : 0 < k) :
        Tendsto (fun t : ℝ ↦ Real.sqrt ((t - f p) / k)) (𝓝[>] f p) (𝓝[>] 0) := by
      have hc : Continuous (fun t : ℝ ↦ Real.sqrt ((t - f p) / k)) := by fun_prop
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (hc.continuousAt (x := f p)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.sqrt_pos_of_pos (div_pos (sub_pos.mpr ht) hk)
    have hv := eventually_riemannianVolume_ball_toReal_bounds_of_finrank_eq_two (I := I) p hdim hb
    filter_upwards [hsub, (hr hu).eventually hv, (hr hl).eventually hv, self_mem_nhdsWithin]
      with t ht hlow hhigh ht0
    have ht0' : 0 < t - f p := sub_pos.mpr ht0
    have hvolLow :=
      ENNReal.toReal_mono (measure_ne_top (riemannianVolume I M) _) (measure_mono ht.1)
    have hvolHigh :=
      ENNReal.toReal_mono (measure_ne_top (riemannianVolume I M) _) (measure_mono ht.2)
    constructor
    · apply (le_div_iff₀ ht0').mpr
      calc
        c / b ^ 2 * (t - f p) = b⁻¹ * ((Real.sqrt ((t - f p) / u)) ^ 2 * Real.pi) := by
          rw [Real.sq_sqrt (div_nonneg ht0'.le hu.le)]
          dsimp [c, u]
          field_simp
        _ ≤ _ := hlow.1.trans hvolLow
    · apply (div_le_iff₀ ht0').mpr
      calc
        _ ≤ b * ((Real.sqrt ((t - f p) / l)) ^ 2 * Real.pi) := hvolHigh.trans hhigh.2
        _ = b ^ 2 * c * (t - f p) := by
          rw [Real.sq_sqrt (div_nonneg ht0'.le hl.le)]
          dsimp [c, l]
          field_simp

/-- The area of small strict sublevels at a unique minimum with Hessian `a` times the metric,
divided by the excess of the level over the minimum, tends to `2π/a`. -/
theorem tendsto_riemannianVolume_strictSublevel_div_sub_of_finrank_eq_two
    (hdim : Module.finrank ℝ E = 2) (hf : Continuous f) (hfp : ContMDiffAt I 𝓘(ℝ) 2 f p)
    (hmin : ∀ x, f p ≤ f x) (huniq : ∀ x, f x = f p → x = p) (ha : 0 < a)
    (hhess : ∀ v : TangentSpace I p, hessian I f p v v = a * ‖v‖ ^ 2) :
    Tendsto (fun t : ℝ ↦ (riemannianVolume I M {x | f x < t}).toReal / (t - f p))
      (𝓝[>] f p) (𝓝 (2 * Real.pi / a)) := by
  let c := 2 * Real.pi / a
  have hbound {b : ℝ} (hb : 1 < b) :=
    eventually_riemannianVolume_strictSublevel_div_sub_bounds_of_finrank_eq_two
      hdim hf hfp hmin huniq ha hhess hb
  have hleft : ContinuousAt (fun b : ℝ ↦ c / b ^ 2) 1 :=
    continuousAt_const.div (by fun_prop) (by norm_num)
  have hright : ContinuousAt (fun b : ℝ ↦ b ^ 2 * c) 1 := by fun_prop
  have hpos : ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h : ∀ᶠ b in 𝓝[>] (1 : ℝ), x < c / b ^ 2 :=
      (hleft.eventually_const_lt (by simpa using hx)).filter_mono nhdsWithin_le_nhds
    obtain ⟨b, hb, hxb⟩ := (hpos.and h).exists
    exact (hbound hb).mono fun t ht ↦ hxb.trans_le ht.1
  · have h : ∀ᶠ b in 𝓝[>] (1 : ℝ), b ^ 2 * c < x :=
      (hright.eventually_lt_const (by simpa using hx)).filter_mono nhdsWithin_le_nhds
    obtain ⟨b, hb, hbx⟩ := (hpos.and h).exists
    exact (hbound hb).mono fun t ht ↦ ht.2.trans_lt hbx

/-- Removing the minimum from the small sublevel leaves the same area asymptotic. -/
theorem tendsto_riemannianVolume_preimage_Ioo_div_sub_of_finrank_eq_two
    (hdim : Module.finrank ℝ E = 2) (hf : Continuous f) (hfp : ContMDiffAt I 𝓘(ℝ) 2 f p)
    (hmin : ∀ x, f p ≤ f x) (huniq : ∀ x, f x = f p → x = p) (ha : 0 < a)
    (hhess : ∀ v : TangentSpace I p, hessian I f p v v = a * ‖v‖ ^ 2) :
    Tendsto (fun t : ℝ ↦ (riemannianVolume I M (f ⁻¹' Ioo (f p) t)).toReal / (t - f p))
      (𝓝[>] f p) (𝓝 (2 * Real.pi / a)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hset (t : ℝ) : f ⁻¹' Ioo (f p) t = {x | f x < t} \ {p} := by
    ext x
    constructor
    · rintro ⟨hx, hxt⟩
      exact ⟨hxt, fun h ↦ (ne_of_gt hx) (congrArg f h)⟩
    · rintro ⟨hxt, hxp⟩
      exact ⟨(hmin x).lt_of_ne fun h ↦ hxp (huniq x h.symm), hxt⟩
  simpa only [hset, measure_sdiff_null (measure_singleton p)] using
    tendsto_riemannianVolume_strictSublevel_div_sub_of_finrank_eq_two
      hdim hf hfp hmin huniq ha hhess

end TauCeti.Manifold
