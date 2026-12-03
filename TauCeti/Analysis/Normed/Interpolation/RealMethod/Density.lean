/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Exponent
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Density of the intersection in the real interpolation spaces

Let `(X₀, X₁)` be a compatible couple and `0 < θ < 1`. The intersection `X₀ ∩ X₁` embeds into the
real interpolation space `(X₀, X₁)_{θ,q}` of the `K`-method
(`TauCeti.CompatibleCouple.KMethodSpace.ofInter`). This file describes the closure of its image
(Bergh–Löfström, Theorem 3.4.2(b) and (c)):

* for `q < ∞`, `X₀ ∩ X₁` is dense in `(X₀, X₁)_{θ,q}`
  (`TauCeti.CompatibleCouple.KMethodSpace.denseRange_ofInter`);
* for `q = ∞`, the closure of `X₀ ∩ X₁` in `(X₀, X₁)_{θ,∞}` consists of the `u` with
  `t ^ (-θ) K(t, u) → 0` both as `t → 0` and as `t → ∞`
  (`TauCeti.CompatibleCouple.KMethodSpace.mem_closure_range_ofInter_top_iff`).

For `q < ∞` both limits hold for every element
(`TauCeti.CompatibleCouple.KMethodSpace.tendsto_rpow_neg_mul_kFunctional_nhdsGT_zero`,
`TauCeti.CompatibleCouple.KMethodSpace.tendsto_rpow_neg_mul_kFunctional_atTop`).

## The approximation

Let `u` lie in `(X₀, X₁)_{θ,q}`, and for `s > 0` decompose `u = a₀(s) + a₁(s)` with
`‖a₀(s)‖ + s ‖a₁(s)‖ ≤ 2 K(s, u)`. Since `K(·, u)` is increasing and `K(t, u) / t` is decreasing,
both parts are dominated by `u`:

`K(t, a₀(s)) ≤ 3 K(t, u)`, `K(t, a₁(s)) ≤ 3 K(t, u)` for all `t > 0`,

while `K(t, a₀(s)) ≤ ‖a₀(s)‖ ≤ 2 K(s, u)` and `K(t, a₁(s)) ≤ t ‖a₁(s)‖ ≤ 2 (t / s) K(s, u)`. For
`ε, R > 0` the element `a₁(ε) - a₁(R) = a₀(R) - a₀(ε)` lies in `X₀ ∩ X₁`, and
`u - (a₁(ε) - a₁(R)) = a₀(ε) + a₁(R)`. As `ε → 0` and `R → ∞`, the bound
`t ^ (-θ) K(t, u) ≤ c_{θ,q}⁻¹ ‖u‖_{θ,q}` (`KMethodSpace.rpow_mul_kFunctional_le_norm`) gives
`K(ε, u) → 0` and `K(R, u) / R → 0`, so `K(t, a₀(ε)) → 0` and `K(t, a₁(R)) → 0` for every `t`.

* For `q < ∞`, dominated convergence (`tendsto_kMethodENorm_of_kFunctional_le`, from
  `TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto`) turns this into
  `‖a₀(ε)‖_{θ,q} → 0` and `‖a₁(R)‖_{θ,q} → 0`.
* For `q = ∞`, the two bounds give
  `sup_t t ^ (-θ) K(t, a₀(ε)) ≤ 3 sup_{t < ε'} t ^ (-θ) K(t, u)` for `ε < ε'` and
  `sup_t t ^ (-θ) K(t, a₁(R)) ≤ 3 sup_{t ≥ R} t ^ (-θ) K(t, u)`, which tend to `0` under the two
  limit conditions. Conversely the elements of `X₀ ∩ X₁` satisfy them, since
  `K(t, x) ≤ min 1 t ‖x‖`, and the conditions pass to limits because
  `|t ^ (-θ) K(t, u) - t ^ (-θ) K(t, v)| ≤ ‖u - v‖_{θ,∞}`.

## Main results

* `TauCeti.CompatibleCouple.tendsto_kMethodENorm_of_kFunctional_le`: dominated convergence for
  the `K`-method norm, for finite `q`.
* `TauCeti.CompatibleCouple.KMethodSpace.denseRange_ofInter`: for `q < ∞`, `X₀ ∩ X₁` is dense in
  `(X₀, X₁)_{θ,q}`.
* `TauCeti.CompatibleCouple.KMethodSpace.tendsto_of_mem_closure_range_ofInter`: the limit
  conditions hold on the closure of `X₀ ∩ X₁`, for every `q`.
* `TauCeti.CompatibleCouple.KMethodSpace.mem_closure_range_ofInter_top_iff`: for `q = ∞`, they
  characterize this closure.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §3.4, Theorem 3.4.2(b) and (c).
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {θ s t : ℝ} {q : ℝ≥0∞} {u : C.SumSpace} {x₀ : X₀} {x₁ : X₁}

/-! ### Near-optimal decompositions -/

/-- Every `u` has, for each `s > 0`, a decomposition `u = a₀(s) + a₁(s)` with
`‖a₀(s)‖ + s ‖a₁(s)‖ ≤ 2 K(s, u)`. -/
private theorem exists_decomposition_le_two_mul [T1Space V] (u : C.SumSpace) :
    ∃ (a₀ : ℝ → X₀) (a₁ : ℝ → X₁), (∀ s, 0 < s → C.fstToSum (a₀ s) + C.sndToSum (a₁ s) = u) ∧
      ∀ s, 0 < s → ‖a₀ s‖ + s * ‖a₁ s‖ ≤ 2 * C.kFunctional s u := by
  have (s : ℝ) (hs : 0 < s) :
      ∃ x₀ x₁, C.fstToSum x₀ + C.sndToSum x₁ = u ∧ ‖x₀‖ + s * ‖x₁‖ ≤ 2 * C.kFunctional s u := by
    rcases eq_or_ne u 0 with rfl | hu
    · exact ⟨0, 0, by simp, by simpa using kFunctional_nonneg (C := C) hs.le (u := 0)⟩
    have hK : 0 < C.kFunctional s u :=
      (kFunctional_nonneg hs.le).lt_of_ne' fun h => hu ((kFunctional_eq_zero_iff hs).1 h)
    obtain ⟨x₀, x₁, h, hlt⟩ := (kFunctional_lt_iff hs.le).1 (by linarith :
      C.kFunctional s u < 2 * C.kFunctional s u)
    exact ⟨x₀, x₁, h, hlt.le⟩
  choose! a₀ a₁ ha hle using this
  exact ⟨a₀, a₁, ha, hle⟩

/-- For a decomposition `u = x₀ + x₁` with `‖x₀‖ + s ‖x₁‖ ≤ 2 K(s, u)`, `t ‖x₁‖ ≤ 2 K(t, u)` for
`t ≤ s`. -/
private theorem mul_norm_le_two_mul_kFunctional (ht : 0 < t) (hts : t ≤ s)
    (hx : ‖x₀‖ + s * ‖x₁‖ ≤ 2 * C.kFunctional s u) : t * ‖x₁‖ ≤ 2 * C.kFunctional t u := by
  have hs : 0 < s := ht.trans_le hts
  -- `K(t, u) / t` is decreasing: `t K(s, u) ≤ s K(t, u)`
  have hK := kFunctional_le_max_mul ht hs.le u
  rw [max_eq_right ((one_le_div ht).2 hts), div_mul_eq_mul_div, le_div_iff₀ ht] at hK
  refine le_of_mul_le_mul_left ?_ hs
  nlinarith [mul_le_mul_of_nonneg_left hx ht.le, mul_nonneg ht.le (norm_nonneg x₀)]

/-- The `X₀`-part of a decomposition `u = x₀ + x₁` with `‖x₀‖ + s ‖x₁‖ ≤ 2 K(s, u)` is dominated
by `u`: `K(t, x₀) ≤ 3 K(t, u)` for every `t > 0`. -/
private theorem kFunctional_fstToSum_le_three_mul (ht : 0 < t) (hs : 0 < s)
    (h : C.fstToSum x₀ + C.sndToSum x₁ = u) (hx : ‖x₀‖ + s * ‖x₁‖ ≤ 2 * C.kFunctional s u) :
    C.kFunctional t (C.fstToSum x₀) ≤ 3 * C.kFunctional t u := by
  rcases le_total s t with hst | hts
  · have h₀ := C.kFunctional_fstToSum_le ht.le x₀
    have := kFunctional_mono hs.le hst u
    nlinarith [mul_nonneg hs.le (norm_nonneg x₁), kFunctional_nonneg (C := C) ht.le (u := u)]
  · have hx₀ : C.fstToSum x₀ = u + C.sndToSum (-x₁) := by
      rw [map_neg, ← h]
      abel
    have h₁ := C.kFunctional_sndToSum_le ht.le (-x₁)
    rw [norm_neg] at h₁
    rw [hx₀]
    linarith [kFunctional_add_le ht.le u (C.sndToSum (-x₁)),
      mul_norm_le_two_mul_kFunctional ht hts hx]

/-- The `X₁`-part of a decomposition `u = x₀ + x₁` with `‖x₀‖ + s ‖x₁‖ ≤ 2 K(s, u)` is dominated
by `u`: `K(t, x₁) ≤ 3 K(t, u)` for every `t > 0`. -/
private theorem kFunctional_sndToSum_le_three_mul (ht : 0 < t) (hs : 0 < s)
    (h : C.fstToSum x₀ + C.sndToSum x₁ = u) (hx : ‖x₀‖ + s * ‖x₁‖ ≤ 2 * C.kFunctional s u) :
    C.kFunctional t (C.sndToSum x₁) ≤ 3 * C.kFunctional t u := by
  rcases le_total t s with hts | hst
  · linarith [C.kFunctional_sndToSum_le ht.le x₁, mul_norm_le_two_mul_kFunctional ht hts hx,
      kFunctional_nonneg (C := C) ht.le (u := u)]
  · have hx₁ : C.sndToSum x₁ = u + C.fstToSum (-x₀) := by
      rw [map_neg, ← h]
      abel
    have h₀ := C.kFunctional_fstToSum_le ht.le (-x₀)
    rw [norm_neg] at h₀
    rw [hx₁]
    linarith [kFunctional_add_le ht.le u (C.fstToSum (-x₀)), kFunctional_mono hs.le hst u,
      mul_nonneg hs.le (norm_nonneg x₁)]

/-- The `X₁`-part of a decomposition `u = x₀ + x₁` with `‖x₀‖ + s ‖x₁‖ ≤ 2 K(s, u)` satisfies
`s K(t, x₁) ≤ 2 t K(s, u)`. -/
private theorem mul_kFunctional_sndToSum_le (ht : 0 < t) (hs : 0 < s)
    (hx : ‖x₀‖ + s * ‖x₁‖ ≤ 2 * C.kFunctional s u) :
    s * C.kFunctional t (C.sndToSum x₁) ≤ 2 * t * C.kFunctional s u := by
  nlinarith [mul_le_mul_of_nonneg_left (C.kFunctional_sndToSum_le ht.le x₁) hs.le,
    mul_le_mul_of_nonneg_left hx ht.le, mul_nonneg ht.le (norm_nonneg x₀)]

/-- Two decompositions `u = a₀ + a₁ = b₀ + b₁` give the element `a₁ - b₁ = b₀ - a₀` of the
intersection, and `u - (b₀ - a₀) = a₀ + b₁`. -/
private theorem exists_inter_sub_eq {a₀ b₀ : X₀} {a₁ b₁ : X₁}
    (ha : C.fstToSum a₀ + C.sndToSum a₁ = u) (hb : C.fstToSum b₀ + C.sndToSum b₁ = u) :
    ∃ w : C.inter, u - C.fstToSum (C.interFst w) = C.fstToSum a₀ + C.sndToSum b₁ := by
  have hV : C.embed₀ (b₀ - a₀) = C.embed₁ (a₁ - b₁) := by
    have := congrArg C.sumSpaceEmbed (ha.trans hb.symm)
    simp only [map_add, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum] at this
    rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, ← this, add_comm]
  refine ⟨⟨(b₀ - a₀, a₁ - b₁), C.mem_inter_iff.2 hV⟩, ?_⟩
  rw [interFst_apply, map_sub, ← hb]
  abel

/-- If `t ^ (-θ) K(t, u) ≤ η` for `0 < t ≤ s`, then the `X₀`-part of a decomposition
`u = x₀ + x₁` with `‖x₀‖ + s ‖x₁‖ ≤ 2 K(s, u)` satisfies `t ^ (-θ) K(t, x₀) ≤ 3 η` for all
`t > 0`. -/
private theorem rpow_mul_kFunctional_fstToSum_le (hθ : 0 ≤ θ) (hs : 0 < s) {η : ℝ}
    (h : C.fstToSum x₀ + C.sndToSum x₁ = u) (hx : ‖x₀‖ + s * ‖x₁‖ ≤ 2 * C.kFunctional s u)
    (hη : ∀ t, 0 < t → t ≤ s → t ^ (-θ) * C.kFunctional t u ≤ η) (ht : 0 < t) :
    t ^ (-θ) * C.kFunctional t (C.fstToSum x₀) ≤ 3 * η := by
  have htθ := Real.rpow_nonneg ht.le (-θ)
  rcases le_or_gt t s with hts | hst
  · have := mul_le_mul_of_nonneg_left (kFunctional_fstToSum_le_three_mul ht hs h hx) htθ
    linarith [hη t ht hts]
  · -- for `t > s`, `t ^ (-θ) K(t, x₀) ≤ s ^ (-θ) ‖x₀‖ ≤ 2 s ^ (-θ) K(s, u)`
    have h₁ : C.kFunctional t (C.fstToSum x₀) ≤ 2 * C.kFunctional s u := by
      linarith [C.kFunctional_fstToSum_le ht.le x₀, mul_nonneg hs.le (norm_nonneg x₁)]
    have h₂ : t ^ (-θ) ≤ s ^ (-θ) := Real.rpow_le_rpow_of_nonpos hs hst.le (by linarith)
    have := mul_le_mul h₂ h₁ (kFunctional_nonneg ht.le) (Real.rpow_nonneg hs.le _)
    linarith [hη s hs le_rfl, mul_nonneg (Real.rpow_nonneg hs.le (-θ))
      (kFunctional_nonneg (C := C) hs.le (u := u))]

/-- If `t ^ (-θ) K(t, u) ≤ η` for `t ≥ s`, then the `X₁`-part of a decomposition `u = x₀ + x₁`
with `‖x₀‖ + s ‖x₁‖ ≤ 2 K(s, u)` satisfies `t ^ (-θ) K(t, x₁) ≤ 3 η` for all `t > 0`. -/
private theorem rpow_mul_kFunctional_sndToSum_le (hθ : θ ≤ 1) (hs : 0 < s) {η : ℝ}
    (h : C.fstToSum x₀ + C.sndToSum x₁ = u) (hx : ‖x₀‖ + s * ‖x₁‖ ≤ 2 * C.kFunctional s u)
    (hη : ∀ t, s ≤ t → t ^ (-θ) * C.kFunctional t u ≤ η) (ht : 0 < t) :
    t ^ (-θ) * C.kFunctional t (C.sndToSum x₁) ≤ 3 * η := by
  have htθ := Real.rpow_nonneg ht.le (-θ)
  rcases le_or_gt s t with hst | hts
  · have := mul_le_mul_of_nonneg_left (kFunctional_sndToSum_le_three_mul ht hs h hx) htθ
    linarith [hη t hst]
  · -- for `t < s`, `s t ^ (-θ) K(t, x₁) ≤ 2 t ^ (1 - θ) K(s, u) ≤ 2 s ^ (1 - θ) K(s, u)`
    have hK := kFunctional_nonneg (C := C) hs.le (u := u)
    have hpow : t ^ (-θ) * t ≤ s ^ (-θ) * s := by
      rw [← Real.rpow_add_one ht.ne', ← Real.rpow_add_one hs.ne']
      exact Real.rpow_le_rpow ht.le hts.le (by linarith)
    refine le_of_mul_le_mul_left ?_ hs
    calc s * (t ^ (-θ) * C.kFunctional t (C.sndToSum x₁))
        = t ^ (-θ) * (s * C.kFunctional t (C.sndToSum x₁)) := by ring
      _ ≤ t ^ (-θ) * (2 * t * C.kFunctional s u) :=
          mul_le_mul_of_nonneg_left (mul_kFunctional_sndToSum_le ht hs hx) htθ
      _ = 2 * (t ^ (-θ) * t) * C.kFunctional s u := by ring
      _ ≤ 2 * (s ^ (-θ) * s) * C.kFunctional s u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow two_pos.le) hK
      _ = s * (2 * (s ^ (-θ) * C.kFunctional s u)) := by ring
      _ ≤ s * (3 * η) := mul_le_mul_of_nonneg_left (by
          linarith [hη s le_rfl, mul_nonneg (Real.rpow_nonneg hs.le (-θ)) hK]) hs.le

/-! ### Dominated convergence -/

/-- **Dominated convergence for the `K`-method norm.** For finite `q`, if the `K`-functionals of a
family `v i` are dominated by a constant multiple of that of an element `u` of `(X₀, X₁)_{θ,q}`,
and tend to `0` for every `t > 0`, then `‖v i‖_{θ,q} → 0`. -/
theorem tendsto_kMethodENorm_of_kFunctional_le {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {v : ι → C.SumSpace} {c : ℝ} (hq : q ≠ ∞)
    (hu : C.kMethodENorm θ q u ≠ ∞)
    (hle : ∀ᶠ i in l, ∀ t > 0, C.kFunctional t (v i) ≤ c * C.kFunctional t u)
    (hlim : ∀ t > 0, Tendsto (fun i => C.kFunctional t (v i)) l (𝓝 0)) :
    Tendsto (fun i => C.kMethodENorm θ q (v i)) l (𝓝 0) := by
  -- the weighted `K`-functionals of `v i` are dominated by `c t ^ (-θ) K(t, u)`
  refine (tendsto_eLpNorm_sub_of_ae_tendsto (g := 0)
    (bound := fun t => t ^ (-θ) * C.kFunctional t u) (C := c.toNNReal) hq
    (Eventually.of_forall fun i => aestronglyMeasurable_rpow_neg_mul_kFunctional θ (v i))
    (by rw [memLp_iff, ← kMethodENorm_def]; exact hu.lt_top) (hle.mono fun i hi => ?_) ?_).congr
    fun i => by rw [sub_zero, kMethodENorm_def]
  · filter_upwards [ae_pos_multHaar] with t ht
    have hKt := kFunctional_nonneg (C := C) ht.le (u := u)
    have htθ := Real.rpow_nonneg ht.le (-θ)
    rw [Pi.zero_apply, sub_zero, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      Real.norm_of_nonneg (mul_nonneg htθ (kFunctional_nonneg ht.le)),
      Real.norm_of_nonneg (mul_nonneg htθ hKt), Real.coe_toNNReal']
    refine ENNReal.ofReal_le_ofReal ?_
    calc t ^ (-θ) * C.kFunctional t (v i) ≤ t ^ (-θ) * (c * C.kFunctional t u) :=
          mul_le_mul_of_nonneg_left (hi t ht) htθ
      _ ≤ max c 0 * (t ^ (-θ) * C.kFunctional t u) := by
          nlinarith [le_max_left c 0, mul_nonneg htθ hKt]
  · filter_upwards [ae_pos_multHaar] with t ht
    simpa only [mul_zero, Pi.zero_apply] using (hlim t ht).const_mul (t ^ (-θ))

/-! ### The limits at `0` and `∞` on the intersection -/

/-- For `α > 0`, `s ^ α → 0` as `s → 0⁺`. -/
private theorem tendsto_rpow_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s : ℝ => s ^ α) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hα

/-- For `x ∈ X₀ ∩ X₁` and `θ < 1`, `t ^ (-θ) K(t, x) → 0` as `t → 0`. -/
private theorem tendsto_rpow_neg_mul_kFunctional_interFst_nhdsGT_zero (hθ : θ < 1)
    (x : C.inter) :
    Tendsto (fun t => t ^ (-θ) * C.kFunctional t (C.fstToSum (C.interFst x))) (𝓝[>] 0)
      (𝓝 0) := by
  have h' := (tendsto_rpow_nhdsGT_zero (sub_pos.2 hθ)).mul_const ‖x‖
  rw [zero_mul] at h'
  refine squeeze_zero' ?_ ?_ h'
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (kFunctional_nonneg ht.le)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    calc t ^ (-θ) * C.kFunctional t (C.fstToSum (C.interFst x))
        ≤ t ^ (-θ) * (min 1 t * ‖x‖) :=
          mul_le_mul_of_nonneg_left (kFunctional_fstToSum_interFst_le ht.le x)
            (Real.rpow_nonneg ht.le _)
      _ ≤ t ^ (-θ) * (t * ‖x‖) := by gcongr; exact min_le_right _ _
      _ = t ^ (1 - θ) * ‖x‖ := by rw [← neg_add_eq_sub, Real.rpow_add_one ht.ne', mul_assoc]

/-- For `x ∈ X₀ ∩ X₁` and `θ > 0`, `t ^ (-θ) K(t, x) → 0` as `t → ∞`. -/
private theorem tendsto_rpow_neg_mul_kFunctional_interFst_atTop (hθ : 0 < θ) (x : C.inter) :
    Tendsto (fun t => t ^ (-θ) * C.kFunctional t (C.fstToSum (C.interFst x))) atTop (𝓝 0) := by
  have h' := (tendsto_rpow_neg_atTop hθ).mul_const ‖x‖
  rw [zero_mul] at h'
  refine squeeze_zero' ?_ ?_ h'
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (kFunctional_nonneg ht.le)
  · filter_upwards [eventually_gt_atTop 0] with t ht
    calc t ^ (-θ) * C.kFunctional t (C.fstToSum (C.interFst x))
        ≤ t ^ (-θ) * (min 1 t * ‖x‖) :=
          mul_le_mul_of_nonneg_left (kFunctional_fstToSum_interFst_le ht.le x)
            (Real.rpow_nonneg ht.le _)
      _ ≤ t ^ (-θ) * (1 * ‖x‖) := by gcongr; exact min_le_left _ _
      _ = t ^ (-θ) * ‖x‖ := by rw [one_mul]

namespace KMethodSpace

variable [T1Space V] [Fact (1 ≤ q)]

/-- Comparison of the weighted `K`-functionals of two elements:
`t ^ (-θ) K(t, u) ≤ t ^ (-θ) K(t, v) + c_{θ,q}⁻¹ ‖u - v‖_{θ,q}`. -/
private theorem rpow_mul_kFunctional_le_add (u v : C.KMethodSpace θ q) (ht : 0 < t) :
    t ^ (-θ) * C.kFunctional t (toSumₗ u) ≤
      t ^ (-θ) * C.kFunctional t (toSumₗ v) + (kMethodConst θ q).toReal⁻¹ * ‖u - v‖ := by
  have h₁ := kFunctional_add_le ht.le (toSumₗ v) (toSumₗ u - toSumₗ v)
  rw [add_sub_cancel] at h₁
  have h₂ := rpow_mul_kFunctional_le_norm (u - v) ht
  rw [map_sub] at h₂
  have := mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg ht.le (-θ))
  linarith

/-- A limit condition `t ^ (-θ) K(t, x) → 0` along a filter of positive parameters, satisfied by
the elements of `X₀ ∩ X₁`, passes to the closure of `X₀ ∩ X₁` in `(X₀, X₁)_{θ,q}`. -/
private theorem tendsto_of_mem_closure {l : Filter ℝ} (hl : ∀ᶠ t in l, 0 < t)
    (hθ : θ ∈ Ioo 0 1) {u : C.KMethodSpace θ q}
    (hu : u ∈ closure (range (ofInter θ q hθ)))
    (hx : ∀ x : C.inter,
      Tendsto (fun t => t ^ (-θ) * C.kFunctional t (C.fstToSum (C.interFst x))) l (𝓝 0)) :
    Tendsto (fun t => t ^ (-θ) * C.kFunctional t (toSumₗ u)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set c := (kMethodConst θ q).toReal⁻¹
  have hc : 0 ≤ c := inv_nonneg.2 ENNReal.toReal_nonneg
  obtain ⟨_, ⟨x, rfl⟩, hxu⟩ := Metric.mem_closure_iff.1 hu (η / 2 / (c + 1)) (by positivity)
  filter_upwards [hl, Metric.tendsto_nhds.1 (hx x) (η / 2) (half_pos hη)] with t ht hxt
  rw [Real.dist_eq, sub_zero] at hxt ⊢
  have h := rpow_mul_kFunctional_le_add u (ofInter θ q hθ x) ht
  rw [toSumₗ_ofInter] at h
  rw [dist_eq_norm] at hxu
  have hcu : c * ‖u - ofInter θ q hθ x‖ ≤ η / 2 :=
    calc c * ‖u - ofInter θ q hθ x‖ ≤ (c + 1) * (η / 2 / (c + 1)) :=
          mul_le_mul (by linarith) hxu.le (norm_nonneg _) (by linarith)
      _ = η / 2 := mul_div_cancel₀ _ (by linarith)
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (kFunctional_nonneg ht.le))]
  linarith [(abs_lt.1 hxt).2]

/-- On the closure of `X₀ ∩ X₁` in `(X₀, X₁)_{θ,q}`, `t ^ (-θ) K(t, u) → 0` both as `t → 0` and
as `t → ∞`. For `q = ∞` these conditions characterize the closure
(`mem_closure_range_ofInter_top_iff`); for `q < ∞` the closure is the whole space
(`denseRange_ofInter`). -/
theorem tendsto_of_mem_closure_range_ofInter (hθ : θ ∈ Ioo 0 1) {u : C.KMethodSpace θ q}
    (hu : u ∈ closure (range (ofInter θ q hθ))) :
    Tendsto (fun t => t ^ (-θ) * C.kFunctional t (toSumₗ u)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => t ^ (-θ) * C.kFunctional t (toSumₗ u)) atTop (𝓝 0) :=
  ⟨tendsto_of_mem_closure self_mem_nhdsWithin hθ hu
      (tendsto_rpow_neg_mul_kFunctional_interFst_nhdsGT_zero hθ.2),
    tendsto_of_mem_closure (eventually_gt_atTop 0) hθ hu
      (tendsto_rpow_neg_mul_kFunctional_interFst_atTop hθ.1)⟩

/-- `K(s, u) ≤ s ^ θ c_{θ,q}⁻¹ ‖u‖_{θ,q}`. -/
private theorem kFunctional_le_rpow_mul (u : C.KMethodSpace θ q) (hs : 0 < s) :
    C.kFunctional s (toSumₗ u) ≤ s ^ θ * ((kMethodConst θ q).toReal⁻¹ * ‖u‖) := by
  have h := rpow_mul_kFunctional_le_norm u hs
  rwa [Real.rpow_neg hs.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hs θ)] at h

/-- For finite `q`, the `X₀`-parts of near-optimal decompositions of `u` at `s` tend to `0` in
`(X₀, X₁)_{θ,q}` as `s → 0`. -/
private theorem tendsto_kMethodENorm_fstToSum_nhdsGT_zero (hθ : 0 < θ) (hq : q ≠ ∞)
    (u : C.KMethodSpace θ q) {a₀ : ℝ → X₀} {a₁ : ℝ → X₁}
    (ha : ∀ s, 0 < s → C.fstToSum (a₀ s) + C.sndToSum (a₁ s) = toSumₗ u)
    (hle : ∀ s, 0 < s → ‖a₀ s‖ + s * ‖a₁ s‖ ≤ 2 * C.kFunctional s (toSumₗ u)) :
    Tendsto (fun s => C.kMethodENorm θ q (C.fstToSum (a₀ s))) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_kMethodENorm_of_kFunctional_le (c := 3) hq
    (mem_kMethod_iff.1 (toSumₗ_mem u)).ne ?_ fun t ht => ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) t ht
    exact kFunctional_fstToSum_le_three_mul ht hs (ha s hs) (hle s hs)
  · -- `K(t, a₀(s)) ≤ ‖a₀(s)‖ ≤ 2 K(s, u) ≤ 2 s ^ θ c_{θ,q}⁻¹ ‖u‖_{θ,q}`
    have hg := ((tendsto_rpow_nhdsGT_zero hθ).mul_const
      ((kMethodConst θ q).toReal⁻¹ * ‖u‖)).const_mul 2
    rw [zero_mul, mul_zero] at hg
    refine squeeze_zero' (Eventually.of_forall fun s => kFunctional_nonneg ht.le) ?_ hg
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    linarith [C.kFunctional_fstToSum_le ht.le (a₀ s), kFunctional_le_rpow_mul u hs,
      hle s hs, mul_nonneg hs.le (norm_nonneg (a₁ s))]

/-- For finite `q`, the `X₁`-parts of near-optimal decompositions of `u` at `s` tend to `0` in
`(X₀, X₁)_{θ,q}` as `s → ∞`. -/
private theorem tendsto_kMethodENorm_sndToSum_atTop (hθ : θ < 1) (hq : q ≠ ∞)
    (u : C.KMethodSpace θ q) {a₀ : ℝ → X₀} {a₁ : ℝ → X₁}
    (ha : ∀ s, 0 < s → C.fstToSum (a₀ s) + C.sndToSum (a₁ s) = toSumₗ u)
    (hle : ∀ s, 0 < s → ‖a₀ s‖ + s * ‖a₁ s‖ ≤ 2 * C.kFunctional s (toSumₗ u)) :
    Tendsto (fun s => C.kMethodENorm θ q (C.sndToSum (a₁ s))) atTop (𝓝 0) := by
  set M := (kMethodConst θ q).toReal⁻¹ * ‖u‖
  refine tendsto_kMethodENorm_of_kFunctional_le (c := 3) hq
    (mem_kMethod_iff.1 (toSumₗ_mem u)).ne ?_ fun t ht => ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs t ht
    exact kFunctional_sndToSum_le_three_mul ht hs (ha s hs) (hle s hs)
  · -- `s K(t, a₁(s)) ≤ 2 t K(s, u) ≤ 2 t s ^ θ M`, and `s ^ (θ - 1) → 0`
    have hg := ((tendsto_rpow_neg_atTop (sub_pos.2 hθ)).mul_const M).const_mul (2 * t)
    rw [zero_mul, mul_zero] at hg
    refine squeeze_zero' (Eventually.of_forall fun s => kFunctional_nonneg ht.le) ?_ hg
    filter_upwards [eventually_gt_atTop 0] with s hs
    have hsθ : s ^ θ = s * s ^ (-(1 - θ)) := by
      have := Real.rpow_add hs 1 (-(1 - θ))
      rwa [Real.rpow_one, show (1 : ℝ) + -(1 - θ) = θ by ring] at this
    refine le_of_mul_le_mul_left ?_ hs
    calc s * C.kFunctional t (C.sndToSum (a₁ s)) ≤ 2 * t * C.kFunctional s (toSumₗ u) :=
          mul_kFunctional_sndToSum_le ht hs (hle s hs)
      _ ≤ 2 * t * (s ^ θ * M) :=
          mul_le_mul_of_nonneg_left (kFunctional_le_rpow_mul u hs) (by positivity)
      _ = s * (2 * t * (s ^ (-(1 - θ)) * M)) := by rw [hsθ]; ring

/-- **Density of the intersection** (Bergh–Löfström, Theorem 3.4.2(b)). For `0 < θ < 1` and
`q < ∞`, `X₀ ∩ X₁` is dense in the real interpolation space `(X₀, X₁)_{θ,q}`. -/
theorem denseRange_ofInter (hθ : θ ∈ Ioo 0 1) (hq : q ≠ ∞) :
    DenseRange (ofInter θ q hθ : C.inter → C.KMethodSpace θ q) := by
  intro u
  obtain ⟨a₀, a₁, ha, hle⟩ := exists_decomposition_le_two_mul (toSumₗ u)
  have h₀ := tendsto_kMethodENorm_fstToSum_nhdsGT_zero hθ.1 hq u ha hle
  have h₁ := tendsto_kMethodENorm_sndToSum_atTop hθ.2 hq u ha hle
  -- `u - (a₁(ε) - a₁(R)) = a₀(ε) + a₁(R)` is small for small `ε` and large `R`
  refine Metric.mem_closure_iff.2 fun δ hδ => ?_
  have hδ' : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.2 (half_pos hδ)
  obtain ⟨ε, hεδ, hε⟩ := ((h₀.eventually (gt_mem_nhds hδ')).and self_mem_nhdsWithin).exists
  obtain ⟨R, hRδ, hR⟩ := ((h₁.eventually (gt_mem_nhds hδ')).and (eventually_gt_atTop 0)).exists
  obtain ⟨w, hw⟩ := exists_inter_sub_eq (ha ε hε) (ha R hR)
  refine ⟨ofInter θ q hθ w, mem_range_self w, ?_⟩
  rw [dist_eq_norm, norm_def, map_sub, toSumₗ_ofInter, hw]
  refine ENNReal.toReal_lt_of_lt_ofReal ?_
  calc C.kMethodENorm θ q (C.fstToSum (a₀ ε) + C.sndToSum (a₁ R))
      ≤ C.kMethodENorm θ q (C.fstToSum (a₀ ε)) + C.kMethodENorm θ q (C.sndToSum (a₁ R)) :=
        kMethodENorm_add_le Fact.out _ _
    _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hεδ hRδ
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

/-- **The closure of the intersection for `q = ∞`** (Bergh–Löfström, Theorem 3.4.2(c)). For
`0 < θ < 1`, an element `u` of `(X₀, X₁)_{θ,∞}` lies in the closure of `X₀ ∩ X₁` exactly when
`t ^ (-θ) K(t, u) → 0` both as `t → 0` and as `t → ∞`. -/
theorem mem_closure_range_ofInter_top_iff (hθ : θ ∈ Ioo 0 1) {u : C.KMethodSpace θ ∞} :
    u ∈ closure (range (ofInter θ ∞ hθ)) ↔
      Tendsto (fun t => t ^ (-θ) * C.kFunctional t (toSumₗ u)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun t => t ^ (-θ) * C.kFunctional t (toSumₗ u)) atTop (𝓝 0) := by
  refine ⟨tendsto_of_mem_closure_range_ofInter hθ, fun ⟨hlim₀, hlim₁⟩ => ?_⟩
  refine Metric.mem_closure_iff.2 fun δ hδ => ?_
  have hη : 0 < δ / 7 := by positivity
  -- `t ^ (-θ) K(t, u) ≤ δ / 7` on `(0, ε]` and on `[R, ∞)`
  obtain ⟨ε₀, hε₀, hsmall⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim₀ (δ / 7) hη
  obtain ⟨R₀, hlarge⟩ := Metric.tendsto_atTop.1 hlim₁ (δ / 7) hη
  have hε : 0 < ε₀ / 2 := half_pos hε₀
  have hR : 0 < max R₀ 1 := lt_max_of_lt_right one_pos
  have hf₀ (t : ℝ) (ht : 0 < t) (htε : t ≤ ε₀ / 2) :
      t ^ (-θ) * C.kFunctional t (toSumₗ u) ≤ δ / 7 := by
    have := hsmall (mem_Ioi.2 ht) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith [half_lt_self hε₀])
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hf₁ (t : ℝ) (ht : max R₀ 1 ≤ t) : t ^ (-θ) * C.kFunctional t (toSumₗ u) ≤ δ / 7 := by
    have := hlarge t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  -- the approximant `a₁(ε) - a₁(R)` from the intersection
  obtain ⟨a₀, a₁, ha, hle⟩ := exists_decomposition_le_two_mul (toSumₗ u)
  obtain ⟨w, hw⟩ := exists_inter_sub_eq (ha _ hε) (ha _ hR)
  refine ⟨ofInter θ ∞ hθ w, mem_range_self w, ?_⟩
  rw [dist_eq_norm, norm_def, map_sub, toSumₗ_ofInter, hw]
  have hbound : C.kMethodENorm θ ∞ (C.fstToSum (a₀ (ε₀ / 2)) + C.sndToSum (a₁ (max R₀ 1))) ≤
      ENNReal.ofReal (6 * (δ / 7)) := by
    rw [kMethodENorm_def, eLpNorm_exponent_top (aestronglyMeasurable_rpow_neg_mul_kFunctional θ _)]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_pos_multHaar] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (kFunctional_nonneg ht.le))]
    have := mul_le_mul_of_nonneg_left (kFunctional_add_le ht.le (C.fstToSum (a₀ (ε₀ / 2)))
      (C.sndToSum (a₁ (max R₀ 1)))) (Real.rpow_nonneg ht.le (-θ))
    linarith [rpow_mul_kFunctional_fstToSum_le hθ.1.le hε (ha _ hε) (hle _ hε) hf₀ ht,
      rpow_mul_kFunctional_sndToSum_le hθ.2.le hR (ha _ hR) (hle _ hR) hf₁ ht]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hbound).trans_lt (by linarith)

/-- For `0 < θ < 1` and `q < ∞`, every `u ∈ (X₀, X₁)_{θ,q}` satisfies `t ^ (-θ) K(t, u) → 0` as
`t → 0`. -/
theorem tendsto_rpow_neg_mul_kFunctional_nhdsGT_zero (hθ : θ ∈ Ioo 0 1) (hq : q ≠ ∞)
    (u : C.KMethodSpace θ q) :
    Tendsto (fun t => t ^ (-θ) * C.kFunctional t (toSumₗ u)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_of_mem_closure_range_ofInter hθ (denseRange_ofInter hθ hq u)).1

/-- For `0 < θ < 1` and `q < ∞`, every `u ∈ (X₀, X₁)_{θ,q}` satisfies `t ^ (-θ) K(t, u) → 0` as
`t → ∞`. -/
theorem tendsto_rpow_neg_mul_kFunctional_atTop (hθ : θ ∈ Ioo 0 1) (hq : q ≠ ∞)
    (u : C.KMethodSpace θ q) :
    Tendsto (fun t => t ^ (-θ) * C.kFunctional t (toSumₗ u)) atTop (𝓝 0) :=
  (tendsto_of_mem_closure_range_ofInter hθ (denseRange_ofInter hθ hq u)).2

end KMethodSpace

end TauCeti.CompatibleCouple
