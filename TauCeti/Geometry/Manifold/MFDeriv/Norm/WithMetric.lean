/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Norm.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Comparison
import TauCeti.Geometry.Manifold.Measure.Chart.MeasurableMFDeriv.Norm
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Differential norms for comparable Riemannian metrics

Let `g` and `g₂` be Riemannian metrics on `M`, `h` and `h₂` Riemannian metrics on `N`, and let
`Df x : T_xM →L[ℝ] T_{f x}N` be a family of linear maps along `f : M → N`, such as a weak
differential. The metrics are carried by the copies `TauCeti.WithMetric g` of `M` and
`TauCeti.WithMetric h` of `N`, and `Df`, read between these copies, is its composite with the
differentials of `ofWithMetric` and `toWithMetric h`, which are the identities of the model spaces.
Its operator norm at a point is `‖Df‖` for the tangent norms of `g` and `h`
(`TauCeti.norm_toWithMetric_comp_ofWithMetric`).

If `g ≤ a ^ 2 * g₂` and `h₂ ≤ b ^ 2 * h`, then the operator norms compare by `a * b`. If also
`g₂ ≤ a' ^ 2 * g`, then the Riemannian volumes compare by `a' ^ n` with `n = dim M`, and the `Lᵖ`
norms of the operator norms, each for the Riemannian volume of its own source metric, by
`a' ^ (n / p) * (a * b)`, provided that the operator norm for `g₂` and `h₂` is almost everywhere
strongly measurable.

## Main results

* `TauCeti.norm_toWithMetric_comp_ofWithMetric_le`: the pointwise comparison.
* `TauCeti.norm_toWithMetric_comp_ofWithMetric_eq_div_mul`: if `g₂ = a ^ 2 * g` at `x` and
  `h₂ = b ^ 2 * h` at `f x`, then the operator norm is multiplied by `b / a`.
* `TauCeti.eLpNorm_norm_toWithMetric_comp_ofWithMetric_le`: the comparison of `Lᵖ` norms over a
  measurable set. Exchanging the metrics gives the reverse bound.
* `TauCeti.IsChartMeasurableMFDeriv.aestronglyMeasurable_norm_toWithMetric_comp_ofWithMetric`: its
  measurability hypothesis holds for continuous `f` and chart measurable `Df`, in particular for a
  weak differential.
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

open WithMetric

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I 1 M]
  [IsManifold J 1 N] {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} {p : ℝ≥0∞} {n n₂ m m₂ : ℕ∞ω}
  (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
  (g₂ : ContMDiffRiemannianMetric I n₂ E (fun x : M ↦ TangentSpace I x))
  (h : ContMDiffRiemannianMetric J m E' (fun y : N ↦ TangentSpace J y))
  (h₂ : ContMDiffRiemannianMetric J m₂ E' (fun y : N ↦ TangentSpace J y)) {a a' b : ℝ≥0}

/-- The operator norm of `Df`, read between the copies of `M` and `N` carrying `g` and `h`, is
`‖Df‖` for the tangent norms of `g` and `h`. -/
theorem norm_toWithMetric_comp_ofWithMetric (x : WithMetric g) :
    ‖(mfderiv J J (toWithMetric h) (f x.ofWithMetric)).comp
        ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))‖ =
      mfderivNorm g.toRiemannianMetric.seminorm h.toRiemannianMetric.seminorm f Df
        x.ofWithMetric := by
  rw [← Seminorm.opNorm_normSeminorm, mfderivNorm_apply]
  have hg : normSeminorm ℝ (TangentSpace I x) = (g.toRiemannianMetric.seminorm x.ofWithMetric).comp
      (mfderiv I I ofWithMetric x).toLinearMap :=
    Seminorm.ext fun v ↦ (seminorm_mfderiv_ofWithMetric x v).symm
  have hh : normSeminorm ℝ (TangentSpace J (toWithMetric h (f x.ofWithMetric))) =
      (h.toRiemannianMetric.seminorm (f x.ofWithMetric)).comp
        (mfderiv J J ofWithMetric (toWithMetric h (f x.ofWithMetric))).toLinearMap :=
    Seminorm.ext fun w ↦ (seminorm_mfderiv_ofWithMetric _ w).symm
  rw [hg, hh]
  exact Seminorm.opNorm_comp_comp
    (fun v ↦ ⟨mfderiv I I (toWithMetric g) x.ofWithMetric v,
      mfderiv_ofWithMetric_mfderiv_toWithMetric _ v⟩)
    fun v ↦ mfderiv_ofWithMetric_mfderiv_toWithMetric _ _

/-- **Pointwise comparison.** If `g ≤ a ^ 2 * g₂` at `x` and `h₂ ≤ b ^ 2 * h` at `f x`, then the
operator norm of `Df x` for `g₂` and `h₂` is at most `a * b` times that for `g` and `h`. -/
theorem norm_toWithMetric_comp_ofWithMetric_le {x : M}
    (hg : ∀ v : TangentSpace I x, g.inner x v v ≤ (a : ℝ) ^ 2 * g₂.inner x v v)
    (hh : ∀ w : TangentSpace J (f x), h₂.inner (f x) w w ≤ (b : ℝ) ^ 2 * h.inner (f x) w w) :
    ‖(mfderiv J J (toWithMetric h₂) (f x)).comp
        ((Df x).comp (mfderiv I I ofWithMetric (toWithMetric g₂ x)))‖ ≤
      a * b * ‖(mfderiv J J (toWithMetric h) (f x)).comp
        ((Df x).comp (mfderiv I I ofWithMetric (toWithMetric g x)))‖ :=
  (norm_toWithMetric_comp_ofWithMetric (Df := Df) g₂ h₂ (toWithMetric g₂ x)).trans_le <|
    (mfderivNorm_le_mul_mfderivNorm g.isContinuousTangentNorm_seminorm
      h.isContinuousTangentNorm_seminorm (RiemannianMetric.seminorm_le_smul_iff.2 hg)
      (RiemannianMetric.seminorm_le_smul_iff.2 hh)).trans_eq
      (congrArg _ (norm_toWithMetric_comp_ofWithMetric (Df := Df) g h (toWithMetric g x)).symm)

/-- If `g₂ = a² g` on `T_xM` and `h₂ = b² h` on `T_{f x}N`, then the operator norm of `Df` for the
metrics `g₂` and `h₂` is `b / a` times its operator norm for `g` and `h`. -/
theorem norm_toWithMetric_comp_ofWithMetric_eq_div_mul {x : M} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hg : g₂.inner x = a ^ 2 • g.inner x)
    (hh : h₂.inner (f x) = b ^ 2 • h.inner (f x)) :
    ‖(mfderiv J J (toWithMetric h₂) (f x)).comp
        ((Df x).comp (mfderiv I I ofWithMetric (toWithMetric g₂ x)))‖ =
      b / a * ‖(mfderiv J J (toWithMetric h) (f x)).comp
        ((Df x).comp (mfderiv I I ofWithMetric (toWithMetric g x)))‖ := by
  lift a to NNReal using ha.le
  lift b to NNReal using hb.le
  have hg₁ (v : TangentSpace I x) : g₂.inner x v v = (a : ℝ) ^ 2 * g.inner x v v := by simp [hg]
  have hh₁ (w : TangentSpace J (f x)) : h₂.inner (f x) w w = (b : ℝ) ^ 2 * h.inner (f x) w w := by
    simp [hh]
  have h₁ := norm_toWithMetric_comp_ofWithMetric_le (Df := Df) g g₂ h h₂ (a := a⁻¹) (b := b)
    (fun v ↦ by rw [hg₁, NNReal.coe_inv, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 ha.ne')])
    fun w ↦ (hh₁ w).le
  have h₂ := norm_toWithMetric_comp_ofWithMetric_le (Df := Df) g₂ g h₂ h (a := a) (b := b⁻¹)
    (fun v ↦ (hg₁ v).le) fun w ↦ by
      rw [hh₁, NNReal.coe_inv, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hb.ne')]
  refine le_antisymm (h₁.trans_eq (by push_cast; ring)) ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ ha, ← le_div_iff₀' hb]
  refine h₂.trans_eq ?_
  push_cast
  ring

section Volume

variable [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The `Lᵖ` norm over the copy of `s ⊆ M` carrying `g` of the operator norm of `Df` is that over
`s` of `‖Df‖` for the tangent norms of `g` and `h` and the volume of `g` transported to `M`. -/
private theorem eLpNorm_norm_toWithMetric_comp_ofWithMetric {s : Set M} :
    eLpNorm (fun x : WithMetric g ↦ ‖(mfderiv J J (toWithMetric h) (f x.ofWithMetric)).comp
        ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))‖) p
        ((riemannianVolume I (WithMetric g)).restrict (ofWithMetric ⁻¹' s)) =
      eLpNorm (mfderivNorm g.toRiemannianMetric.seminorm h.toRiemannianMetric.seminorm f Df) p
        (((riemannianVolume I (WithMetric g)).map ofWithMetric).restrict s) := by
  rw [(measurableEmbedding_ofWithMetric g).restrict_map,
    (measurableEmbedding_ofWithMetric g).eLpNorm_map_measure]
  exact congrArg (eLpNorm · p _) (funext (norm_toWithMetric_comp_ofWithMetric g h))

/-- **The Riemannian comparison.** On a measurable set `s ⊆ M`, let `g ≤ a ^ 2 * g₂` and
`g₂ ≤ a' ^ 2 * g`, and let `h₂ ≤ b ^ 2 * h` along `f`. Suppose that the operator norm of `Df` for
`g₂` and `h₂` is almost everywhere strongly measurable on `s`, as it is for continuous `f` and chart
measurable `Df` by
`TauCeti.IsChartMeasurableMFDeriv.aestronglyMeasurable_norm_toWithMetric_comp_ofWithMetric`. Then
its `Lᵖ` norm over `s` for the volume of `g₂` is at most `a' ^ (n / p) * (a * b)` times that of the
operator norm for `g` and `h` and the volume of `g`, where `n = dim M`. For `p = ∞` the volume
factor `a' ^ (n / p)` is `1`. -/
theorem eLpNorm_norm_toWithMetric_comp_ofWithMetric_le {s : Set M} (hs : MeasurableSet s)
    (hg : ∀ x ∈ s, ∀ v : TangentSpace I x, g.inner x v v ≤ (a : ℝ) ^ 2 * g₂.inner x v v)
    (hg₂ : ∀ x ∈ s, ∀ v : TangentSpace I x, g₂.inner x v v ≤ (a' : ℝ) ^ 2 * g.inner x v v)
    (hh : ∀ x ∈ s, ∀ w : TangentSpace J (f x),
      h₂.inner (f x) w w ≤ (b : ℝ) ^ 2 * h.inner (f x) w w)
    (hm : AEStronglyMeasurable (fun x : WithMetric g₂ ↦
        ‖(mfderiv J J (toWithMetric h₂) (f x.ofWithMetric)).comp
          ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))‖)
      ((riemannianVolume I (WithMetric g₂)).restrict (ofWithMetric ⁻¹' s))) :
    eLpNorm (fun x : WithMetric g₂ ↦ ‖(mfderiv J J (toWithMetric h₂) (f x.ofWithMetric)).comp
        ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))‖) p
        ((riemannianVolume I (WithMetric g₂)).restrict (ofWithMetric ⁻¹' s)) ≤
      (a' : ℝ≥0∞) ^ (Module.finrank ℝ E / p.toReal) * (a * b) *
        eLpNorm (fun x : WithMetric g ↦ ‖(mfderiv J J (toWithMetric h) (f x.ofWithMetric)).comp
          ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))‖) p
          ((riemannianVolume I (WithMetric g)).restrict (ofWithMetric ⁻¹' s)) := by
  have he := measurableEmbedding_ofWithMetric g₂
  rw [eLpNorm_norm_toWithMetric_comp_ofWithMetric, eLpNorm_norm_toWithMetric_comp_ofWithMetric]
  -- The volumes, transported to `M`, compare by `a' ^ n` on `s`.
  have hvol : ((riemannianVolume I (WithMetric g₂)).map ofWithMetric).restrict s ≤
      ((a' : ℝ≥0∞) ^ Module.finrank ℝ E) •
        ((riemannianVolume I (WithMetric g)).map ofWithMetric).restrict s := by
    refine Measure.le_iff.2 fun t ht ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply ht, Measure.restrict_apply ht,
      he.map_apply, (measurableEmbedding_ofWithMetric g).map_apply, ← ENNReal.ofReal_coe_nnreal]
    exact g.riemannianVolume_preimage_ofWithMetric_le_pow_mul_of_inner_le g₂ (ht.inter hs)
      a'.coe_nonneg fun x hx ↦ hg₂ x hx.2
  have hexp : ((a' : ℝ≥0∞) ^ Module.finrank ℝ E) ^ (1 / p).toReal =
      (a' : ℝ≥0∞) ^ (Module.finrank ℝ E / p.toReal) := by
    rw [← ENNReal.rpow_natCast_mul, one_div, ENNReal.toReal_inv, div_eq_mul_inv]
  rw [← hexp]
  refine eLpNorm_mfderivNorm_le_of_le_smul g.isContinuousTangentNorm_seminorm
    h.isContinuousTangentNorm_seminorm hvol
    (ae_restrict_of_forall_mem hs fun x hx ↦ RiemannianMetric.seminorm_le_smul_iff.2 (hg x hx))
    (ae_restrict_of_forall_mem hs fun x hx ↦ RiemannianMetric.seminorm_le_smul_iff.2 (hh x hx)) ?_
  rw [he.restrict_map, he.aestronglyMeasurable_map_iff]
  exact hm.congr (.of_forall (norm_toWithMetric_comp_ofWithMetric g₂ h₂))

/-- For a continuous map `f` and a chart measurable family `Df` along `f`, such as a weak
differential, the operator norm of `Df` for the metrics `g` and `h` is almost everywhere strongly
measurable for the volume of `g`. -/
theorem IsChartMeasurableMFDeriv.aestronglyMeasurable_norm_toWithMetric_comp_ofWithMetric
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f) :
    AEStronglyMeasurable (fun x : WithMetric g ↦
      ‖(mfderiv J J (toWithMetric h) (f x.ofWithMetric)).comp
        ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))‖)
      (riemannianVolume I (WithMetric g)) :=
  ((measurableEmbedding_ofWithMetric g).aestronglyMeasurable_map_iff.1 <|
    hDf.aestronglyMeasurable_mfderivNorm (isPositiveDensityMeasure_map_ofWithMetric g) hf
      g.isContinuousTangentNorm_seminorm h.isContinuousTangentNorm_seminorm).congr
    (.of_forall fun x ↦ (norm_toWithMetric_comp_ofWithMetric g h x).symm)

end Volume

end TauCeti
