/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.FormCurrent
public import TauCeti.Geometry.Manifold.Current.Mass
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure

/-!
# The mass of the current of a form on a Riemannian manifold

Let `M` be a manifold of dimension `j + l` oriented by `o`, with a continuous Riemannian metric,
and let `F` be a continuous `j`-form on `M`. The current `[F] ζ = ∫_M F ∧ ζ` of `F`
(`TauCeti.Manifold.Orientation.formCurrent`) has mass controlled by the `L¹` norm of `F` against
the Riemannian volume measure:

`localMass [F] U ≤ (j + l).choose j ∫_U ‖F‖ d(vol_g)`

for every set `U` (`TauCeti.Manifold.Orientation.localMass_formCurrent_le`), and in particular
`mass [F] ≤ (j + l).choose j ∫_M ‖F‖ d(vol_g)`
(`TauCeti.Manifold.Orientation.mass_formCurrent_le`). The pointwise norm `‖F x‖` is the comass,
the operator norm of `F x` on the Riemannian tangent space, which is also the norm in which the
mass of a current tests its forms (`TauCeti.Current.mass`). The current of a continuous form
therefore has locally finite mass
(`TauCeti.Manifold.Orientation.hasLocallyFiniteMass_formCurrent`).

A uniform bound on `∫_M ‖F‖ d(vol_g)` for a family of forms thus bounds the masses of their
currents uniformly. This is how the mass of the curvature currents `(2π)⁻¹ [i F_A]` of Taubes's
large-parameter Seiberg–Witten solutions on a closed four-manifold is bounded independently of the
parameter, from integral bounds on the curvature. The Euclidean counterpart, for forms on an open
subset of an oriented vector space and any additive Haar measure, is
`Orientation.exists_localMass_formCurrent_le`.

**Proof.** For a test form `ζ` the top form `F ∧ ζ` is continuous, so it is `f vol` for the
continuous function `f = ⋆(F ∧ ζ)`, where `vol` is the Riemannian volume form of `o`
(`TauCeti.riemannianVolumeForm`,
`TauCeti.IsSmoothForm.exists_continuous_eq_smul_riemannianVolumeForm`). Its integral is
`∫ f d(vol_g)` (`TauCeti.integralTopForm_smul_riemannianVolumeForm`). On an orthonormal basis `b`,
where `|vol b| = 1`, `|f| = |(F ∧ ζ) b| ≤ ‖F ∧ ζ‖ ≤ (j + l).choose j ‖F‖ ‖ζ‖`
(`TauCeti.abs_le_norm_smul_riemannianVolumeForm`), and `‖ζ‖ ≤ 1` for the tests of the mass, while
`f` vanishes off the support of `ζ`.

In terms of the Hodge star, `F ∧ ζ = ⟪ζ, ⋆F⟫ vol`, so
`[F] ζ = ∫_M ⟪ζ, ⋆F⟫ d(vol_g)` (`TauCeti.Manifold.Orientation.formCurrent_apply_eq_integral_inner`).

## Main results

* `TauCeti.Manifold.Orientation.localMass_formCurrent_le`:
  `localMass [F] U ≤ (j + l).choose j ∫_U ‖F‖ d(vol_g)`.
* `TauCeti.Manifold.Orientation.localMass_formCurrent_le_of_norm_le`: if `‖F‖ ≤ A δ + K`, then
  `localMass [F] U ≤ (j + l).choose j (A ∫_U δ + K Vol(U))`.
* `TauCeti.Manifold.Orientation.mass_formCurrent_le`:
  `mass [F] ≤ (j + l).choose j ∫_M ‖F‖ d(vol_g)`.
* `TauCeti.Manifold.Orientation.hasLocallyFiniteMass_formCurrent`: the current of a continuous
  form has locally finite mass.
* `TauCeti.Manifold.Orientation.formCurrent_apply_eq_integral_inner`:
  `[F] ζ = ∫_M ⟪ζ, ⋆F⟫ d(vol_g)`.

## References

* H. Federer, *Geometric Measure Theory*, Springer, 1969, §4.1.7.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, (5.3).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

namespace TauCeti

namespace Manifold.Orientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {j l : ℕ}

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  (o : Manifold.Orientation I M (Fin (j + l))) {F : RoughForm I M ℝ j}

section Measurable

variable [MeasurableSpace M] [BorelSpace M]

/-- **The local mass of the current of a form.** On a manifold of dimension `j + l` oriented by
`o`, with a continuous Riemannian metric, the current `[F] ζ = ∫_M F ∧ ζ` of a continuous `j`-form
`F` satisfies `localMass [F] U ≤ (j + l).choose j ∫_U ‖F‖ d(vol_g)` for every set `U`, where
`‖F x‖` is the comass of `F x`. -/
theorem localMass_formCurrent_le (hF : IsSmoothForm I 0 F) (U : Set M) :
    Current.localMass (o.formCurrent F) U ≤
      (j + l).choose j * ∫⁻ x in U, ‖F x‖ₑ ∂riemannianVolume I M := by
  refine Current.localMass_le_iff.2 fun s hsU hs ↦ ?_
  let K := closure {x | s x ≠ 0}
  set C : ℝ≥0∞ := ((j + l).choose j : ℝ≥0∞)
  have hζ : IsSmoothForm I 0 ⇑(TestForm.formEquiv s) := s.isSmoothForm_formEquiv.of_le bot_le
  obtain ⟨f, hfc, hf⟩ := (hF.wedge hζ).exists_continuous_eq_smul_riemannianVolumeForm o
  -- Pointwise, `|f| ≤ (j + l).choose j ‖F‖ ‖ζ‖`, the comass bound for `F ∧ ζ = f vol`.
  have hpt (x : M) : |f x| ≤ (j + l).choose j * ‖F x‖ * ‖TestForm.formEquiv s x‖ := by
    refine (abs_le_norm_smul_riemannianVolumeForm o x (f x)).trans ?_
    rw [← congrFun hf x, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      ← ContinuousAlternatingMap.wedge_def]
    exact ContinuousAlternatingMap.norm_wedge_le _ _
  have hzero (x : M) (hx : x ∉ K) : f x = 0 := by
    have h := hpt x
    rwa [TestForm.norm_formEquiv_eq_zero (Bundle.apply_eq_zero_of_notMem_closure hx), mul_zero,
      abs_nonpos_iff] at h
  have hind (x : M) : ‖f x‖ₑ ≤ K.indicator (fun x ↦ C * ‖F x‖ₑ) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
      have hC : C = ENNReal.ofReal ((j + l).choose j) := by simp [C]
      rw [hC, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((hpt x).trans ?_)
      exact mul_le_of_le_one_right (by positivity) (hs x)
    · simp [indicator_of_notMem hx, hzero x hx]
  rw [formCurrent_apply o ((isSmoothForm_def 0 F).1 hF).continuous, hf,
    integralTopForm_smul_riemannianVolumeForm o hfc
      (HasCompactSupport.intro s.isCompact_tsupport hzero)]
  calc ‖∫ x, f x ∂riemannianVolume I M‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂riemannianVolume I M :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, K.indicator (fun x ↦ C * ‖F x‖ₑ) x ∂riemannianVolume I M := lintegral_mono hind
    _ = ∫⁻ x in K, C * ‖F x‖ₑ ∂riemannianVolume I M :=
        lintegral_indicator isClosed_closure.measurableSet _
    _ ≤ ∫⁻ x in U, C * ‖F x‖ₑ ∂riemannianVolume I M := lintegral_mono_set hsU
    _ = C * ∫⁻ x in U, ‖F x‖ₑ ∂riemannianVolume I M :=
        lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)

/-- **The local mass of the current of a form with a pointwise bound.** On a manifold of dimension
`j + l` oriented by `o`, with a continuous Riemannian metric, let `F` be a continuous `j`-form with
`‖F x‖ ≤ A δ x + K` at every point, where `A ≥ 0`. Then the local mass of `[F]` on every set `U` is
at most `(j + l).choose j (A ∫_U δ⁺ + K⁺ Vol(U))`. No regularity of `δ` is assumed. -/
theorem localMass_formCurrent_le_of_norm_le (hF : IsSmoothForm I 0 F) {δ : M → ℝ} {A K : ℝ}
    (hA : 0 ≤ A) (hle : ∀ x, ‖F x‖ ≤ A * δ x + K) (U : Set M) :
    Current.localMass (o.formCurrent F) U ≤ (j + l).choose j *
      (ENNReal.ofReal A * (riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (δ x)) U +
        ENNReal.ofReal K * riemannianVolume I M U) := by
  refine (o.localMass_formCurrent_le hF U).trans ?_
  gcongr
  rw [withDensity_apply' _ U, ← setLIntegral_const,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono fun x ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hA]
  exact (ENNReal.ofReal_le_ofReal (hle x)).trans ENNReal.ofReal_add_le

/-- **The mass of the current of a form.** On a manifold of dimension `j + l` oriented by `o`,
with a continuous Riemannian metric, the current `[F] ζ = ∫_M F ∧ ζ` of a continuous `j`-form `F`
satisfies `mass [F] ≤ (j + l).choose j ∫_M ‖F‖ d(vol_g)`, where `‖F x‖` is the comass of
`F x`. -/
theorem mass_formCurrent_le (hF : IsSmoothForm I 0 F) :
    Current.mass (o.formCurrent F) ≤
      (j + l).choose j * ∫⁻ x, ‖F x‖ₑ ∂riemannianVolume I M := by
  simpa [Current.localMass_univ] using o.localMass_formCurrent_le hF univ

/-- **The current of a form as an integral of inner products.** On a manifold of dimension `j + l`
oriented by `o`, with a continuous Riemannian metric, the current of a continuous `j`-form `F` is
`[F] ζ = ∫_M ⟪ζ, ⋆F⟫ d(vol_g)`. -/
theorem formCurrent_apply_eq_integral_inner (hF : IsSmoothForm I 0 F) (ζ : TestForm I M l) :
    o.formCurrent F ζ = ∫ x, ⟪(alternatingFormEquiv (TangentSpace I x) l).symm
      (TestForm.formEquiv ζ x), (alternatingFormEquiv (TangentSpace I x) l).symm
        (RoughForm.hodgeStar o rfl F x)⟫ ∂riemannianVolume I M := by
  have hζ : IsSmoothForm I 0 ⇑(TestForm.formEquiv ζ) := ζ.isSmoothForm_formEquiv.of_le bot_le
  have hwedge : F.wedge ⇑(TestForm.formEquiv ζ) = fun x ↦ alternatingFormInner (TangentSpace I x) l
      (TestForm.formEquiv ζ x) (RoughForm.hodgeStar o rfl F x) • riemannianVolumeForm o x := by
    funext x
    ext v
    rw [RoughForm.wedge_apply_eq_alternatingFormInner_hodgeStar o, _root_.smul_apply, smul_eq_mul]
  simp only [← alternatingFormInner_apply]
  rw [formCurrent_apply o ((isSmoothForm_def 0 F).1 hF).continuous, hwedge,
    integralTopForm_smul_riemannianVolumeForm o
      (hF.continuous_alternatingFormInner_hodgeStar o rfl hζ)
      (HasCompactSupport.intro ζ.isCompact_tsupport fun x hx ↦ ?_)]
  rw [TestForm.formEquiv_eq_zero_of_notMem_tsupport hx, alternatingFormInner_apply, map_zero,
    inner_zero_left]

end Measurable

/-- The current of a continuous form on an oriented manifold with a continuous Riemannian metric
has **locally finite mass**. -/
theorem hasLocallyFiniteMass_formCurrent (hF : IsSmoothForm I 0 F) :
    (o.formCurrent F).HasLocallyFiniteMass := by
  borelize M
  have : IsLocallyFiniteMeasure (riemannianVolume I M) := isLocallyFiniteMeasure_riemannianVolume
  refine Current.hasLocallyFiniteMass_iff_localMass_ne_top.2 fun K hK ↦ ?_
  obtain ⟨B, hB⟩ := hF.exists_bound_norm_of_isCompact hK
  have hint : ∫⁻ x in K, ‖F x‖ₑ ∂riemannianVolume I M ≤ B * riemannianVolume I M K := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hK.measurableSet fun x hx ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hB x hx)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_)
    (o.localMass_formCurrent_le hF K)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hK.measure_lt_top.ne) hint

end Manifold.Orientation

end TauCeti
