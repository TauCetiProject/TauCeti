/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.HalfSpace
public import TauCeti.Analysis.Complex.UnitDisc.Manifold
public import TauCeti.Analysis.InnerProductSpace.Complex.Basic
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Complex.Chart
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Covering

/-!
# The standard hyperbolic metric on the unit disc

The Cayley transform `discCoordinateHomeomorph I : ℍ ≃ₜ 𝔻` is a holomorphic diffeomorphism, hence a
real-analytic diffeomorphism between `ℍ` and the unit disc. Pulling back the standard Poincaré
metric on `ℍ` gives the standard hyperbolic metric on `𝔻`, with conformal factor
`4 / (1 - |z| ^ 2) ^ 2`.

## Main results

* `TauCeti.UnitDiscHyperbolic.exists_unitDisc_hyperbolicMetric`: the unit disc carries a
  complete smooth metric of constant curvature `-1` obtained by pulling back the upper-half-plane
  metric along the Cayley transform.
-/

public section

open Bundle Filter Manifold TauCeti.Manifold
open scoped ContDiff Manifold Complex.UnitDisc ComplexConjugate Topology
open _root_.UpperHalfPlane

noncomputable section

namespace TauCeti

/-- The unit disc as a real-analytic manifold modelled on `𝓘(ℝ, ℂ)`. -/
instance Complex.UnitDisc.instIsManifoldReal : IsManifold 𝓘(ℝ, ℂ) ω Complex.UnitDisc :=
  IsManifold.restrictScalars_of_ne_zero (m := ω) (n := ω) (by simp)
    (inferInstance : IsManifold 𝓘(ℂ, ℂ) ω Complex.UnitDisc)

namespace UnitDiscHyperbolic

/-- The Cayley map `ℍ → 𝔻`. -/
abbrev cayleyHomeomorph : _root_.UpperHalfPlane ≃ₜ Complex.UnitDisc :=
  discCoordinateHomeomorph UpperHalfPlane.I

/-- The inverse Cayley map `𝔻 → ℍ`. -/
abbrev cayleyHomeomorphInv : Complex.UnitDisc ≃ₜ _root_.UpperHalfPlane :=
  cayleyHomeomorph.symm

lemma md_cayleyHomeomorph :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (cayleyHomeomorph : _root_.UpperHalfPlane → Complex.UnitDisc) := by
  intro x
  rw [mdifferentiableAt_iff_target_of_mem_source
    (f := (cayleyHomeomorph : _root_.UpperHalfPlane → Complex.UnitDisc)) (x := x)
    (y := cayleyHomeomorph x) (by simp)]
  constructor
  · exact cayleyHomeomorph.continuous.continuousAt
  · rw [Complex.UnitDisc.extChartAt_eq_coe]
    have h : (Complex.UnitDisc.coe ∘
        (cayleyHomeomorph : _root_.UpperHalfPlane → Complex.UnitDisc)) =
        discCoordinate UpperHalfPlane.I := by
      funext y
      exact coe_discCoordinateHomeomorph_apply UpperHalfPlane.I y
    rw [h]
    exact (UpperHalfPlane.mdifferentiable_discCoordinate UpperHalfPlane.I).mdifferentiableAt

lemma md_cayleyHomeomorph_inv :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (cayleyHomeomorphInv : Complex.UnitDisc → _root_.UpperHalfPlane) :=
  cayleyHomeomorph.mdifferentiable_symm md_cayleyHomeomorph

lemma contMDiff_cayleyHomeomorph :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (∞ + 1)
      (cayleyHomeomorph : _root_.UpperHalfPlane → Complex.UnitDisc) :=
  MDifferentiable.contMDiff_real (n := ∞ + 1) md_cayleyHomeomorph

lemma contMDiff_cayleyHomeomorph_inv :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (∞ + 1)
      (cayleyHomeomorphInv : Complex.UnitDisc → _root_.UpperHalfPlane) :=
  MDifferentiable.contMDiff_real (n := ∞ + 1) md_cayleyHomeomorph_inv

/-- The Cayley map as a real-analytic diffeomorphism from the unit disc to `ℍ`. -/
def cayleyDiffeomorph :
    Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Complex.UnitDisc _root_.UpperHalfPlane ω :=
  Diffeomorph.mk cayleyHomeomorphInv.toEquiv
    (MDifferentiable.contMDiff_real (n := ω) md_cayleyHomeomorph_inv)
    (MDifferentiable.contMDiff_real (n := ω) md_cayleyHomeomorph)

lemma isInvertible_mfderiv_cayleyHomeomorph_inv (x : Complex.UnitDisc) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (cayleyHomeomorphInv : Complex.UnitDisc → _root_.UpperHalfPlane) x).IsInvertible :=
  (cayleyDiffeomorph.isLocalDiffeomorph x).isInvertible_mfderiv (by simp)

/-- The standard hyperbolic metric on the unit disc, obtained by pulling back the Poincaré
metric on the upper half-plane along the inverse Cayley transform. -/
noncomputable def unitDiscHyperbolicMetric :
    HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := Complex.UnitDisc) :=
  HyperbolicMetric.pullbackOfIsCoveringMap (g := UpperHalfPlane.hyperbolicMetric)
    (f := (cayleyHomeomorphInv : Complex.UnitDisc → _root_.UpperHalfPlane))
    contMDiff_cayleyHomeomorph_inv isInvertible_mfderiv_cayleyHomeomorph_inv
    cayleyHomeomorphInv.isCoveringMap
    cayleyHomeomorphInv.surjective

@[simp]
lemma unitDiscHyperbolicMetric_metric :
    unitDiscHyperbolicMetric.metric =
      UpperHalfPlane.hyperbolicMetric.metric.pullback
        (cayleyHomeomorphInv : Complex.UnitDisc → _root_.UpperHalfPlane)
        contMDiff_cayleyHomeomorph_inv
        (fun x ↦ (isInvertible_mfderiv_cayleyHomeomorph_inv x).injective) :=
  HyperbolicMetric.pullbackOfIsCoveringMap_metric _ _ _ _ _

/-- The inner product of the standard disc metric is the upper-half-plane inner product of the
Cayley differentials. -/
lemma unitDiscHyperbolicMetric_inner (z : Complex.UnitDisc)
    (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
    unitDiscHyperbolicMetric.metric.inner z v w =
      UpperHalfPlane.hyperbolicMetric.metric.inner (cayleyHomeomorphInv z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (cayleyHomeomorphInv : Complex.UnitDisc → _root_.UpperHalfPlane) z v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (cayleyHomeomorphInv : Complex.UnitDisc → _root_.UpperHalfPlane) z w) := by
  rw [unitDiscHyperbolicMetric_metric]
  exact Bundle.ContMDiffRiemannianMetric.pullback_inner _ _ _ _ _ _ _

lemma tangentSpaceCastModel_mfderiv_cayleyHomeomorph (z : _root_.UpperHalfPlane)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (cayleyHomeomorph z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (cayleyHomeomorph : _root_.UpperHalfPlane → Complex.UnitDisc) z v) =
      (2 * Complex.I / ((z : ℂ) + Complex.I) ^ 2) *
        tangentSpaceCastModel 𝓘(ℝ, ℂ) z v := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (cayleyHomeomorph : _root_.UpperHalfPlane → Complex.UnitDisc) z := by
    exact contMDiff_cayleyHomeomorph.mdifferentiable (by simp) |>.mdifferentiableAt
  rw [UpperHalfPlane.tangentSpaceCastModel_mfderiv_apply z hmd v]
  -- The chart expression is the Cayley rational map `w ↦ (w - I) / (w + I)`.
  have htarget : (extChartAt 𝓘(ℝ, ℂ) (cayleyHomeomorph z) :
      Complex.UnitDisc → ℂ) = (↑) := by
    simp
  rw [htarget]
  have hfun : (Complex.UnitDisc.coe ∘
      (cayleyHomeomorph : _root_.UpperHalfPlane → Complex.UnitDisc) ∘
      _root_.UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ => (w - Complex.I) / (w + Complex.I) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply]
    have hcoe : ((ofComplex w : _root_.UpperHalfPlane) : ℂ) = w :=
      congrArg (fun x : _root_.UpperHalfPlane => (x : ℂ))
        (_root_.UpperHalfPlane.ofComplex_apply_of_im_pos hw)
    rw [coe_discCoordinateHomeomorph_apply]
    simp only [discCoordinate_def, hcoe, UpperHalfPlane.I, Complex.conj_I, sub_neg_eq_add]
  rw [hfun.fderiv_eq]
  have hz : (z : ℂ) + Complex.I ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at h'
    have hzim : ((z : ℂ)).im = z.im := rfl
    rw [hzim] at h'
    linarith [z.im_pos]
  have hderiv : HasDerivAt (fun w : ℂ => (w - Complex.I) / (w + Complex.I))
      (2 * Complex.I / ((z : ℂ) + Complex.I) ^ 2) (z : ℂ) := by
    have h := (((hasDerivAt_id (z : ℂ)).sub_const Complex.I).div
      ((hasDerivAt_id (z : ℂ)).add_const Complex.I) hz)
    convert h using 1
    · funext w
      rfl
    · simp only [id_eq]
      ring
  have hfderiv : fderiv ℝ (fun w : ℂ => (w - Complex.I) / (w + Complex.I)) (z : ℂ) =
      (2 * Complex.I / ((z : ℂ) + Complex.I) ^ 2) • (1 : ℂ →L[ℝ] ℂ) := by
    simpa using hderiv.complexToReal_fderiv.fderiv
  rw [hfderiv]
  simp [mul_comm]

/-- In the chart at `w`, the inverse Cayley transform is
`z ↦ (I - conj I * z) / (1 - z)`. -/
private lemma writtenInExtChartAt_cayleyHomeomorphInv (w : Complex.UnitDisc) :
    writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w
      (cayleyHomeomorphInv : Complex.UnitDisc → _root_.UpperHalfPlane) =ᶠ[𝓝 (w : ℂ)]
      fun z : ℂ => ((UpperHalfPlane.I : ℂ) - conj (UpperHalfPlane.I : ℂ) * z) / (1 - z) := by
  have hwball : (w : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball] using w.norm_lt_one
  have htarget : (extChartAt 𝓘(ℝ, ℂ) (cayleyHomeomorphInv w) :
      _root_.UpperHalfPlane → ℂ) = _root_.UpperHalfPlane.coe := by
    simp
  have hsource : (extChartAt 𝓘(ℝ, ℂ) w : Complex.UnitDisc → ℂ) =
      Complex.UnitDisc.coe := by
    simp
  filter_upwards [Metric.isOpen_ball.mem_nhds hwball] with z hz
  rw [writtenInExtChartAt]
  rw [htarget]
  have hznorm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  let hmk : Complex.UnitDisc := Complex.UnitDisc.mk z hznorm
  change _root_.UpperHalfPlane.coe (cayleyHomeomorphInv
    ((extChartAt 𝓘(ℝ, ℂ) w).symm z)) = _
  have hsymm : (extChartAt 𝓘(ℝ, ℂ) w).symm z = hmk := by
    apply Subtype.ext
    have hz' : z ∈ (extChartAt 𝓘(ℝ, ℂ) w).target := by
      rw [extChartAt_target]
      refine ⟨?_, ?_⟩
      · exact ⟨hmk, by simp [hmk]⟩
      · simp
    have hleft : (extChartAt 𝓘(ℝ, ℂ) w) ((extChartAt 𝓘(ℝ, ℂ) w).symm z) = z :=
      (extChartAt 𝓘(ℝ, ℂ) w).right_inv hz'
    have hco := congrFun hsource ((extChartAt 𝓘(ℝ, ℂ) w).symm z)
    change ((extChartAt 𝓘(ℝ, ℂ) w).symm z : ℂ) = z
    simpa using hco.symm.trans hleft
  rw [hsymm]
  change ((cayleyHomeomorphInv hmk :
      _root_.UpperHalfPlane) : ℂ) = _
  rw [show cayleyHomeomorphInv hmk =
      (discCoordinateHomeomorph UpperHalfPlane.I).symm hmk from rfl]
  rw [coe_discCoordinateHomeomorph_symm_apply]
  rw [show (hmk : ℂ) = z from rfl]

lemma tangentSpaceCastModel_mfderiv_cayleyHomeomorphInv (w : Complex.UnitDisc)
    (u : TangentSpace 𝓘(ℝ, ℂ) w) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (cayleyHomeomorphInv w)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (cayleyHomeomorphInv : Complex.UnitDisc → _root_.UpperHalfPlane) w u) =
      (2 * Complex.I / (1 - (w : ℂ)) ^ 2) *
        tangentSpaceCastModel 𝓘(ℝ, ℂ) w u := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (cayleyHomeomorphInv : Complex.UnitDisc → _root_.UpperHalfPlane) w :=
    contMDiff_cayleyHomeomorph_inv.mdifferentiable (by simp) |>.mdifferentiableAt
  rw [hmd.tangentSpaceCastModel_mfderiv_apply u]
  have hw1 : (w : ℂ) ≠ 1 := w.coe_ne_one
  have hself : (extChartAt 𝓘(ℝ, ℂ) w) w = (w : ℂ) := by simp
  rw [hself]
  rw [(writtenInExtChartAt_cayleyHomeomorphInv w).fderiv_eq]
  have hderiv := hasDerivAt_discCoordinateHomeomorph_symm UpperHalfPlane.I hw1
  have hderiv' : HasDerivAt (fun z : ℂ =>
      ((UpperHalfPlane.I : ℂ) - conj (UpperHalfPlane.I : ℂ) * z) / (1 - z))
      (2 * Complex.I / (1 - (w : ℂ)) ^ 2) (w : ℂ) := by
    convert hderiv using 1
    simp only [UpperHalfPlane.I, Complex.conj_I]
    ring
  have hfderiv := hderiv'.complexToReal_fderiv.fderiv
  rw [hfderiv]
  simp [mul_comm]

/-- The Cayley transform from the disc to the upper half-plane, as a complex number. -/
lemma coe_cayleyHomeomorphInv (w : Complex.UnitDisc) :
    ((cayleyHomeomorphInv w : ℍ) : ℂ) =
      (Complex.I * (1 + (w : ℂ))) / (1 - (w : ℂ)) := by
  rw [show cayleyHomeomorphInv w =
      (discCoordinateHomeomorph UpperHalfPlane.I).symm w from rfl]
  rw [coe_discCoordinateHomeomorph_symm_apply]
  simp only [UpperHalfPlane.I, Complex.conj_I]
  field_simp [sub_ne_zero.mpr w.coe_ne_one.symm]
  ring

lemma im_cayleyHomeomorphInv (w : Complex.UnitDisc) :
    (cayleyHomeomorphInv w).im = (1 - ‖(w : ℂ)‖ ^ 2) / ‖1 - (w : ℂ)‖ ^ 2 := by
  have hw1 : (1 : ℂ) - (w : ℂ) ≠ 0 := sub_ne_zero.mpr w.coe_ne_one.symm
  have hval := coe_cayleyHomeomorphInv w
  change ((cayleyHomeomorphInv w : _root_.UpperHalfPlane) : ℂ).im = _
  rw [hval]
  rw [Complex.div_im]
  rw [Complex.normSq_eq_norm_sq]
  have hnormSq : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = ‖(w : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [← hnormSq]
  simp [Complex.mul_im, Complex.mul_re]
  field_simp [hnormSq]
  ring

lemma unitDiscHyperbolicMetric_inner_eq (w : Complex.UnitDisc)
    (v u : TangentSpace 𝓘(ℝ, ℂ) w) :
    unitDiscHyperbolicMetric.metric.inner w v u =
      (4 / (1 - ‖(w : ℂ)‖ ^ 2) ^ 2) *
        inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℂ) w v)
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) w u) := by
  rw [unitDiscHyperbolicMetric_inner]
  rw [UpperHalfPlane.hyperbolicMetric_metric, UpperHalfPlane.poincareRiemannianMetric_inner]
  rw [tangentSpaceCastModel_mfderiv_cayleyHomeomorphInv w v,
    tangentSpaceCastModel_mfderiv_cayleyHomeomorphInv w u]
  have hinner : inner ℝ ((2 * Complex.I / (1 - (w : ℂ)) ^ 2) *
        tangentSpaceCastModel 𝓘(ℝ, ℂ) w v)
      ((2 * Complex.I / (1 - (w : ℂ)) ^ 2) *
        tangentSpaceCastModel 𝓘(ℝ, ℂ) w u) =
      ‖2 * Complex.I / (1 - (w : ℂ)) ^ 2‖ ^ 2 *
        inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℂ) w v)
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) w u) := by
    have hx : (2 * Complex.I / (1 - (w : ℂ)) ^ 2) *
          tangentSpaceCastModel 𝓘(ℝ, ℂ) w v =
        (2 * Complex.I / (1 - (w : ℂ)) ^ 2) •
          tangentSpaceCastModel 𝓘(ℝ, ℂ) w v := by simp
    have hy : (2 * Complex.I / (1 - (w : ℂ)) ^ 2) *
          tangentSpaceCastModel 𝓘(ℝ, ℂ) w u =
        (2 * Complex.I / (1 - (w : ℂ)) ^ 2) •
          tangentSpaceCastModel 𝓘(ℝ, ℂ) w u := by simp
    rw [hx, hy, TauCeti.real_inner_smul_smul]
  rw [hinner]
  have h1 : (1 : ℂ) - (w : ℂ) ≠ 0 := sub_ne_zero.mpr w.coe_ne_one.symm
  have h2 : (1 : ℝ) - ‖(w : ℂ)‖ ^ 2 ≠ 0 := by
    have := w.norm_lt_one
    have hpos : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
    exact hpos.ne'
  have hnorm : ‖2 * Complex.I / (1 - (w : ℂ)) ^ 2‖ ^ 2 =
      4 / ‖1 - (w : ℂ)‖ ^ 4 := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_I, mul_one]
    norm_num
    field_simp [norm_ne_zero_iff.mpr h1]
    ring
  rw [im_cayleyHomeomorphInv, hnorm]
  field_simp [h1, h2, norm_ne_zero_iff.mpr h1]

/-- **Pullback comparison with the standard disc model.** If `f : X → 𝔻` is a smooth covering
with invertible differential, the inner product of the pulled-back standard disc metric at `x` is
the standard conformal factor `4 / (1 - |f x|²)²` times the Euclidean inner product of the two
differentials of `f`. -/
theorem pullback_unitDisc_metric_inner {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T3Space X] [PreconnectedSpace X]
    {f : X → Complex.UnitDisc}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (∞ + 1) f)
    (hinv : ∀ x, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).IsInvertible)
    (hcov : IsCoveringMap f) (hsurj : Function.Surjective f)
    (x : X) (v w : TangentSpace 𝓘(ℝ, ℂ) x) :
    (HyperbolicMetric.pullbackOfIsCoveringMap
        unitDiscHyperbolicMetric hf hinv hcov hsurj).metric.inner
        x v w =
      (4 / (1 - ‖(f x : ℂ)‖ ^ 2) ^ 2) *
        inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℂ) (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v))
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x w)) := by
  rw [HyperbolicMetric.pullbackOfIsCoveringMap_inner, unitDiscHyperbolicMetric_inner_eq]

theorem exists_unitDisc_hyperbolicMetric :
    Nonempty (HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := Complex.UnitDisc)) :=
  ⟨unitDiscHyperbolicMetric⟩

end UnitDiscHyperbolic

end TauCeti

end

end
