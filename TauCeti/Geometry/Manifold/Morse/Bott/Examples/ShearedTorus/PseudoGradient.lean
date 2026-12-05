/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.ShearedTorus.Standard
public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.ShearedTorus.Gradient
public import TauCeti.Geometry.Manifold.Morse.Bott.Flow
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arcsin
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle

/-!
# The Morse–Bott regularity of the sheared torus

On the torus `𝕋 = ℝ² / (2πℤ)²` with angular coordinates `(θ, φ)`, the height `f = cos θ`
(`TauCeti.angleTorusHeight`) has two critical circles, the maximum circle `C₁ = {θ = 0}` and the
minimum circle `C₀ = {θ = π}`. This file proves that the sheared metric
`g = h(θ) dθ² + (dφ - a(θ) dθ)²` (`TauCeti.shearedTorusRiemannianMetric`) makes `f` a regular
Morse–Bott example: half its negative gradient is a pseudo-gradient adapted to
`f` in the Morse–Bott sense, and the unstable manifold of `C₁` meets the stable manifold of `C₀`
transversally.

* **The critical circles.** A point of `𝕋` is critical for `f` exactly when `f = ±1`
  (`TauCeti.mfderiv_angleTorusHeight_eq_zero_iff`), that is, when it lies on `C₁` or `C₀`.
* **The pseudo-gradient.** Take for `h` the coefficient `TauCeti.shearedTorusCoeff` and for `a` any
  smooth `2π`-periodic shear vanishing where `|cos θ| ≥ 9/10`, such as `a = 0` or the shear
  `TauCeti.shearedTorusShear A` of total twist `A`. Then `(1/2) (-grad f)` is a pseudo-gradient
  adapted to `f` in the Morse–Bott sense
  (`TauCeti.isBottAdaptedPseudoGradient_inv_two_smul_neg_mgradient_angleTorusHeight`). Near a
  point `(θ₁, φ₁)` of a critical circle the Morse–Bott chart is
  `(θ, φ) ↦ (u, φ - φ₁)` with `u = √2 x (θ - θ₁) = 2 sin ((θ - θ₁)/2)`, where
  `x = TauCeti.shearedTorusMaxCoord` is the signed Morse coordinate of the maximum circle. In it
  `f = cos θ₁ - (cos θ₁ / 2) u²`: the weight of the normal coordinate `u` is `-cos θ₁`, that is
  `-1` on `C₁` and `1` on `C₀`, and the weight of the coordinate along the circle is `0`. There
  the metric is `du²/2 + dφ²`, so the negative gradient is `2 cos θ₁ u ∂_u`, and the field is the
  linear field `cos θ₁ u ∂_u`, whose flow fixes the point of the critical circle and is linear on
  the normal line. The factor `1/2` converts the rates `±2` of the negative gradient into the
  rates `±1` of an adapted pseudo-gradient.
* **Transversality.** For every pseudo-gradient `X` adapted to `f` in the Morse–Bott sense, the
  unstable manifold of `C₁` is the open set `{f > -1}`
  (`TauCeti.IsBottAdaptedPseudoGradient.biUnion_unstableSet_preimage_one_angleTorusHeight`) and
  the stable manifold of `C₀` is the open set `{f < 1}`
  (`TauCeti.IsBottAdaptedPseudoGradient.biUnion_stableSet_preimage_neg_one_angleTorusHeight`).
  So the trajectories from `C₁` to `C₀` sweep out the complement of the two circles, and the two
  manifolds meet transversally
  (`TauCeti.IsBottAdaptedPseudoGradient.span_mtangentConeAt_sup_eq_top_angleTorusHeight`): this is
  the transversality hypothesis under which the trajectory spaces of
  `TauCeti.Geometry.Manifold.Morse.Bott.Transversality` are embedded submanifolds.

## Main results

* `TauCeti.mfderiv_angleTorusHeight_eq_zero_iff`: the critical points of `cos θ`.
* `TauCeti.isBottAdaptedPseudoGradient_inv_two_smul_neg_mgradient_angleTorusHeight`: half the
  negative gradient of `cos θ` for the sheared metric is adapted in the Morse–Bott sense.
* `TauCeti.IsBottAdaptedPseudoGradient.biUnion_unstableSet_preimage_one_angleTorusHeight`,
  `TauCeti.IsBottAdaptedPseudoGradient.biUnion_stableSet_preimage_neg_one_angleTorusHeight` and
  `TauCeti.IsBottAdaptedPseudoGradient.span_mtangentConeAt_sup_eq_top_angleTorusHeight`: the
  unstable manifold of `C₁` and the stable manifold of `C₀`, and their transversality.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (Morse–Bott homology via trajectory correspondences
  between critical submanifolds).
-/

public section

noncomputable section

open Real Set Filter Topology Function Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

open TauCeti.Manifold

local notation "𝕋" => AddAction.orbitRel.Quotient angleTorusLattice (ℝ × ℝ)
local notation "q" => _root_.Quotient.mk (AddAction.orbitRel angleTorusLattice (ℝ × ℝ))

/-! ### The critical circles -/

/-- The height `cos θ` takes its values in `[-1, 1]`. -/
theorem angleTorusHeight_mem_Icc (y : 𝕋) : angleTorusHeight y ∈ Icc (-1) 1 := by
  obtain ⟨x, rfl⟩ := _root_.Quotient.mk_surjective y
  rw [angleTorusHeight_mk]
  exact ⟨neg_one_le_cos x.1, cos_le_one x.1⟩

/-- The image of `(θ, φ)` is a critical point of the height `cos θ` exactly when `sin θ = 0`. -/
theorem mfderiv_angleTorusHeight_mk_eq_zero_iff (x : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) angleTorusHeight (q x) = 0 ↔ sin x.1 = 0 := by
  have hd (v : ℝ × ℝ) : mvfderiv 𝓘(ℝ, ℝ × ℝ) angleTorusHeight (q x) v = -sin x.1 * v.1 := by
    rw [mvfderiv_angleTorusHeight_mk, ((hasFDerivAt_fst (p := x)).cos).fderiv]
    simp
  rw [← mvfderiv_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun v ↦ (hd v).trans ?_⟩
  · -- The zero map vanishes on `(1, 0)`; its tangent-space typing defeats `zero_apply`.
    have h1 : mvfderiv 𝓘(ℝ, ℝ × ℝ) angleTorusHeight (q x) (1, 0) = 0 := by rw [h]; rfl
    simpa [hd] using h1
  · -- As above, `0 v = 0` holds by definition of the zero map on the tangent space.
    rw [h, neg_zero, zero_mul]
    rfl

/-- **The critical circles.** The critical points of the height `cos θ` on the torus are the points
of the maximum circle `cos θ = 1` and of the minimum circle `cos θ = -1`. -/
theorem mfderiv_angleTorusHeight_eq_zero_iff (y : 𝕋) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) angleTorusHeight y = 0 ↔
      angleTorusHeight y = 1 ∨ angleTorusHeight y = -1 := by
  obtain ⟨x, rfl⟩ := _root_.Quotient.mk_surjective y
  rw [mfderiv_angleTorusHeight_mk_eq_zero_iff, angleTorusHeight_mk, sin_eq_zero_iff_cos_eq]

/-! ### The unstable and stable manifolds of the critical circles -/

namespace IsBottAdaptedPseudoGradient

variable {X : (y : 𝕋) → TangentSpace 𝓘(ℝ, ℝ × ℝ) y}
  (hX : IsBottAdaptedPseudoGradient angleTorusHeight X)
include hX

/-- **The unstable manifold of the maximum circle** of `cos θ`, for any pseudo-gradient adapted in
the Morse–Bott sense, is the complement `{cos θ > -1}` of the minimum circle. -/
theorem biUnion_unstableSet_preimage_one_angleTorusHeight :
    ⋃ p ∈ angleTorusHeight ⁻¹' {1}, hX.flow.unstableSet p = {y | -1 < angleTorusHeight y} := by
  ext y
  rw [hX.mem_biUnion_unstableSet_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  have hp := (mfderiv_angleTorusHeight_eq_zero_iff _).1 (hX.mfderiv_unstableEndpoint_eq_zero y)
  -- The height does not decrease backward along the orbit, so it is at most that of the endpoint.
  have hle : angleTorusHeight y ≤ angleTorusHeight (hX.unstableEndpoint y) :=
    ge_of_tendsto ((contMDiff_angleTorusHeight (k := 0)).continuous.tendsto _ |>.comp
      (hX.tendsto_flow_unstableEndpoint y)) <| (eventually_le_atBot 0).mono fun t ht ↦ by
        simpa using hX.antitone_flow y ht
  refine ⟨fun h ↦ (angleTorusHeight_mem_Icc y).1.lt_of_ne fun hy ↦ ?_,
    fun hy ↦ hp.resolve_right fun h ↦ by linarith⟩
  rw [hX.unstableEndpoint_eq_self_of_mfderiv_eq_zero
    ((mfderiv_angleTorusHeight_eq_zero_iff y).2 (.inr hy.symm)), ← hy] at h
  norm_num at h

/-- **The stable manifold of the minimum circle** of `cos θ`, for any pseudo-gradient adapted in
the Morse–Bott sense, is the complement `{cos θ < 1}` of the maximum circle. -/
theorem biUnion_stableSet_preimage_neg_one_angleTorusHeight :
    ⋃ r ∈ angleTorusHeight ⁻¹' {-1}, hX.flow.stableSet r = {y | angleTorusHeight y < 1} := by
  ext y
  rw [hX.mem_biUnion_stableSet_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  have hp := (mfderiv_angleTorusHeight_eq_zero_iff _).1 (hX.mfderiv_stableEndpoint_eq_zero y)
  -- The height does not increase forward along the orbit, so it is at least that of the endpoint.
  have hle : angleTorusHeight (hX.stableEndpoint y) ≤ angleTorusHeight y :=
    le_of_tendsto ((contMDiff_angleTorusHeight (k := 0)).continuous.tendsto _ |>.comp
      (hX.tendsto_flow_stableEndpoint y)) <| (eventually_ge_atTop 0).mono fun t ht ↦ by
        simpa using hX.antitone_flow y ht
  refine ⟨fun h ↦ (angleTorusHeight_mem_Icc y).2.lt_of_ne fun hy ↦ ?_,
    fun hy ↦ hp.resolve_left fun h ↦ by linarith⟩
  rw [hX.stableEndpoint_eq_self_of_mfderiv_eq_zero
    ((mfderiv_angleTorusHeight_eq_zero_iff y).2 (.inl hy)), hy] at h
  norm_num at h

/-- **The trajectories from the maximum circle to the minimum circle** of `cos θ`, for any
pseudo-gradient adapted in the Morse–Bott sense, sweep out the complement `{-1 < cos θ < 1}` of the
two critical circles. -/
theorem biUnion_unstableSet_inter_biUnion_stableSet_eq_preimage_angleTorusHeight_Ioo :
    (⋃ p ∈ angleTorusHeight ⁻¹' {1}, hX.flow.unstableSet p) ∩
        ⋃ r ∈ angleTorusHeight ⁻¹' {-1}, hX.flow.stableSet r =
      angleTorusHeight ⁻¹' Ioo (-1) 1 := by
  rw [hX.biUnion_unstableSet_preimage_one_angleTorusHeight,
    hX.biUnion_stableSet_preimage_neg_one_angleTorusHeight]
  rfl

/-- **Transversality.** For any pseudo-gradient adapted to `cos θ` in the Morse–Bott sense, the
unstable manifold of the maximum circle and the stable manifold of the minimum circle meet
transversally: at each of their common points their tangent spaces span the tangent space of the
torus, since the unstable manifold is open. -/
theorem span_mtangentConeAt_sup_eq_top_angleTorusHeight {y : 𝕋}
    (hy : y ∈ (⋃ p ∈ angleTorusHeight ⁻¹' {1}, hX.flow.unstableSet p) ∩
      ⋃ r ∈ angleTorusHeight ⁻¹' {-1}, hX.flow.stableSet r) :
    Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, ℝ × ℝ) (⋃ p ∈ angleTorusHeight ⁻¹' {1}, hX.flow.unstableSet p) y) ⊔
      Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, ℝ × ℝ) (⋃ r ∈ angleTorusHeight ⁻¹' {-1}, hX.flow.stableSet r) y) =
      ⊤ := by
  rw [hX.biUnion_unstableSet_preimage_one_angleTorusHeight] at hy ⊢
  have hopen : IsOpen {y : 𝕋 | -1 < angleTorusHeight y} :=
    isOpen_lt continuous_const (contMDiff_angleTorusHeight (k := 0)).continuous
  -- The unstable manifold is a neighbourhood of `y`, so every vector is tangent to it.
  rw [span_mtangentConeAt_eq_top_of_mem_nhds (hopen.mem_nhds hy.1), top_sup_eq]

end IsBottAdaptedPseudoGradient

/-! ### Signed Morse coordinates at a point of a critical circle -/

/-- The signed Morse coordinates `(θ, φ) ↦ (√2 x (θ - θ₁), φ - φ₁)` centred at `x₁ = (θ₁, φ₁)`,
where `x = TauCeti.shearedTorusMaxCoord` is the signed Morse coordinate of the maximum circle. The
factor `√2` makes the weights of the normal form `±1`. -/
private def signedCoord (x₁ x : ℝ × ℝ) : ℝ × ℝ :=
  (√2 * shearedTorusMaxCoord (x.1 - x₁.1), x.2 - x₁.2)

/-- The signed Morse coordinates are `(θ, φ) ↦ (2 sin ((θ - θ₁)/2), φ - φ₁)`. -/
private theorem signedCoord_apply (x₁ x : ℝ × ℝ) :
    signedCoord x₁ x = (2 * sin ((x.1 - x₁.1) / 2), x.2 - x₁.2) := by
  rw [signedCoord, shearedTorusMaxCoord_apply, ← mul_assoc, mul_self_sqrt zero_le_two]

private theorem contDiff_signedCoord (x₁ : ℝ × ℝ) : ContDiff ℝ ∞ (signedCoord x₁) := by
  rw [funext (signedCoord_apply x₁)]
  fun_prop

/-- The signed Morse coordinates centred at `x₁`, as a partial homeomorphism of the plane from the
strip `|θ - θ₁| < 2 arcsin (1/5)` onto the strip `|u| < 2/5`. -/
private def signedCoordChange (x₁ : ℝ × ℝ) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun := signedCoord x₁
  invFun u := (x₁.1 + 2 * arcsin (u.1 / 2), u.2 + x₁.2)
  source := {x | |(x.1 - x₁.1) / 2| < arcsin 5⁻¹}
  target := {u | |u.1 / 2| < 5⁻¹}
  map_source' x hx := by
    simp only [mem_ofPred_eq, signedCoord_apply, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at hx ⊢
    exact abs_sin_lt_of_abs_lt_arcsin hx
  map_target' u hu := by
    simp only [mem_ofPred_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at hu ⊢
    exact abs_arcsin_lt_arcsin_of_abs_lt (by norm_num) hu
  left_inv' x hx := by
    have hπ : arcsin 5⁻¹ ≤ π / 2 := arcsin_le_pi_div_two _
    simp only [mem_ofPred_eq, abs_lt] at hx
    have hs := arcsin_sin (x := (x.1 - x₁.1) / 2) (by linarith) (by linarith)
    simp only [signedCoord_apply, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), hs]
    exact Prod.ext (by ring) (by ring)
  right_inv' u hu := by
    simp only [mem_ofPred_eq, abs_lt] at hu
    have hs := sin_arcsin (x := u.1 / 2) (by linarith) (by linarith)
    simp only [signedCoord_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), hs,
      add_sub_cancel_right]
    exact Prod.ext (by ring) rfl
  open_source := isOpen_lt (by fun_prop) continuous_const
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := (contDiff_signedCoord x₁).continuous.continuousOn
  continuousOn_invFun := (continuous_const.add (continuous_const.mul
      (continuous_arcsin.comp (continuous_fst.div_const 2)))).prodMk
    (continuous_snd.add continuous_const) |>.continuousOn

@[simp]
private theorem coe_signedCoordChange (x₁ : ℝ × ℝ) : ⇑(signedCoordChange x₁) = signedCoord x₁ :=
  (rfl)

private theorem mem_signedCoordChange_source {x₁ x : ℝ × ℝ} :
    x ∈ (signedCoordChange x₁).source ↔ |(x.1 - x₁.1) / 2| < arcsin 5⁻¹ :=
  Iff.rfl

/-- The derivative of the signed Morse coordinates: `(v₁, v₂) ↦ (cos ((θ - θ₁)/2) v₁, v₂)`. -/
private theorem hasFDerivAt_signedCoord (x₁ x : ℝ × ℝ) :
    HasFDerivAt (signedCoord x₁)
      ((cos ((x.1 - x₁.1) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
  rw [funext (signedCoord_apply x₁)]
  have h := ((((hasFDerivAt_fst (p := x)).sub_const x₁.1).mul_const (2⁻¹ : ℝ)).sin.const_mul
    (2 : ℝ)).prodMk ((hasFDerivAt_snd (p := x)).sub_const x₁.2)
  simp only [← div_eq_mul_inv] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ (by simp))
  simp
  ring

private theorem contDiffAt_signedCoordChange_symm {x₁ u : ℝ × ℝ}
    (hu : u ∈ (signedCoordChange x₁).target) :
    ContDiffAt ℝ ∞ (signedCoordChange x₁).symm u := by
  have hu' : |u.1 / 2| < 5⁻¹ := hu
  rw [abs_lt] at hu'
  exact (contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_arcsin (by linarith)
    (by linarith)).comp u (contDiffAt_fst.div_const 2)))).prodMk
    (contDiffAt_snd.add contDiffAt_const)

/-- The chart of the torus at `y₀` followed by the signed Morse coordinates centred at the
coordinate of `y₀`. -/
private def criticalChart (y₀ : 𝕋) : OpenPartialHomeomorph 𝕋 (ℝ × ℝ) :=
  (chartAt (ℝ × ℝ) y₀).trans (signedCoordChange (chartAt (ℝ × ℝ) y₀ y₀))

private theorem criticalChart_apply (y₀ y : 𝕋) :
    criticalChart y₀ y = signedCoord (chartAt (ℝ × ℝ) y₀ y₀) (chartAt (ℝ × ℝ) y₀ y) :=
  (rfl)

/-- A point of the source of the chart at `y₀` is the image of its coordinate. -/
private theorem mk_chartAt_of_mem_source {y₀ y : 𝕋} (hy : y ∈ (chartAt (ℝ × ℝ) y₀).source) :
    q (chartAt (ℝ × ℝ) y₀ y) = y :=
  addQuotientMk_apply_of_mem_atlas_addQuotient (chart_mem_atlas _ y₀) hy

/-- On the source of the chart at `y₀`, the height is the cosine of the angle coordinate. -/
private theorem angleTorusHeight_eq_cos_chartAt {y₀ y : 𝕋}
    (hy : y ∈ (chartAt (ℝ × ℝ) y₀).source) :
    angleTorusHeight y = cos (chartAt (ℝ × ℝ) y₀ y).1 := by
  rw [← angleTorusHeight_mk, mk_chartAt_of_mem_source hy]

/-- At a critical point `y₀`, the angle coordinate `θ₁` of `y₀` in its chart has `sin θ₁ = 0`. -/
private theorem sin_chartAt_self_fst_eq_zero {y₀ : 𝕋}
    (hy₀ : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) angleTorusHeight y₀ = 0) :
    sin (chartAt (ℝ × ℝ) y₀ y₀).1 = 0 :=
  (mfderiv_angleTorusHeight_mk_eq_zero_iff _).1 (by rwa [addQuotientMk_chartAt_self])

private theorem criticalChart_mem_maximalAtlas (y₀ : 𝕋) :
    criticalChart y₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℝ) ∞ 𝕋 :=
  trans_mem_maximalAtlas_of_contDiffAt (IsManifold.chart_mem_maximalAtlas y₀)
    (fun _ _ ↦ (contDiff_signedCoord _).contDiffAt) fun _ hu ↦ contDiffAt_signedCoordChange_symm hu

/-- The derivative of `criticalChart y₀` at the image of a point `x` of the chart target: the
derivative of the signed Morse coordinates at `x`. -/
private theorem mfderiv_criticalChart_mk {y₀ : 𝕋} {x : ℝ × ℝ}
    (hx : x ∈ (chartAt (ℝ × ℝ) y₀).target)
    (hxs : x ∈ (signedCoordChange (chartAt (ℝ × ℝ) y₀ y₀)).source)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (q x)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (criticalChart y₀) (q x) v =
      (cos ((x.1 - (chartAt (ℝ × ℝ) y₀ y₀).1) / 2) * v.1, v.2) := by
  have hsymm := chartAt_addQuotient_symm_eq_addQuotientMk y₀ hx
  have hcx : chartAt (ℝ × ℝ) y₀ (q x) = x := by rw [← hsymm, (chartAt (ℝ × ℝ) y₀).right_inv hx]
  have hsrc : q x ∈ (criticalChart y₀).source := by
    refine ⟨?_, ?_⟩
    · rw [← hsymm]; exact (chartAt (ℝ × ℝ) y₀).map_target hx
    · simpa [hcx] using hxs
  -- Read through the orbit projection, the chart is the signed coordinates near `x`.
  have heq : criticalChart y₀ ∘ q =ᶠ[𝓝 x] signedCoord (chartAt (ℝ × ℝ) y₀ y₀) := by
    filter_upwards [(chartAt (ℝ × ℝ) y₀).open_target.mem_nhds hx] with w hw
    simp [criticalChart, ← chartAt_addQuotient_symm_eq_addQuotientMk y₀ hw,
      (chartAt (ℝ × ℝ) y₀).right_inv hw]
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (criticalChart y₀ ∘ q) x
      ((cos ((x.1 - (chartAt (ℝ × ℝ) y₀ y₀).1) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    (hasFDerivAt_signedCoord _ x).hasMFDerivAt.congr_of_eventuallyEq heq
  have hchart : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (criticalChart y₀) (q x) :=
    (contMDiffAt_of_mem_maximalAtlas (criticalChart_mem_maximalAtlas y₀) hsrc).mdifferentiableAt
      (by simp)
  have h := hchart.hasMFDerivAt.comp x (angleTorusLattice.hasMFDerivAt_orbitRelQuotient_mk x)
  -- Both derivatives of the composite agree; read on `v`, they are the two sides.
  exact DFunLike.congr_fun (h.mfderiv.symm.trans hcomp.mfderiv) v

private theorem finrank_prod_real : finrank ℝ (ℝ × ℝ) = 2 := by simp

/-- The coordinates `(u, v) ↦ ![u, v]` of the plane, indexed by `Fin (finrank ℝ (ℝ × ℝ))`. -/
private def coordEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (Fin (finrank ℝ (ℝ × ℝ)) → ℝ) :=
  ((Basis.finTwoProd ℝ).reindex (finCongr finrank_prod_real.symm)).equivFun

private theorem coordEquiv_apply (v : ℝ × ℝ) (i : Fin (finrank ℝ (ℝ × ℝ))) :
    coordEquiv v i = ![v.1, v.2] (finCongr finrank_prod_real i) := by
  simp [coordEquiv, Basis.coe_finTwoProd_repr]

private theorem sum_mul_coordEquiv_sq (w : ℝ) (v : ℝ × ℝ) :
    ∑ i, ![w, 0] (finCongr finrank_prod_real i) * coordEquiv v i ^ 2 = w * v.1 ^ 2 := by
  rw [Fintype.sum_equiv (finCongr finrank_prod_real) _ (fun j ↦ ![w, 0] j * ![v.1, v.2] j ^ 2)
    fun i ↦ by rw [coordEquiv_apply]]
  simp [Fin.sum_univ_two]

/-- At a lift `θ₁` of a critical circle, where `sin θ₁ = 0`, `cos (θ - θ₁) = cos θ cos θ₁`. -/
private theorem cos_sub_of_sin_eq_zero {θ₁ : ℝ} (hsin : sin θ₁ = 0) (θ : ℝ) :
    cos (θ - θ₁) = cos θ * cos θ₁ := by
  rw [cos_sub, hsin, mul_zero, add_zero]

/-- On the patch of the signed coordinates centred at `x₁`, `cos (θ - θ₁) ≥ 9/10`. -/
private theorem le_cos_sub_of_mem_source {x₁ x : ℝ × ℝ} (hx : x ∈ (signedCoordChange x₁).source) :
    9 / 10 ≤ cos (x.1 - x₁.1) := by
  have hs := abs_sin_lt_of_abs_lt_arcsin (mem_signedCoordChange_source.1 hx)
  have hsq : sin ((x.1 - x₁.1) / 2) ^ 2 < 5⁻¹ ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hs (abs_nonneg _) two_ne_zero
  rw [cos_eq_one_sub_shearedTorusMaxCoord_sq, shearedTorusMaxCoord_apply, mul_pow,
    sq_sqrt zero_le_two]
  linarith

/-- On the patch of the signed coordinates centred at a point `x₁` with `sin θ₁ = 0`, the height
satisfies `|cos θ| ≥ 9/10`, so a shear vanishing there vanishes on the whole patch. -/
private theorem le_abs_cos_of_mem_source {x₁ x : ℝ × ℝ} (hsin : sin x₁.1 = 0)
    (hx : x ∈ (signedCoordChange x₁).source) : 9 / 10 ≤ |cos x.1| := by
  have h := le_cos_sub_of_mem_source hx
  rw [cos_sub_of_sin_eq_zero hsin] at h
  rcases sin_eq_zero_iff_cos_eq.1 hsin with h' | h' <;> rw [h'] at h
  · exact (h.trans_eq (mul_one _)).trans (le_abs_self _)
  · exact (h.trans_eq (mul_neg_one _)).trans (neg_le_abs _)

/-- On the patch of the signed coordinates centred at a point `x₁` with `sin θ₁ = 0`, the
coefficient `TauCeti.shearedTorusCoeff` is `cos² ((θ - θ₁)/2) / 2`: the sheared metric is
`du²/2 + dφ²` in the signed coordinates `(u, φ)` there. -/
private theorem shearedTorusCoeff_of_mem_source {x₁ x : ℝ × ℝ} (hsin : sin x₁.1 = 0)
    (hx : x ∈ (signedCoordChange x₁).source) :
    shearedTorusCoeff x.1 = cos ((x.1 - x₁.1) / 2) ^ 2 / 2 := by
  have h := le_cos_sub_of_mem_source hx
  rw [cos_sub_of_sin_eq_zero hsin] at h
  rw [cos_half_sq, cos_sub_of_sin_eq_zero hsin]
  rcases sin_eq_zero_iff_cos_eq.1 hsin with h' | h' <;> rw [h'] at h ⊢
  · rw [shearedTorusCoeff_of_le_cos (by linarith), cos_half_sq]
    ring
  · rw [shearedTorusCoeff_of_cos_le (by linarith), sin_half_sq]
    ring

/-- **The Morse–Bott chart of `cos θ`** at a critical point `y₀` with coordinate `(θ₁, φ₁)`: the
signed Morse coordinates `(u, φ - φ₁)` with `u = 2 sin ((θ - θ₁)/2)`, in which
`cos θ = cos θ₁ - (cos θ₁ / 2) u²`, with weights `-cos θ₁` and `0`. -/
private def criticalMorseBottChart {y₀ : 𝕋}
    (hy₀ : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) angleTorusHeight y₀ = 0) :
    MorseBottChart (ℝ × ℝ) angleTorusHeight y₀ where
  toChart := criticalChart y₀
  mem_maximalAtlas := criticalChart_mem_maximalAtlas y₀
  mem_source := ⟨mem_chart_source _ y₀, by simp [mem_signedCoordChange_source, arcsin_pos]⟩
  apply_self := by simp [criticalChart, signedCoord_apply]
  coord := coordEquiv
  weight i := ![-angleTorusHeight y₀, 0] (finCongr finrank_prod_real i)
  weight_eq_neg_one_or_eq_zero_or_eq_one i := by
    generalize finCongr finrank_prod_real i = j
    rcases (mfderiv_angleTorusHeight_eq_zero_iff y₀).1 hy₀ with h | h <;> fin_cases j <;> simp [h]
  eq_quadratic y hy := by
    have hsin := sin_chartAt_self_fst_eq_zero hy₀
    rw [sum_mul_coordEquiv_sq, angleTorusHeight_eq_cos_chartAt hy.1,
      angleTorusHeight_eq_cos_chartAt (mem_chart_source _ y₀), criticalChart_apply, signedCoord]
    set θ₁ := (chartAt (ℝ × ℝ) y₀ y₀).1
    set θ := (chartAt (ℝ × ℝ) y₀ y).1
    -- `cos θ = cos θ₁ cos (θ - θ₁)` with `cos (θ - θ₁) = 1 - x²` and `cos² θ₁ = 1`.
    have hc := cos_eq_one_sub_shearedTorusMaxCoord_sq (θ - θ₁)
    rw [cos_sub_of_sin_eq_zero hsin] at hc
    have h1 : cos θ₁ ^ 2 = 1 := by simpa [hsin] using sin_sq_add_cos_sq θ₁
    dsimp only
    linear_combination (-cos θ) * h1 + cos θ₁ * hc +
      (cos θ₁ * shearedTorusMaxCoord (θ - θ₁) ^ 2 / 2) * sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)

/-! ### Half the negative gradient is adapted -/

variable {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hap : Periodic a (2 * π))

/-- In the Morse–Bott chart at a critical point `y₀`, half the negative gradient of `cos θ` is the
linear field `cos θ₁ u ∂_u` of the normal form. -/
private theorem coordEquiv_mfderiv_criticalChart (ha0 : ∀ θ, 9 / 10 ≤ |cos θ| → a θ = 0) {y₀ : 𝕋}
    (hy₀ : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) angleTorusHeight y₀ = 0) {y : 𝕋}
    (hy : y ∈ (criticalChart y₀).source) :
    letI := shearedTorusRiemannianBundle contDiff_shearedTorusCoeff ha shearedTorusCoeff_pos
      periodic_shearedTorusCoeff hap
    coordEquiv (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (criticalChart y₀) y
        ((2⁻¹ : ℝ) • -mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight y)) =
      fun i ↦ -(![-angleTorusHeight y₀, 0] (finCongr finrank_prod_real i) *
        coordEquiv (criticalChart y₀ y) i) := by
  let := shearedTorusRiemannianBundle contDiff_shearedTorusCoeff ha shearedTorusCoeff_pos
    periodic_shearedTorusCoeff hap
  -- Write `y` as the image of its coordinate `x` in the chart at `y₀`.
  obtain ⟨x, hx⟩ : ∃ x, chartAt (ℝ × ℝ) y₀ y = x := ⟨_, rfl⟩
  have hqx : q x = y := hx ▸ mk_chartAt_of_mem_source hy.1
  have hfy₀ := angleTorusHeight_eq_cos_chartAt (mem_chart_source (ℝ × ℝ) y₀)
  have hcv : criticalChart y₀ y = signedCoord (chartAt (ℝ × ℝ) y₀ y₀) x := by
    rw [criticalChart_apply, hx]
  subst hqx
  have hxt : x ∈ (chartAt (ℝ × ℝ) y₀).target := hx ▸ (chartAt (ℝ × ℝ) y₀).map_source hy.1
  have hxs : x ∈ (signedCoordChange (chartAt (ℝ × ℝ) y₀ y₀)).source := by
    simpa [hx] using hy.2
  have hsin := sin_chartAt_self_fst_eq_zero hy₀
  -- The field at `q x` is half the sheared field at `x`.
  have hXv : ((2⁻¹ : ℝ) • -mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight (q x) : ℝ × ℝ) =
      (2⁻¹ : ℝ) • shearedTorusField shearedTorusCoeff a x := by
    rw [mgradient_angleTorusHeight_mk]
    exact congrArg _ (neg_neg _)
  rw [mfderiv_criticalChart_mk hxt hxs, hXv, hcv, hfy₀]
  funext i
  rw [coordEquiv_apply, coordEquiv_apply]
  generalize finCongr finrank_prod_real i = j
  have ha₀ : a x.1 = 0 := ha0 _ (le_abs_cos_of_mem_source hsin hxs)
  fin_cases j
  · -- The normal component: `cos t · sin θ / (2 h θ) = 2 cos θ₁ sin t` for `θ = θ₁ + 2t`.
    have ht := mem_signedCoordChange_source.1 hxs
    have hπ : arcsin 5⁻¹ ≤ π / 2 := arcsin_le_pi_div_two _
    rw [abs_lt] at ht
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Prod.smul_fst, smul_eq_mul,
      shearedTorusField_apply, signedCoord_apply]
    rw [shearedTorusCoeff_of_mem_source hsin hxs]
    set t := (x.1 - (chartAt (ℝ × ℝ) y₀ y₀).1) / 2 with ht_def
    have hcos : cos t ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    have hx1 : x.1 = (chartAt (ℝ × ℝ) y₀ y₀).1 + 2 * t := by
      rw [ht_def]
      ring
    rw [hx1, sin_add, hsin, zero_mul, zero_add, sin_two_mul]
    field_simp
  · simp [ha₀]

/-- **Half the negative gradient of `cos θ` for the sheared metric is a pseudo-gradient adapted in
the Morse–Bott sense.** Let the coefficient of `dθ²` be `TauCeti.shearedTorusCoeff` and let the
shear `a` be smooth, `2π`-periodic and zero where `|cos θ| ≥ 9/10`, for instance
`TauCeti.shearedTorusShear A`. Then near each critical circle the sheared metric is `du²/2 + dφ²`
in the signed Morse coordinates `(u, φ - φ₁)` with `u = 2 sin ((θ - θ₁)/2)`, so
`(1/2) (-grad cos θ)` is the linear field `cos θ₁ u ∂_u` of the Morse–Bott normal form of `cos θ`
there. -/
theorem isBottAdaptedPseudoGradient_inv_two_smul_neg_mgradient_angleTorusHeight
    (ha0 : ∀ θ, 9 / 10 ≤ |cos θ| → a θ = 0) :
    letI := shearedTorusRiemannianBundle contDiff_shearedTorusCoeff ha shearedTorusCoeff_pos
      periodic_shearedTorusCoeff hap
    IsBottAdaptedPseudoGradient angleTorusHeight
      fun y ↦ (2⁻¹ : ℝ) • -mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight y := by
  let := shearedTorusRiemannianBundle contDiff_shearedTorusCoeff ha shearedTorusCoeff_pos
    periodic_shearedTorusCoeff hap
  refine ⟨?_, fun y hy ↦ ?_, fun y₀ hy₀ ↦ ⟨criticalMorseBottChart hy₀, fun y hy ↦ ?_⟩⟩
  · have : IsManifold 𝓘(ℝ, ℝ × ℝ) (∞ + 1) 𝕋 := IsManifold.of_le (n := ∞) (by simp)
    exact ContMDiff.const_smul_section
      (contMDiff_neg_mgradient (n := ∞) contMDiff_angleTorusHeight)
  · have hg : mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight y ≠ 0 := by
      rwa [ne_eq, mgradient_eq_zero_iff, mvfderiv_eq_zero_iff]
    rw [map_smul, mvfderiv_apply_neg_mgradient, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (by norm_num) (neg_lt_zero.2 (pow_pos (norm_pos_iff.2 hg) 2))
  · exact coordEquiv_mfderiv_criticalChart ha hap ha0 hy₀ hy

end TauCeti
