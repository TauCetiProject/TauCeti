/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity
public import TauCeti.Geometry.Symplectic.Lagrangian.NormalPrimitive.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Examples: the boundary primitive of `ℝ ⊂ ℂ` and finite energy at a puncture

The removal of boundary singularities of holomorphic curves with totally real boundary uses two
inputs which this file tests on the flat model `L = ℝ ⊂ ℂ`, with `J = i`, the Euclidean metric and
the area form `ω = dx ∧ dy` (`TauCeti.stdComplexSymplecticForm`).

**The normal primitive.** For a maximal totally real subspace `L` the normal primitive
`β_x(ζ) = g(P (J x), P ζ)` (`TauCeti.IsMaximalTotallyReal.normalPrimitive`), with `P` the
projection onto `L` along `J L`, vanishes along `L`, has differential a form taming `J`, and is
bounded by the distance to `L`. For `L = ℝ` and the Euclidean `g`, `P z = re z`, and:

* `β = -y dx` (`normalPrimitive_span_one_apply`, `normalPrimitiveForm_span_one_apply`);
* `dβ = dx ∧ dy`, the standard area form (`symplecticForm_span_one`,
  `extDeriv_normalPrimitiveForm_span_one_apply`);
* the pointwise norm of `β` at `x + i y` is `|y|`, the distance from `x + i y` to `ℝ`
  (`norm_normalPrimitive_span_one`, `infDist_span_one`);
* with the opposite sign, the primitive `y dx` has differential `-dx ∧ dy`, which is negative on
  every complex line `(v, i v)` (`neg_normalPrimitive_sub_neg_normalPrimitive_lt_zero`), so it
  would not give a taming form.

**Finite energy at a puncture.** The removal theorems for a punctured disc
(`TauCeti.SymplecticForm.exists_continuousOn_update_of_finite_energy`) and a punctured half-disc
with boundary on `L` (`TauCeti.SymplecticForm.exists_continuousOn_update_inter_of_finite_energy`)
assume that `‖∂ₛu‖²` is integrable near the puncture.

* A constant map on the punctured half-disc has `∂ₛu = 0`, so energy zero, and it meets every
  hypothesis of the boundary removal theorem with `L = ℝ`; the limit that theorem produces is the
  constant itself (`exists_continuousOn_update_const_of_finite_energy`).
* The holomorphic map `u(z) = 1 / z` (`fderiv_inv_apply_I`) takes real values on the real axis
  (`inv_mem_span_one`), but has `‖∂ₛu‖² = |z|⁻⁴`, whose integral over every punctured half-disc
  about `0` diverges: in polar coordinates it is `∫∫ r⁻³ dr dθ`
  (`lintegral_norm_inv_pow_four_eq_top`). So neither removal
  theorem applies to it (`not_integrableOn_norm_fderivWithin_inv_sq`,
  `not_integrableOn_norm_fderiv_inv_sq`), and indeed `u` has no limit at `0` within the
  half-plane (`not_tendsto_inv_nhdsWithin_inter`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52** (2012), Section 4.5 (removal of singularities, and the primitive
  on a tube around a totally real submanifold).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

namespace TauCeti.Examples.RemovableSingularity

/-! ### The real axis as a maximal totally real subspace -/

/-- A complex number lies on the real axis `ℝ ∙ 1` exactly when its imaginary part vanishes. -/
theorem mem_span_one_iff {z : ℂ} : z ∈ ℝ ∙ (1 : ℂ) ↔ z.im = 0 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨?_, fun h ↦ ⟨z.re, Complex.ext (by simp) (by simp [h])⟩⟩
  rintro ⟨a, rfl⟩
  simp

/-- The image of the real axis under `J = i` is the imaginary axis. -/
theorem mem_map_span_one_iff {z : ℂ} :
    z ∈ (ℝ ∙ (1 : ℂ)).map (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap ↔ z.re = 0 := by
  rw [Submodule.mem_map]
  refine ⟨?_, fun h ↦ ⟨z.im, mem_span_one_iff.2 (by simp), Complex.ext (by simp [h]) (by simp)⟩⟩
  rintro ⟨a, ha, rfl⟩
  simp [mem_span_one_iff.1 ha]

/-- The real axis is a maximal totally real subspace of `ℂ` for `J = i`. -/
theorem isMaximalTotallyReal_span_one :
    IsMaximalTotallyReal (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
      (ℝ ∙ (1 : ℂ)) := by
  rw [isMaximalTotallyReal_iff]
  refine ⟨Submodule.disjoint_def.2 fun z h₁ h₂ ↦ ?_, codisjoint_iff.2 (eq_top_iff.2 fun z _ ↦ ?_)⟩
  · exact Complex.ext (mem_map_span_one_iff.1 h₂) (mem_span_one_iff.1 h₁)
  · refine Submodule.mem_sup.2 ⟨z.re, mem_span_one_iff.2 (by simp), z.im * I,
      mem_map_span_one_iff.2 (by simp), re_add_im z⟩

/-- The projection onto the real axis along the imaginary axis is the real part. -/
theorem projection_span_one_apply (z : ℂ) :
    (ℝ ∙ (1 : ℂ)).projection _ isMaximalTotallyReal_span_one.isCompl z = z.re := by
  have hre : ((z.re : ℂ)) ∈ ℝ ∙ (1 : ℂ) := mem_span_one_iff.2 (by simp)
  have him : (z.im : ℂ) * I ∈
      (ℝ ∙ (1 : ℂ)).map (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap :=
    mem_map_span_one_iff.2 (by simp)
  conv_lhs => rw [← re_add_im z]
  rw [map_add, Submodule.projection_apply_of_mem_left _ hre,
    (Submodule.projection_apply_eq_zero_iff _).2 him, add_zero]

/-! ### The normal primitive of the real axis -/

/-- The Euclidean metric is positive on the real axis. -/
theorem innerₗ_self_pos :
    ∀ a ∈ ℝ ∙ (1 : ℂ), a ≠ 0 → 0 < innerₗ ℂ a a :=
  fun _ _ ha ↦ real_inner_self_pos.2 ha

/-- **The normal primitive of the real axis is `-y dx`**: for the Euclidean metric,
`β_{x + i y}(ζ) = -y re ζ`. -/
theorem normalPrimitive_span_one_apply (z ζ : ℂ) :
    isMaximalTotallyReal_span_one.normalPrimitive (innerₗ ℂ) z ζ = -z.im * ζ.re := by
  rw [IsMaximalTotallyReal.normalPrimitive_apply, projection_span_one_apply,
    projection_span_one_apply]
  simp [AlmostComplexStructure.ofComplexModule_apply, Complex.inner]
  ring

/-- The normal primitive of the real axis as a differential one-form is `-y dx`. -/
theorem normalPrimitiveForm_span_one_apply (z : ℂ) (v : Fin 1 → ℂ) :
    isMaximalTotallyReal_span_one.normalPrimitiveForm (innerₗ ℂ) z v = -z.im * (v 0).re := by
  rw [IsMaximalTotallyReal.normalPrimitiveForm_apply, normalPrimitive_span_one_apply]

/-- **The differential of `-y dx` is `dx ∧ dy`**: the symplectic form of the real axis for the
Euclidean metric is the standard area form of `ℂ`. -/
theorem symplecticForm_span_one :
    isMaximalTotallyReal_span_one.symplecticForm innerₗ_self_pos =
      stdComplexSymplecticForm := by
  refine SymplecticForm.toBilinForm_injective (LinearMap.ext₂ fun v w ↦ ?_)
  -- Evaluating a symplectic form is evaluating its underlying bilinear form.
  change isMaximalTotallyReal_span_one.symplecticForm innerₗ_self_pos v w =
    stdComplexSymplecticForm v w
  rw [IsMaximalTotallyReal.symplecticForm_apply, normalPrimitive_span_one_apply,
    normalPrimitive_span_one_apply, stdComplexSymplecticForm_apply]
  ring

/-- The exterior derivative of the normal primitive `-y dx` of the real axis is `dx ∧ dy`. -/
theorem extDeriv_normalPrimitiveForm_span_one_apply (z : ℂ) (v : Fin 2 → ℂ) :
    extDeriv (isMaximalTotallyReal_span_one.normalPrimitiveForm (innerₗ ℂ)) z v =
      (v 0).re * (v 1).im - (v 0).im * (v 1).re := by
  rw [IsMaximalTotallyReal.extDeriv_normalPrimitiveForm_apply _ innerₗ_self_pos,
    symplecticForm_span_one, stdComplexSymplecticForm_apply]

/-- **The pointwise norm of `-y dx` at `x + i y` is `|y|`.** -/
theorem norm_normalPrimitive_span_one (z : ℂ) :
    ‖LinearMap.toContinuousLinearMap
        (isMaximalTotallyReal_span_one.normalPrimitive (innerₗ ℂ) z)‖ = |z.im| := by
  have h : LinearMap.toContinuousLinearMap
      (isMaximalTotallyReal_span_one.normalPrimitive (innerₗ ℂ) z) = (-z.im) • reCLM := by
    ext ζ
    rw [LinearMap.coe_toContinuousLinearMap', normalPrimitive_span_one_apply]
    simp
  rw [h, norm_smul, reCLM_norm, mul_one, Real.norm_eq_abs, abs_neg]

/-- **The distance from `x + i y` to the real axis is `|y|`.** -/
theorem infDist_span_one (z : ℂ) : infDist z (ℝ ∙ (1 : ℂ) : Set ℂ) = |z.im| := by
  have hre : (z.re : ℂ) ∈ (ℝ ∙ (1 : ℂ) : Set ℂ) := mem_span_one_iff.2 (by simp)
  refine le_antisymm ((infDist_le_dist_of_mem hre).trans_eq ?_)
    ((le_infDist ⟨_, hre⟩).2 fun y hy ↦ ?_)
  · have : z - z.re = z.im * I := Complex.ext (by simp) (by simp)
    rw [dist_eq_norm, this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  · have him : (z - y).im = z.im := by simp [mem_span_one_iff.1 hy]
    rw [dist_eq_norm, ← him]
    exact abs_im_le_norm _

/-- **The opposite sign gives a negative form.** The primitive `y dx = -β` has differential
`(-β)_v(w) - (-β)_w(v) = -(dx ∧ dy)(v, w)`, which is negative on every complex line `(v, i v)`,
`v ≠ 0`. -/
theorem neg_normalPrimitive_sub_neg_normalPrimitive_lt_zero {v : ℂ} (hv : v ≠ 0) :
    (-isMaximalTotallyReal_span_one.normalPrimitive (innerₗ ℂ)) v (I * v) -
      (-isMaximalTotallyReal_span_one.normalPrimitive (innerₗ ℂ)) (I * v) v < 0 := by
  simp only [LinearMap.neg_apply, normalPrimitive_span_one_apply, mul_re, I_re, I_im, mul_im]
  have h := normSq_pos.2 hv
  rw [normSq_apply] at h
  nlinarith

/-! ### A constant half-disc -/

/-- **A constant half-disc has a removable puncture.** For `c, x₀ ∈ ℝ` the constant map `c` on the
punctured half-disc about `x₀` has `∂ₛu = 0`, hence energy zero, and with boundary values on
`L = ℝ` it meets every hypothesis of the boundary removal theorem
`TauCeti.SymplecticForm.exists_continuousOn_update_inter_of_finite_energy`, for `J = i`, the
Euclidean metric and `ω = dx ∧ dy`. The limit that theorem produces is `c`, so the filled map is
the constant `c` on the half-disc. -/
theorem exists_continuousOn_update_const_of_finite_energy (c x₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    (∀ z, ‖fderivWithin ℝ (fun _ : ℂ ↦ (c : ℂ)) {z | 0 ≤ z.im} z 1‖ ^ 2 = 0) ∧
      ∃ q : ℂ, q = c ∧ Tendsto (fun _ : ℂ ↦ (c : ℂ)) (𝓝[{z | 0 ≤ z.im} \ {(x₀ : ℂ)}] x₀) (𝓝 q) ∧
        ContinuousOn (Function.update (fun _ : ℂ ↦ (c : ℂ)) x₀ q)
          ({z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) R) := by
  have henergy (z : ℂ) : ‖fderivWithin ℝ (fun _ : ℂ ↦ (c : ℂ)) {z | 0 ≤ z.im} z 1‖ ^ 2 = 0 := by
    simp [fderivWithin_const_apply]
  refine ⟨henergy, ?_⟩
  -- The constant structure `J = i`.
  let J : ℂ → ℂ →L[ℝ] ℂ := fun _ ↦ I • ContinuousLinearMap.id ℝ ℂ
  have hJ (p v : ℂ) : J p v = I * v := by simp [J]
  have hL : ∀ v ∈ ℝ ∙ (1 : ℂ), v.im = 0 := fun _ hv ↦ mem_span_one_iff.1 hv
  obtain ⟨q, ⟨hqc, -⟩, hlim, hcont, -⟩ :=
    SymplecticForm.exists_continuousOn_update_inter_of_finite_energy (ω := stdComplexSymplecticForm)
      (J₀ := AlmostComplexStructure.ofComplexModule ℂ) (J := J) (W := univ) (K := {(c : ℂ)})
      (L := ℝ ∙ (1 : ℂ)) (c := 1) (u := fun _ : ℂ ↦ (c : ℂ)) (x₀ := (x₀ : ℂ))
      (fun v w ↦ by simp [AlmostComplexStructure.ofComplexModule_apply, Complex.inner]; ring)
      one_pos hR isOpen_univ contDiffOn_const isCompact_singleton (subset_univ _)
      (fun _ _ v ↦ by simp [hJ, ← mul_assoc])
      (fun _ _ v hv w hw ↦ by simp [hJ, Complex.inner, hL v hv, hL w hw])
      (fun v hv w hw ↦ by simp [hL v hv, hL w hw]) (by simp) contDiffOn_const
      (fun _ _ ↦ by simp [fderivWithin_const_apply])
      (fun _ _ _ ↦ mem_span_one_iff.2 (by simp)) (fun _ _ ↦ rfl)
      (fun _ _ v ↦ by
        simp only [hJ, stdComplexSymplecticForm_apply, one_mul, ← normSq_eq_norm_sq, normSq_apply,
          mul_re, I_re, I_im, mul_im]
        exact le_of_eq (by ring))
      (by simp_rw [henergy]; exact integrableOn_zero)
  exact ⟨q, hqc, hlim, hcont⟩

/-! ### The map `1 / z` has infinite energy near `0` -/

/-- The derivative of `u(z) = 1 / z` in the direction `∂ₛ` is `u'(z) = -1 / z²`. -/
theorem fderiv_inv_apply_one {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (fun w : ℂ ↦ w⁻¹) z 1 = -(z ^ 2)⁻¹ := by
  rw [((hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

/-- The map `u(z) = 1 / z` solves the Cauchy–Riemann equation `∂ₜu = i ∂ₛu` away from `0`. -/
theorem fderiv_inv_apply_I {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (fun w : ℂ ↦ w⁻¹) z I = I * fderiv ℝ (fun w : ℂ ↦ w⁻¹) z 1 := by
  rw [((hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

/-- The map `u(z) = 1 / z` takes the real axis to the real axis. -/
theorem inv_mem_span_one {z : ℂ} (hz : z ∈ ℝ ∙ (1 : ℂ)) : z⁻¹ ∈ ℝ ∙ (1 : ℂ) :=
  mem_span_one_iff.2 (by simp [mem_span_one_iff.1 hz])

/-- The energy density of `u(z) = 1 / z` is `‖∂ₛu‖² = |z|⁻⁴`. -/
theorem norm_fderiv_inv_apply_one_sq {z : ℂ} (hz : z ≠ 0) :
    ‖fderiv ℝ (fun w : ℂ ↦ w⁻¹) z 1‖ ^ 2 = ‖z‖⁻¹ ^ 4 := by
  rw [fderiv_inv_apply_one hz, norm_neg, norm_inv, norm_pow, inv_pow, inv_pow, ← pow_mul]

/-- On the closed upper half-plane, the derivative of `1 / z` within the half-plane is its
derivative, away from `0`. -/
theorem fderivWithin_inv_eq_fderiv {z : ℂ} (hz : z ∈ {z : ℂ | 0 ≤ z.im}) (hz₀ : z ≠ 0) :
    fderivWithin ℝ (fun w : ℂ ↦ w⁻¹) {z | 0 ≤ z.im} z = fderiv ℝ (fun w : ℂ ↦ w⁻¹) z := by
  refine ((hasDerivAt_inv hz₀).hasFDerivAt.restrictScalars ℝ).differentiableAt.fderivWithin ?_
  simpa using IsOpen.uniqueDiffOn_inter_setOf_im_nonneg isOpen_univ z ⟨mem_univ z, hz⟩

/-- `∫₀^R r⁻³ dr = ∞`. -/
theorem lintegral_Ioo_inv_pow_three_eq_top {R : ℝ} (hR : 0 < R) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r⁻¹ ^ 3) = ∞ := by
  by_contra h
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 R)] fun r : ℝ ↦ r⁻¹ ^ 3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact pow_nonneg (inv_nonneg.2 hr.1.le) 3
  have hint : IntegrableOn (fun r : ℝ ↦ r⁻¹ ^ 3) (Ioo 0 R) :=
    ⟨(measurable_inv.pow_const 3).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnonneg).2 (lt_top_iff_ne_top.2 h)⟩
  have hrpow : IntegrableOn (fun r : ℝ ↦ r ^ (-3 : ℝ)) (Ioo 0 R) :=
    hint.congr_fun (fun r hr ↦ by
      dsimp only
      rw [Real.rpow_neg hr.1.le, inv_pow]
      norm_cast) measurableSet_Ioo
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hR).1 hrpow
  norm_num at this

/-- **The integral of `|z|⁻⁴` over a punctured half-disc about `0` diverges.** In polar coordinates
`z = r e^{iθ}` it is at least `∫₀^π ∫₀^R r⁻⁴ r dr dθ = π ∫₀^R r⁻³ dr = ∞`. -/
theorem lintegral_norm_inv_pow_four_eq_top {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in {z : ℂ | 0 ≤ z.im} ∩ (ball 0 R \ {0}), ENNReal.ofReal (‖z‖⁻¹ ^ 4) = ∞ := by
  set S : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ (ball 0 R \ {0})
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const continuous_im).measurableSet.inter
      (measurableSet_ball.diff (measurableSet_singleton 0))
  set F : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z‖⁻¹ ^ 4)
  set A : Set (ℝ × ℝ) := Ioo 0 R ×ˢ Ioo 0 π
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  -- In polar coordinates, the sector `A` lies in `S`, where the integrand is `r⁻³`.
  have hEq : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1⁻¹ ^ 3))
      (fun p ↦ ENNReal.ofReal p.1 • S.indicator F (Complex.polarCoord.symm p)) A := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [norm_polarCoord_symm, abs_of_pos hr.1]
    have hmem : Complex.polarCoord.symm (r, θ) ∈ S := by
      refine ⟨?_, by rw [mem_ball_zero_iff, hnorm]; exact hr.2, ?_⟩
      · simpa [Complex.polarCoord_symm_apply, ← ofReal_sin] using
          mul_nonneg hr.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)
      · rw [mem_singleton_iff, ← norm_eq_zero, hnorm]
        exact hr.1.ne'
    simp only [indicator_of_mem hmem, F, hnorm, smul_eq_mul]
    rw [← ENNReal.ofReal_mul hr.1.le]
    congr 1
    field_simp
  have hsub : A ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact prod_mono (Ioo_subset_Ioi_self) (Ioo_subset_Ioo_left (by linarith [Real.pi_pos]))
  have hmeas : Measurable fun r : ℝ ↦ ENNReal.ofReal (r⁻¹ ^ 3) :=
    ENNReal.measurable_ofReal.comp (measurable_inv.pow_const 3)
  -- The integral over the sector factors as `(∫₀^R r⁻³ dr) · π`.
  have hprod : ∫⁻ p in A, ENNReal.ofReal (p.1⁻¹ ^ 3) = ∞ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1⁻¹ ^ 3))
        (hmeas.comp measurable_fst).aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    rw [lintegral_mul_const _ hmeas, lintegral_Ioo_inv_pow_three_eq_top hR]
    exact ENNReal.top_mul (by simp [Real.pi_pos])
  refine top_unique ?_
  rw [← hprod, ← lintegral_indicator hS, ← Complex.lintegral_comp_polarCoord_symm,
    setLIntegral_congr_fun hA hEq]
  exact lintegral_mono_set hsub

/-- `|z|⁻⁴` is not integrable on a punctured half-disc about `0`. -/
theorem not_integrableOn_norm_inv_pow_four {R : ℝ} (hR : 0 < R) :
    ¬IntegrableOn (fun z : ℂ ↦ ‖z‖⁻¹ ^ 4) ({z : ℂ | 0 ≤ z.im} ∩ (ball 0 R \ {0})) := by
  intro h
  have := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ by positivity)).1 h.2
  rw [lintegral_norm_inv_pow_four_eq_top hR] at this
  exact lt_irrefl _ this

/-- **The boundary removal theorem does not apply to `1 / z`.** On every half-disc about `0`, the
energy density `‖∂ₛu‖²` of `u(z) = 1 / z`, with derivatives within the closed upper half-plane, is
not integrable: this is the hypothesis `henergy` of
`TauCeti.SymplecticForm.exists_continuousOn_update_inter_of_finite_energy`. The map solves the
Cauchy–Riemann equation (`fderiv_inv_apply_I`) and is real on the real axis (`inv_mem_span_one`),
so its boundary values lie on `L = ℝ`; its image is also unbounded. -/
theorem not_integrableOn_norm_fderivWithin_inv_sq {R : ℝ} (hR : 0 < R) :
    ¬IntegrableOn (fun z ↦ ‖fderivWithin ℝ (fun w : ℂ ↦ w⁻¹) {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z : ℂ | 0 ≤ z.im} ∩ ball 0 R) := by
  refine fun h ↦ not_integrableOn_norm_inv_pow_four hR ?_
  refine (h.mono_set (inter_subset_inter_right _ sdiff_subset)).congr_fun (fun z hz ↦ ?_)
    ((isClosed_le continuous_const continuous_im).measurableSet.inter
      (measurableSet_ball.diff (measurableSet_singleton 0)))
  dsimp only
  rw [fderivWithin_inv_eq_fderiv hz.1 hz.2.2, norm_fderiv_inv_apply_one_sq hz.2.2]

/-- **The interior removal theorem does not apply to `1 / z`.** On every disc about `0`, the energy
density `‖∂ₛu‖²` of `u(z) = 1 / z` is not integrable: this is the hypothesis `henergy` of
`TauCeti.SymplecticForm.exists_continuousOn_update_of_finite_energy`. -/
theorem not_integrableOn_norm_fderiv_inv_sq {R : ℝ} (hR : 0 < R) :
    ¬IntegrableOn (fun z ↦ ‖fderiv ℝ (fun w : ℂ ↦ w⁻¹) z 1‖ ^ 2) (ball 0 R) := by
  refine fun h ↦ not_integrableOn_norm_inv_pow_four hR ?_
  refine (h.mono_set (inter_subset_right.trans sdiff_subset)).congr_fun (fun z hz ↦ ?_)
    ((isClosed_le continuous_const continuous_im).measurableSet.inter
      (measurableSet_ball.diff (measurableSet_singleton 0)))
  exact norm_fderiv_inv_apply_one_sq hz.2.2

/-- The map `1 / z` has no limit at `0` within the closed upper half-plane: it tends to infinity.
So the conclusion of the removal theorem fails for it, as it must, since its energy diverges. -/
theorem not_tendsto_inv_nhdsWithin_inter (q : ℂ) :
    ¬Tendsto (fun z : ℂ ↦ z⁻¹) (𝓝[{z : ℂ | 0 ≤ z.im} \ {0}] 0) (𝓝 q) := by
  have hne : (𝓝[{z : ℂ | 0 ≤ z.im} \ {0}] (0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_seq_limit.2
      ⟨fun n ↦ ((n : ℝ) + 1)⁻¹ * I, fun n ↦ ⟨?_, ?_⟩, ?_⟩)
    · simp only [mem_ofPred_eq, mul_im, I_re, mul_zero, I_im, mul_one]
      norm_cast
      positivity
    · exact mem_singleton_iff.not.2 (mul_ne_zero (by norm_cast; positivity) I_ne_zero)
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.ofReal).mul_const I
  have hcob : Tendsto (fun z : ℂ ↦ z⁻¹) (𝓝[{z : ℂ | 0 ≤ z.im} \ {0}] 0) (Bornology.cobounded ℂ) :=
    tendsto_inv₀_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun z hz ↦ hz.2)
  exact hcob.not_tendsto (disjoint_nhds_cobounded q).symm

end TauCeti.Examples.RemovableSingularity
