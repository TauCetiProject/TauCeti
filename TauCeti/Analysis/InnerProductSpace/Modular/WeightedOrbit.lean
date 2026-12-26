/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.Modular.RegularizedOrbits
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OrbitIntegral
import TauCeti.Analysis.Contour.StripIntegral
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Fourier.WeightedSechUniqueness

/-!
# Weighted modular orbit integrals

The weighted integral of the matrix coefficients of the orbit of `Y` recovers
the matrix coefficients of a solution `X` of the bounded projection relation.
The weight `exp(-θt) / (2 cosh(πt))` is integrable for `|Re θ| < π` because
it decays exponentially at both ends of the real line. The two boundary phases
are reciprocal for every complex `θ` and conjugate for real `θ`.

The strip extension gives the coefficient identity on the range of `T`.
Reflection in the first argument compensates for conjugate linearity of the
inner product. Density and joint continuity extend the identity to all pairs
of vectors. Only scalar coefficients are integrated.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Lemma 4.7.
* The pairing and strip extension adapt Bora Basa's
  `OperatorAlgebras.VectorStates.Orbits` and `ModularTheory.TomitaTakesaki.Commutation`.
-/

namespace TauCeti.Modular

open scoped InnerProductSpace

private theorem bounded_pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X : H →L[ℂ] H) {F G : ℂ → H} {S D : Set ℂ}
    (hF : Bornology.IsBounded (F '' D)) (hG : Bornology.IsBounded (G '' D))
    {r : ℂ → ℂ} (hr : Set.MapsTo r S D) (hs : Set.MapsTo star S S) :
    Bornology.IsBounded ((fun z => inner ℂ (F (r (star z))) (X (G (r z)))) '' S) := by
  obtain ⟨k, hk⟩ := isBounded_iff_forall_norm_le.mp hF
  obtain ⟨m, hm⟩ := isBounded_iff_forall_norm_le.mp hG
  refine isBounded_iff_forall_norm_le.mpr ⟨k * (‖X‖ * m), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h₁ := hk _ ⟨_, hr (hs hz), rfl⟩
  have h₂ := hm _ ⟨_, hr hz, rfl⟩
  exact (norm_inner_le_norm _ _).trans (mul_le_mul h₁
    ((X.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans h₁))

private theorem centered_strip_maps :
    let a := (1 / 2 : ℝ)
    let S := {z : ℂ | -a ≤ z.im ∧ z.im ≤ a}
    let D := {z : ℂ | -a < z.im ∧ z.im < a}
    let r := fun z : ℂ => -z - (a : ℂ) * Complex.I
    Set.MapsTo r S {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0} ∧
    Set.MapsTo r D {z : ℂ | -1 < z.im ∧ z.im < 0} ∧
    Set.MapsTo star S S ∧ Set.MapsTo star D D := by
  intro a S D r
  have ri (z : ℂ) : (r z).im = -z.im - a := by simp [r]
  unfold Set.MapsTo S D
  simp only [Set.mem_ofPred_eq, ri, Complex.star_def, Complex.conj_im]
  unfold a
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro z ⟨h, k⟩ <;> constructor <;> linarith

/-- There is a bounded continuous scalar function on `|Im z| ≤ 1/2`, holomorphic in the
interior, whose value at each real `t` is the matrix coefficient of `X` on the orbits of
`T u` and `T v` at time `-t`. At `t + i/2` the inputs are `P u` and `v - P v`, and at
`t - i/2` they are `u - P u` and `P v`, all at the same time `-t`. -/
public theorem HasRegularizedStripExtension.exists_centered_inner_extension
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → H ≃ₗᵢ[ℂ] H} {P T : H →L[ℂ] H} (hw : HasRegularizedStripExtension U P T)
    (X : H →L[ℂ] H) (u v : H) :
    ∃ A : ℂ → ℂ,
      ContinuousOn A {z : ℂ | -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2} ∧
      Bornology.IsBounded (A '' {z : ℂ | -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2}) ∧
      DifferentiableOn ℂ A {z : ℂ | -(1 / 2 : ℝ) < z.im ∧ z.im < 1 / 2} ∧
      (∀ t : ℝ, A t = ⟪U (-t) (T u), X (U (-t) (T v))⟫_ℂ) ∧
      (∀ t : ℝ, A ((t : ℂ) + Complex.I / 2) =
        ⟪U (-t) (P u), X (U (-t) (v - P v))⟫_ℂ) ∧
      (∀ t : ℝ, A ((t : ℂ) - Complex.I / 2) =
        ⟪U (-t) (u - P u), X (U (-t) (P v))⟫_ℂ) := by
  let a := (1 / 2 : ℝ)
  let D := {z : ℂ | -a < z.im ∧ z.im < a}
  let r := fun z : ℂ => -z - (a : ℂ) * Complex.I
  obtain ⟨rs, rd, ss, sd⟩ := centered_strip_maps
  have od : IsOpen D := isOpen_Ioo.preimage Complex.continuous_im
  have dr : Differentiable ℂ r := by unfold r; fun_prop
  obtain ⟨F, cF, bF, dF, tF, mF, lF⟩ := hw.exists_extension u
  obtain ⟨G, cG, bG, dG, tG, mG, lG⟩ := hw.exists_extension v
  have sz (t : ℝ) : star ((t : ℂ) + Complex.I / 2) = (t : ℂ) - Complex.I / 2 := by
    simp [sub_eq_add_neg, neg_div]
  have shift_top (t : ℝ) : r ((t : ℂ) + Complex.I / 2) =
      ((-t : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * Complex.I := by
    unfold r a
    push_cast
    ring
  have shift_bottom (t : ℝ) : r ((t : ℂ) - Complex.I / 2) = ((-t : ℝ) : ℂ) := by
    unfold r a
    push_cast
    ring
  refine ⟨fun z => inner ℂ (F (r (star z))) (X (G (r z))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((cF.comp dr.continuous.continuousOn rs).comp continuous_star.continuousOn ss).inner
      (X.continuous.comp_continuousOn (cG.comp dr.continuous.continuousOn rs))
  · exact bounded_pairing X bF bG rs ss
  · intro z hz
    have hf := (dF.comp dr.differentiableOn rd).differentiableAt (od.mem_nhds (sd hz))
    have hg := (dG.comp dr.differentiableOn rd).differentiableAt (od.mem_nhds hz)
    exact (hf.hasDerivAt.inner_comp_conj
      (X.differentiableAt.comp _ hg).hasDerivAt).differentiableAt.differentiableWithinAt
  · intro t
    simp only [r, Complex.star_def, Complex.conj_ofReal, a, ← Complex.ofReal_neg, mF, mG]
  · intro t
    simp only [sz, shift_top, shift_bottom, tF, lG]
  · intro t
    have sw : star ((t : ℂ) - Complex.I / 2) = (t : ℂ) + Complex.I / 2 := by
      rw [← sz, star_star]
    simp only [sw, shift_top, shift_bottom, lF, tG]

open MeasureTheory Filter Topology Set
open scoped Real InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem coefficient_identity (P T Y X : H →L[ℂ] H) (θ : ℂ)
    (hP : IsSelfAdjoint P) (hT : IsSelfAdjoint T)
    (he : T * Y * T = Complex.exp (θ * Complex.I / 2) • ((1 - P) * X * P) +
      Complex.exp (-θ * Complex.I / 2) • (P * X * (1 - P)))
    (u v : H) :
    Complex.exp (-θ * Complex.I / 2) * ⟪P u, X (v - P v)⟫_ℂ +
      Complex.exp (θ * Complex.I / 2) * ⟪u - P u, X (P v)⟫_ℂ =
      ⟪T u, Y (T v)⟫_ℂ := by
  have p (x y : H) : ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := hP.isSymmetric x y
  have t (x y : H) : ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := hT.isSymmetric x y
  rw [t, ← mul_apply_eq_comp T Y, ← mul_apply_eq_comp (T * Y) T, he]
  simp only [add_apply, smul_apply, mul_apply_eq_comp, sub_apply, one_apply_eq_self,
    inner_add_right, inner_smul_right, inner_sub_left, inner_sub_right, p, add_comm]

/-- On the regularized range the strip identity gives the weighted coefficient
directly, without a density hypothesis. -/
private theorem integral_weighted_orbit_eq_inner_range (U : ℝ → H ≃ₗᵢ[ℂ] H) (P T Y X : H →L[ℂ] H)
    (θ : ℂ) (hθ : |θ.re| < π) (hzero : ∀ x, U 0 x = x)
    (hw : HasRegularizedStripExtension U P T) (hP : IsSelfAdjoint P) (hT : IsSelfAdjoint T)
    (hUP : ∀ t x, U t (P x) = P (U t x)) (hUT : ∀ t x, U t (T x) = T (U t x))
    (he : T * Y * T = Complex.exp (θ * Complex.I / 2) • ((1 - P) * X * P) +
      Complex.exp (-θ * Complex.I / 2) • (P * X * (1 - P)))
    (u v : H) :
    (∫ t : ℝ, Complex.exp (-θ * t) * ⟪U (-t) (T u), Y (U (-t) (T v))⟫_ℂ /
      (2 * (Real.cosh (π * t) : ℂ))) = ⟪T u, X (T v)⟫_ℂ := by
  obtain ⟨A, hAc, hAb, hAd, hAm, hAt, hAl⟩ :=
    hw.exists_centered_inner_extension X u v
  have hAz : A 0 = ⟪T u, X (T v)⟫_ℂ := by
    simpa only [Complex.ofReal_zero, neg_zero, hzero] using hAm 0
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hAb
  have bound : ∃ M : ℝ, ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2 →
      ‖A z‖ ≤ M * Real.exp (0 * |z.re|) :=
    ⟨C, fun z hz => by simpa using hC _ ⟨z, hz, rfl⟩⟩
  rw [← hAz, ← (TauCeti.Contour.integral_weighted_boundary_strip_eq_center A hAc hAd θ
    (b := 0) (by simpa using hθ) bound).2]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [smul_eq_mul, div_mul_eq_mul_div, hAt, hAl, map_sub (U (-t)), hUP, hUT,
    coefficient_identity P T Y X θ hP hT he]

/-- **Weighted orbit formula** (Rieffel–van Daele, Lemma 4.7).
For a solution `X` of the projection relation, the scalar integrand is absolutely
integrable and the integral equals the corresponding matrix coefficient of `X`.
This holds for arbitrary vectors and complex weights with `|Re θ| < π`. -/
public theorem integral_weighted_orbit_eq_inner (U : ℝ → H ≃ₗᵢ[ℂ] H) (P T Y X : H →L[ℂ] H)
    (θ : ℂ) (hθ : |θ.re| < π) (hzero : ∀ x, U 0 x = x)
    (hw : HasRegularizedStripExtension U P T) (hP : IsSelfAdjoint P) (hT : IsSelfAdjoint T)
    (hUP : ∀ t x, U t (P x) = P (U t x)) (hUT : ∀ t x, U t (T x) = T (U t x))
    (he : T * Y * T = Complex.exp (θ * Complex.I / 2) • ((1 - P) * X * P) +
      Complex.exp (-θ * Complex.I / 2) • (P * X * (1 - P)))
    (u v : H) :
    let f := fun t : ℝ => Complex.exp (-θ * t) * ⟪U (-t) u, Y (U (-t) v)⟫_ℂ /
      (2 * (Real.cosh (π * t) : ℂ))
    Integrable f ∧ (∫ t : ℝ, f t) = ⟪u, X v⟫_ℂ := by
  let k (t : ℝ) := Complex.exp (-θ * t) / (2 * (Real.cosh (π * t) : ℂ))
  have hk : Integrable k := by
    have hone : AEStronglyMeasurable (fun _ : ℝ => (1 : ℂ)) volume := aestronglyMeasurable_const
    simpa only [k, smul_eq_mul, mul_one] using
      hone.integrable_exp_div_cosh_smul (C := 1) (by simp) hθ
  have hc (a : H) : Continuous (fun t => U (-t) a) := (hw.continuous a).comp continuous_neg
  obtain ⟨hi, cg⟩ := hk.integrable_and_continuous_integral_inner_map
    (fun t => (U (-t)).toLinearIsometry) Y
    (fun a b => ((hc a).inner (Y.continuous.comp (hc b))).aestronglyMeasurable)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, k, div_mul_eq_mul_div] at hi cg
  refine ⟨hi u v, ?_⟩
  exact (hw.denseRange hT.isStarNormal).induction_on₂
    (p := fun x y => (∫ t : ℝ, Complex.exp (-θ * t) * ⟪U (-t) x, Y (U (-t) y)⟫_ℂ /
      (2 * (Real.cosh (π * t) : ℂ))) = ⟪x, X y⟫_ℂ)
    (isClosed_eq cg (by fun_prop))
    (integral_weighted_orbit_eq_inner_range U P T Y X θ hθ hzero hw hP hT hUP hUT he) u v

end TauCeti.Modular
