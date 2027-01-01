/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Analysis.Complex.Polynomial.Circle
import TauCeti.Analysis.Polynomial.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Geometry.Euclidean.IntegralGeometry.Crofton
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Spijker's lemma

For a complex rational function `r = p / q` of degree at most `N`, Spijker's lemma bounds the
derivative-norm integral `∫ θ in 0..2π, ‖deriv (fun s ↦ p(e^{is}) / q(e^{is})) θ‖` (and its
analogues on arcs, general circles, line segments, and full lines) by `2 * π * N` times the
maximum modulus of `r` on the curve, with equality for `r(z) = z ^ N` on the unit circle.
Geometrically, this derivative-norm integral equals the arc length of the image curve after
continuously extending `p / q` across any removable singularities. No pole-free hypothesis on `q`
is needed: cancelling `gcd p q` rules out genuine poles under a uniform bound, while removable
singularities alter the derivative only on a finite set of measure zero.

The proof combines Crofton's bounded-multiplicity projection bound
(`ContinuousOn.eVariationOn_le_of_encard_inner_preimage_le`), the variation bound for the
derivative norm (`TauCeti.lintegral_enorm_deriv_le_eVariationOn`), and a degree `2 * N` polynomial
equation bounding each real-projection fiber by `2 * N` (via `TauCeti.reversedPoly` on circles and
coefficient conjugation on lines).

## Main results

* `Polynomial.integral_norm_deriv_rational_arc_le`, `Polynomial.integral_norm_deriv_rational_le`,
  `Polynomial.integral_norm_deriv_rational_circleMap_le`,
  `Polynomial.integral_norm_deriv_rational_eval_circleMap_le`: Spijker's lemma on arcs and circles.
* `Polynomial.integral_norm_deriv_rational_line_Icc_le`,
  `Polynomial.integrable_norm_deriv_rational_line`,
  `Polynomial.integral_norm_deriv_rational_line_le`: Spijker's lemma on segments and full lines.

## References

* M. N. Spijker, *On a conjecture by LeVeque and Trefethen related to the Kreiss matrix theorem*,
  BIT 31 (1991), 551–555.
* L. N. Trefethen and M. Embree, *Spectra and Pseudospectra*, Princeton University Press, 2005.
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial Set
open scoped ENNReal RealInnerProductSpace

namespace Polynomial

/-! ### Level-set polynomial, fiber bounds, and removable singularities -/

private lemma levelPoly_props {p q pS qS : ℂ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N)
    (hpS : pS.natDegree ≤ N) (hqS : qS.natDegree ≤ N) (w : ℂ) (y : ℝ) :
    let Q : ℂ[X] :=
      C w * p * qS + C (starRingEnd ℂ w) * pS * q - C ((2 * y : ℝ) : ℂ) * q * qS
    Q.natDegree ≤ 2 * N ∧ ∀ (z φ : ℂ),
      pS.eval z = φ * starRingEnd ℂ (p.eval z) → qS.eval z = φ * starRingEnd ℂ (q.eval z) →
      Q.eval z = φ * ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) *
        ((2 * ((w * (p.eval z / q.eval z)).re - y) : ℝ) : ℂ) := by
  intro Q
  refine ⟨(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans (by linarith [natDegree_C_mul_le w p]))
      (natDegree_mul_le.trans (by linarith [natDegree_C_mul_le (starRingEnd ℂ w) pS]))))
    (natDegree_mul_le.trans (by linarith [natDegree_C_mul_le ((2 * y : ℝ) : ℂ) q]))), ?_⟩
  intro z φ hpSe hqSe
  rcases eq_or_ne (q.eval z) 0 with hqz | hqz
  · simp [Q, hqz, hqSe]
  have hre : (2 : ℂ) * ((w * (p.eval z / q.eval z)).re : ℂ) =
      w * (p.eval z / q.eval z) + starRingEnd ℂ (w * (p.eval z / q.eval z)) := by
    simpa using (Complex.add_conj (w * (p.eval z / q.eval z))).symm
  simp only [Q, eval_sub, eval_add, eval_mul, eval_C, hpSe, hqSe]
  push_cast
  rw [mul_sub, hre, ← Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', map_mul,
    map_div₀]
  field_simp [hqz, star_ne_zero.mpr hqz]

private lemma encard_preimage_inner_rational_le {p q pS qS : ℂ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N)
    (hpS : pS.natDegree ≤ N) (hqS : qS.natDegree ≤ N)
    {γ φ : ℝ → ℂ} {S : Set ℝ} (hinj : InjOn γ S)
    (hpS_eq : ∀ t ∈ S, pS.eval (γ t) = φ t * starRingEnd ℂ (p.eval (γ t)))
    (hqS_eq : ∀ t ∈ S, qS.eval (γ t) = φ t * starRingEnd ℂ (q.eval (γ t)))
    {z₀ φ₀ : ℂ} (hφ₀ : φ₀ ≠ 0) (hq₀ : q.eval z₀ ≠ 0)
    (hpS₀ : pS.eval z₀ = φ₀ * starRingEnd ℂ (p.eval z₀))
    (hqS₀ : qS.eval z₀ = φ₀ * starRingEnd ℂ (q.eval z₀))
    {u : ℂ} {y : ℝ} (hne : ⟪u, p.eval z₀ / q.eval z₀⟫ ≠ y) :
    (S ∩ (fun t ↦ ⟪u, p.eval (γ t) / q.eval (γ t)⟫) ⁻¹' {y}).encard ≤ (2 * N : ℕ) := by
  classical
  let w : ℂ := starRingEnd ℂ u
  have hinner (z : ℂ) : ⟪u, z⟫ = (w * z).re := by simp [Complex.inner, w, mul_comm]
  let Q : ℂ[X] :=
    C w * p * qS + C (starRingEnd ℂ w) * pS * q - C ((2 * y : ℝ) : ℂ) * q * qS
  obtain ⟨hQdeg, hQeval⟩ := levelPoly_props hp hq hpS hqS w y
  have hQne : Q ≠ 0 := fun h0 ↦ by
    have hev : Q.eval z₀ = _ := hQeval z₀ φ₀ hpS₀ hqS₀
    rw [h0, eval_zero] at hev
    have h3 : 2 * ((w * (p.eval z₀ / q.eval z₀)).re - y) = 0 := by
      exact_mod_cast (mul_eq_zero.mp hev.symm).resolve_left <| mul_ne_zero hφ₀ <| by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hq₀)
    exact hne (by rw [hinner]; linarith)
  refine (encard_le_encard_of_injOn (f := γ) (t := (Q.roots.toFinset : Set ℂ)) (fun t ht ↦ ?_)
    (hinj.mono inter_subset_left)).trans ?_
  · have hty : ⟪u, p.eval (γ t) / q.eval (γ t)⟫ = y := ht.right
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQne, IsRoot.def,
      hQeval (γ t) (φ t) (hpS_eq t ht.left) (hqS_eq t ht.left), ← hinner, hty]
    simp
  · rw [encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans hQdeg)

private lemma coprime_den_ne_zero_and_bound {g p₁ q₁ : ℂ[X]} {γ : ℝ → ℂ} {u v M : ℝ}
    (huv : u < v) (hγ : ContinuousOn γ (Icc u v))
    (hcop : ∀ t ∈ Icc u v, p₁.eval (γ t) = 0 → q₁.eval (γ t) ≠ 0)
    (hS : volume {t ∈ Icc u v | (g * q₁).eval (γ t) = 0} = 0)
    (hM : ∀ t ∈ Icc u v, ‖(g * p₁).eval (γ t) / (g * q₁).eval (γ t)‖ ≤ M) :
    (∀ t₀ ∈ Icc u v, q₁.eval (γ t₀) ≠ 0) ∧
      (∀ t₀ ∈ Icc u v, ‖p₁.eval (γ t₀) / q₁.eval (γ t₀)‖ ≤ M) := by
  set S : Set ℝ := {t ∈ Icc u v | (g * q₁).eval (γ t) = 0}
  have hneBot : ∀ t₀ ∈ Icc u v, (nhdsWithin t₀ (Icc u v \ S)).NeBot := fun t₀ ht₀ ↦ by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro δ hδ
    have hlt : max u (t₀ - δ) < min v (t₀ + δ) := by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨huv, by linarith [ht₀.right]⟩, ⟨by linarith [ht₀.left], by linarith⟩⟩
    have hpos : 0 < volume (Ioo (max u (t₀ - δ)) (min v (t₀ + δ)) \ S) := by
      rw [measure_sdiff_null hS, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
    obtain ⟨t, htIoo, htS⟩ := nonempty_of_measure_ne_zero hpos.ne'
    refine ⟨t, ⟨⟨(le_max_left _ _).trans htIoo.left.le,
      htIoo.right.le.trans (min_le_left _ _)⟩, htS⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [(le_max_right _ _).trans_lt htIoo.left],
      by linarith [htIoo.right.trans_le (min_le_right _ _)]⟩
  have hrat : ∀ t ∈ Icc u v \ S,
      ‖p₁.eval (γ t) / q₁.eval (γ t)‖ ≤ M ∧ q₁.eval (γ t) ≠ 0 := fun t ⟨htIcc, htS⟩ ↦ by
    have hne : (g * q₁).eval (γ t) ≠ 0 := fun h ↦ htS ⟨htIcc, h⟩
    have hle := hM t htIcc
    rw [eval_mul, eval_mul, mul_div_mul_left _ _ fun h ↦ hne (by simp [h])] at hle
    exact ⟨hle, fun h ↦ hne (by simp [h])⟩
  have hq₁_ne : ∀ t₀ ∈ Icc u v, q₁.eval (γ t₀) ≠ 0 := fun t₀ ht₀ h0 ↦ by
    have := hneBot t₀ ht₀
    have hle : ‖p₁.eval (γ t₀)‖ ≤ M * ‖q₁.eval (γ t₀)‖ := le_of_tendsto_of_tendsto
      (((p₁.continuous.comp_continuousOn hγ).norm t₀ ht₀).mono sdiff_subset)
      ((((q₁.continuous.comp_continuousOn hγ).norm.const_mul M) t₀ ht₀).mono sdiff_subset)
      (eventually_nhdsWithin_of_forall fun t ht ↦ by
        obtain ⟨hM', hqt⟩ := hrat t ht
        have := mul_le_mul_of_nonneg_right hM' (norm_nonneg (q₁.eval (γ t)))
        rwa [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hqt)] at this)
    rw [h0, norm_zero, mul_zero] at hle
    exact hcop t₀ ht₀ (norm_le_zero_iff.mp hle) h0
  refine ⟨hq₁_ne, fun t₀ ht₀ ↦ ?_⟩
  have := hneBot t₀ ht₀
  exact le_of_tendsto ((((p₁.continuous.comp_continuousOn hγ).div
      (q₁.continuous.comp_continuousOn hγ) hq₁_ne).norm t₀ ht₀).mono sdiff_subset)
    (eventually_nhdsWithin_of_forall fun t ht ↦ (hrat t ht).left)

private lemma removable_singularity_reduction {p q : ℂ[X]} {γ : ℝ → ℂ} {u v M : ℝ}
    (hq : q ≠ 0) (huv : u < v) (hγ : ContinuousOn γ (Icc u v)) (hinj : InjOn γ (Ioo u v))
    (hM : ∀ t ∈ Icc u v, ‖p.eval (γ t) / q.eval (γ t)‖ ≤ M) :
    ∃ g p₁ q₁ : ℂ[X], g ≠ 0 ∧ p = g * p₁ ∧ q = g * q₁ ∧
      p₁.natDegree ≤ p.natDegree ∧ q₁.natDegree ≤ q.natDegree ∧
      (∀ t ∈ Icc u v, q₁.eval (γ t) ≠ 0) ∧
      (∀ t ∈ Icc u v, ‖p₁.eval (γ t) / q₁.eval (γ t)‖ ≤ M) ∧
      (∀ᵐ t ∂volume.restrict (Ioc u v), g.eval (γ t) ≠ 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioc u v),
        deriv (fun s ↦ p.eval (γ s) / q.eval (γ s)) t =
          deriv (fun s ↦ p₁.eval (γ s) / q₁.eval (γ s)) t) := by
  have hnull (P : ℂ[X]) (hP : P ≠ 0) : volume {t ∈ Icc u v | P.eval (γ t) = 0} = 0 := by
    have hIoo : {t ∈ Ioo u v | P.eval (γ t) = 0}.Finite := Set.Finite.of_finite_image
      (P.roots.toFinset.finite_toSet.subset (by
        rintro _ ⟨t, ⟨_, h0⟩, rfl⟩; exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr h0)))
      (hinj.mono fun _ h ↦ h.left)
    refine measure_mono_null (fun t ⟨ht, h0⟩ ↦ ?_) ((hIoo.union (toFinite {u, v})).measure_zero _)
    rcases eq_or_lt_of_le ht.left with rfl | hlu
    · exact Or.inr (Or.inl rfl)
    rcases eq_or_lt_of_le ht.right with rfl | hrv
    · exact Or.inr (Or.inr rfl)
    exact Or.inl ⟨⟨hlu, hrv⟩, h0⟩
  let g := GCDMonoid.gcd p q
  let p₁ := p / g
  let q₁ := q / g
  have hg0 : g ≠ 0 := gcd_ne_zero_of_right hq
  have hp₁ : p = g * p₁ := (EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left p q)).symm
  have hq₁ : q = g * q₁ := (EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right p q)).symm
  have hcop : ∀ t ∈ Icc u v, p₁.eval (γ t) = 0 → q₁.eval (γ t) ≠ 0 := fun t _ hpz hqz ↦ by
    obtain ⟨a, b, hab⟩ := isCoprime_div_gcd_div_gcd (p := p) hq
    have := congrArg (eval (γ t)) hab
    simp [p₁, q₁, g, hpz, hqz] at this
  obtain ⟨hq₁_ne, hM₁⟩ := coprime_den_ne_zero_and_bound huv hγ hcop
    (hnull (g * q₁) (hq₁ ▸ hq)) (by simpa [← hp₁, ← hq₁] using hM)
  have hgae : ∀ᵐ t ∂volume.restrict (Ioc u v), g.eval (γ t) ≠ 0 := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (hnull g hg0)),
      ae_restrict_mem measurableSet_Ioc] with t ht htmem h0 using ht ⟨Ioc_subset_Icc_self htmem, h0⟩
  refine ⟨g, p₁, q₁, hg0, hp₁, hq₁,
    if hp : p = 0 then by simp [hp, p₁] else natDegree_le_of_dvd ⟨g, mul_comm p₁ g ▸ hp₁⟩ hp,
    natDegree_le_of_dvd ⟨g, mul_comm q₁ g ▸ hq₁⟩ hq, hq₁_ne, hM₁, hgae, ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (hnull g hg0)),
    ae_restrict_mem measurableSet_Ioo] with t ht htmem
  refine Filter.EventuallyEq.deriv_eq ?_
  have hcont : ContinuousAt (fun s ↦ g.eval (γ s)) t :=
    (g.continuous.comp_continuousOn hγ).continuousAt (Icc_mem_nhds htmem.left htmem.right)
  filter_upwards [hcont.eventually_ne fun h0 ↦ ht ⟨Ioo_subset_Icc_self htmem, h0⟩] with s hs
  rw [hp₁, hq₁, eval_mul, eval_mul, mul_div_mul_left _ _ hs]

private lemma integrableOn_and_integral_of_eVariationOn_le {r r₁ : ℝ → ℂ} {u v B : ℝ}
    (hB : 0 ≤ B) (hvar : eVariationOn r₁ (Icc u v) ≤ ENNReal.ofReal B)
    (hae : ∀ᵐ t ∂volume.restrict (Ioc u v), deriv r t = deriv r₁ t) :
    IntegrableOn (fun t ↦ ‖deriv r t‖) (Ioc u v) volume ∧ ∫ t in u..v, ‖deriv r t‖ ≤ B := by
  rcases lt_or_ge v u with hvu | huv
  · refine ⟨by simp [Ioc_eq_empty_of_le hvu.le], ?_⟩
    rw [intervalIntegral.integral_symm]
    have hnn : 0 ≤ ∫ t in v..u, ‖deriv r t‖ :=
      intervalIntegral.integral_nonneg hvu.le fun t _ ↦ norm_nonneg (deriv r t)
    linarith
  have hlint : ∫⁻ t in Ioc u v, ‖deriv r₁ t‖ₑ ≤ ENNReal.ofReal B := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (TauCeti.lintegral_enorm_deriv_le_eVariationOn r₁ u v).trans hvar
  have hint₁ : IntegrableOn (fun t ↦ ‖deriv r₁ t‖) (Ioc u v) volume :=
    ⟨(measurable_deriv r₁).norm.aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, eNorm_norm] using hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint₁.congr_fun_ae (hae.mono fun _ h ↦ congrArg norm h.symm), ?_⟩
  rw [intervalIntegral.integral_of_le huv,
    setIntegral_congr_ae measurableSet_Ioc (by
      filter_upwards [ae_imp_of_ae_restrict hae] with t h hmem using congrArg norm (h hmem)),
    integral_norm_eq_lintegral_eNorm (measurable_deriv r₁).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq (ENNReal.toReal_ofReal hB)

/-! ### Spijker's lemma on circles -/

/-- Spijker's lemma on an arc of the unit circle: if `p / q` has degree at most `N` and modulus
at most `M` on `[θ₁, θ₂]` (`θ₂ - θ₁ ≤ 2π`), then the derivative-norm integral
`∫ θ in θ₁..θ₂, ‖deriv (fun s ↦ p(e^{is}) / q(e^{is})) θ‖` is at most `2π N M` (agreeing with
the arc length of the image curve after continuously extending across removable singularities). -/
theorem integral_norm_deriv_rational_arc_le (p q : ℂ[X]) {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {θ₁ θ₂ M : ℝ}
    (hθ : θ₁ ≤ θ₂) (hspan : θ₂ - θ₁ ≤ 2 * Real.pi)
    (hM : ∀ θ ∈ Icc θ₁ θ₂, ‖p.eval (Complex.exp (θ * I)) / q.eval (Complex.exp (θ * I))‖ ≤ M) :
    ∫ θ in θ₁..θ₂, ‖deriv (fun s : ℝ ↦ p.eval (Complex.exp (s * I)) /
        q.eval (Complex.exp (s * I))) θ‖ ≤ 2 * Real.pi * N * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM θ₁ ⟨le_rfl, hθ⟩)
  rcases eq_or_lt_of_le hθ with rfl | hlt
  · rw [intervalIntegral.integral_same]; positivity
  rcases eq_or_ne q 0 with rfl | hq0
  · simp only [eval_zero, div_zero, deriv_const', norm_zero, intervalIntegral.integral_zero]
    positivity
  have hγ : ContinuousOn (fun θ : ℝ ↦ Complex.exp (θ * I)) (Icc θ₁ θ₂) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hinj : InjOn (fun θ : ℝ ↦ Complex.exp (θ * I)) (Ioo θ₁ θ₂) := fun s hs t ht heq ↦
    injOn_circleMap_of_abs_sub_le' (c := 0) one_ne_zero hspan
      (Ioo_subset_Ico_self hs) (Ioo_subset_Ico_self ht) (by simpa [circleMap] using heq)
  obtain ⟨_, p₁, q₁, _, _, _, hdp, hdq, hq₁_ne, hM₁, _, hae⟩ :=
    removable_singularity_reduction hq0 hlt hγ hinj hM
  have hp₁ : p₁.natDegree ≤ N := hdp.trans hp
  have hq₁ : q₁.natDegree ≤ N := hdq.trans hq
  have hvar : eVariationOn (fun s : ℝ ↦ p₁.eval (Complex.exp (s * I)) /
      q₁.eval (Complex.exp (s * I))) (Icc θ₁ θ₂) ≤ ENNReal.ofReal (2 * Real.pi * N * M) := by
    have h := ((p₁.continuous.comp_continuousOn hγ).div
      (q₁.continuous.comp_continuousOn hγ) hq₁_ne).eVariationOn_le_of_encard_inner_preimage_le
      (K := 2 * N) hM₁ fun z _ hnc y ↦ by
        obtain ⟨θ₀, hθ₀, hne⟩ := hnc y
        exact encard_preimage_inner_rational_le hp₁ hq₁ (TauCeti.natDegree_reversedPoly_le hp₁)
          (TauCeti.natDegree_reversedPoly_le hq₁) hinj
          (fun θ _ ↦ by simpa [Circle.coe_exp] using TauCeti.eval_reversedPoly hp₁ (Circle.exp θ))
          (fun θ _ ↦ by simpa [Circle.coe_exp] using TauCeti.eval_reversedPoly hq₁ (Circle.exp θ))
          (pow_ne_zero N (Complex.exp_ne_zero _)) (hq₁_ne θ₀ hθ₀)
          (by simpa [Circle.coe_exp] using TauCeti.eval_reversedPoly hp₁ (Circle.exp θ₀))
          (by simpa [Circle.coe_exp] using TauCeti.eval_reversedPoly hq₁ (Circle.exp θ₀)) hne
    rw [Complex.finrank_real_complex, TauCeti.Probability.sphereAbsMean_two] at h
    exact h.trans_eq (by congr 1; push_cast; field_simp)
  exact (integrableOn_and_integral_of_eVariationOn_le (by positivity) hvar hae).right

/-- Spijker's lemma on the unit circle: if `p / q` has degree at most `N` and modulus at most `M`
on the unit circle, then the derivative-norm integral
`∫ θ in 0..2π, ‖deriv (fun s ↦ p(e^{is}) / q(e^{is})) θ‖` is at most `2π N M` (agreeing with the
arc length of the image curve after continuously extending across removable singularities). -/
theorem integral_norm_deriv_rational_le (p q : ℂ[X]) {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {M : ℝ}
    (hM : ∀ θ : ℝ, ‖p.eval (Complex.exp (θ * I)) / q.eval (Complex.exp (θ * I))‖ ≤ M) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (fun s : ℝ ↦ p.eval (Complex.exp (s * I)) /
        q.eval (Complex.exp (s * I))) θ‖ ≤ 2 * Real.pi * N * M :=
  integral_norm_deriv_rational_arc_le p q hp hq (by positivity) (by linarith) fun θ _ ↦ hM θ

/-- Spijker's lemma on an arbitrary circle `circleMap c R`: if `p / q` has degree at most `N` and
modulus at most `M` on the circle, then the derivative-norm integral
`∫ θ in 0..2π, ‖deriv (fun s ↦ p(circleMap c R s) / q(circleMap c R s)) θ‖` is at most `2π N M`
(agreeing with the arc length after continuously extending across removable singularities). -/
theorem integral_norm_deriv_rational_circleMap_le (p q : ℂ[X]) {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (c : ℂ) (R : ℝ) {M : ℝ}
    (hM : ∀ θ : ℝ, ‖p.eval (circleMap c R θ) / q.eval (circleMap c R θ)‖ ≤ M) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (fun s : ℝ ↦ p.eval (circleMap c R s) /
        q.eval (circleMap c R s)) θ‖ ≤ 2 * Real.pi * N * M := by
  let A : ℂ[X] := C c - C (-(R : ℂ)) * X
  have heval (P : ℂ[X]) (s : ℝ) : (P.comp A).eval (Complex.exp (s * I)) =
      P.eval (circleMap c R s) := by simp [A, eval_comp, circleMap]
  simpa only [heval] using integral_norm_deriv_rational_le (p.comp A) (q.comp A)
    ((natDegree_comp_C_sub_C_mul_X_le p c (-(R : ℂ))).trans hp)
    ((natDegree_comp_C_sub_C_mul_X_le q c (-(R : ℂ))).trans hq)
    (fun θ ↦ by simpa only [heval] using hM θ)

/-- Spijker's lemma on an arbitrary circle (complex-derivative form): the contour derivative-norm
integral `∫ θ in 0..2π, |R| * ‖deriv (fun z ↦ p.eval z / q.eval z) (circleMap c R θ)‖` is at most
`2π N M` (agreeing with the image arc length after continuous extension across removable
singularities). -/
theorem integral_norm_deriv_rational_eval_circleMap_le (p q : ℂ[X]) {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (c : ℂ) (R : ℝ) {M : ℝ}
    (hM : ∀ θ : ℝ, ‖p.eval (circleMap c R θ) / q.eval (circleMap c R θ)‖ ≤ M) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        |R| * ‖deriv (fun z : ℂ ↦ p.eval z / q.eval z) (circleMap c R θ)‖ ≤
      2 * Real.pi * N * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  by_cases hR : R = 0
  · subst hR; simp only [abs_zero, zero_mul, intervalIntegral.integral_zero]; positivity
  rcases eq_or_ne q 0 with rfl | hq0
  · simp only [eval_zero, div_zero, deriv_const', norm_zero, mul_zero,
      intervalIntegral.integral_zero]; positivity
  have hinj : InjOn (circleMap c R) (Ioo 0 (2 * Real.pi)) :=
    (injOn_circleMap_of_abs_sub_le' hR (by linarith)).mono Ioo_subset_Ico_self
  obtain ⟨g, p₁, q₁, _, hp₁, hq₁, _, _, hq₁_ne, _, hgae, _⟩ := removable_singularity_reduction
    hq0 (by positivity : (0 : ℝ) < 2 * Real.pi) (continuous_circleMap c R).continuousOn hinj
    (fun t _ ↦ hM t)
  rw [intervalIntegral.integral_congr_ae (g := fun θ ↦
    ‖deriv (fun s : ℝ ↦ p.eval (circleMap c R s) / q.eval (circleMap c R s)) θ‖) ?_]
  · exact integral_norm_deriv_rational_circleMap_le p q hp hq c R hM
  filter_upwards [ae_imp_of_ae_restrict hgae] with θ hθ hmem
  have hθIoc : θ ∈ Ioc (0 : ℝ) (2 * Real.pi) :=
    uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ▸ hmem
  have hev_z : (fun z ↦ p.eval z / q.eval z) =ᶠ[nhds (circleMap c R θ)]
      (fun z ↦ p₁.eval z / q₁.eval z) := by
    filter_upwards [g.continuous.continuousAt.eventually_ne (hθ hθIoc)] with z hz
    rw [hp₁, hq₁, eval_mul, eval_mul, mul_div_mul_left _ _ hz]
  have hev_s : (fun s ↦ p.eval (circleMap c R s) / q.eval (circleMap c R s)) =ᶠ[nhds θ]
      (fun s ↦ p₁.eval (circleMap c R s) / q₁.eval (circleMap c R s)) :=
    hev_z.comp_tendsto (continuous_circleMap c R).continuousAt
  have hchain : HasDerivAt (fun s ↦ p₁.eval (circleMap c R s) / q₁.eval (circleMap c R s))
      ((circleMap 0 R θ * I) * deriv (fun z ↦ p₁.eval z / q₁.eval z) (circleMap c R θ)) θ :=
    ((p₁.hasDerivAt _).div (q₁.hasDerivAt _)
      (hq₁_ne θ (Ioc_subset_Icc_self hθIoc))).differentiableAt.hasDerivAt.scomp θ
      (hasDerivAt_circleMap c R θ)
  rw [hev_z.deriv_eq, hev_s.deriv_eq, hchain.deriv, norm_mul, norm_mul, Complex.norm_I, mul_one,
    norm_circleMap_zero]

/-! ### Spijker's lemma on lines -/

private lemma integrableOn_and_integral_line_Icc (p q : ℂ[X]) {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (a b : ℂ) {t₁ t₂ M : ℝ} (ht : t₁ ≤ t₂)
    (hM : ∀ t ∈ Icc t₁ t₂, ‖p.eval (a + b * (t : ℂ)) / q.eval (a + b * (t : ℂ))‖ ≤ M) :
    IntegrableOn (fun t : ℝ ↦
        ‖deriv (fun s : ℝ ↦ p.eval (a + b * (s : ℂ)) / q.eval (a + b * (s : ℂ))) t‖)
        (Ioc t₁ t₂) volume ∧
      ∫ t in t₁..t₂,
          ‖deriv (fun s : ℝ ↦ p.eval (a + b * (s : ℂ)) / q.eval (a + b * (s : ℂ))) t‖ ≤
        2 * Real.pi * N * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₁ ⟨le_rfl, ht⟩)
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact ⟨by simp, by rw [intervalIntegral.integral_same]; positivity⟩
  let A : ℂ[X] := C a - C (-b) * X
  let P : ℂ[X] := p.comp A
  let Q : ℂ[X] := q.comp A
  have hP (s : ℝ) : P.eval (s : ℂ) = p.eval (a + b * (s : ℂ)) := by simp [P, A, eval_comp]
  have hQ (s : ℝ) : Q.eval (s : ℂ) = q.eval (a + b * (s : ℂ)) := by simp [Q, A, eval_comp]
  simp_rw [← hP, ← hQ]
  rcases eq_or_ne Q 0 with hQ0 | hQ0
  · rw [hQ0]
    exact ⟨by simp, by
      simp only [eval_zero, div_zero, deriv_const', norm_zero, intervalIntegral.integral_zero]
      positivity⟩
  obtain ⟨_, p₁, q₁, _, _, _, hdp, hdq, hq₁_ne, hM₁, _, hae⟩ := removable_singularity_reduction
    (p := P) (M := M) hQ0 hlt Complex.continuous_ofReal.continuousOn Complex.ofReal_injective.injOn
    (fun t htm ↦ by simpa only [hP, hQ] using hM t htm)
  have hp₁ : p₁.natDegree ≤ N := hdp.trans ((natDegree_comp_C_sub_C_mul_X_le p a (-b)).trans hp)
  have hq₁ : q₁.natDegree ≤ N := hdq.trans ((natDegree_comp_C_sub_C_mul_X_le q a (-b)).trans hq)
  have hvar : eVariationOn (fun s : ℝ ↦ p₁.eval (s : ℂ) / q₁.eval (s : ℂ)) (Icc t₁ t₂) ≤
      ENNReal.ofReal (2 * Real.pi * N * M) := by
    have hconj (R : ℂ[X]) (t : ℝ) : (R.map (starRingEnd ℂ)).eval (t : ℂ) =
        1 * starRingEnd ℂ (R.eval (t : ℂ)) := by
      conv_lhs => rw [← Complex.conj_ofReal t]
      rw [eval_map_apply, one_mul]
    have h := ((p₁.continuous.comp_continuousOn Complex.continuous_ofReal.continuousOn).div
      (q₁.continuous.comp_continuousOn Complex.continuous_ofReal.continuousOn)
      hq₁_ne).eVariationOn_le_of_encard_inner_preimage_le (K := 2 * N) hM₁ fun z _ hnc y ↦ by
        obtain ⟨t₀, ht₀, hne⟩ := hnc y
        exact encard_preimage_inner_rational_le hp₁ hq₁ (natDegree_map_le.trans hp₁)
          (natDegree_map_le.trans hq₁) Complex.ofReal_injective.injOn
          (fun t _ ↦ hconj p₁ t) (fun t _ ↦ hconj q₁ t) one_ne_zero (hq₁_ne t₀ ht₀)
          (hconj p₁ t₀) (hconj q₁ t₀) hne
    rw [Complex.finrank_real_complex, TauCeti.Probability.sphereAbsMean_two] at h
    exact h.trans_eq (by congr 1; push_cast; field_simp)
  exact integrableOn_and_integral_of_eVariationOn_le (by positivity) hvar hae

/-- Spijker's lemma on a segment of a complex line `t ↦ a + b * t`: if `p / q` has degree at most
`N` and modulus at most `M` on `[t₁, t₂]`, then the derivative-norm integral
`∫ t in t₁..t₂, ‖deriv (fun s ↦ p(a + b s) / q(a + b s)) t‖` is at most `2π N M` (agreeing with
the arc length of the image segment after continuously extending across removable singularities). -/
theorem integral_norm_deriv_rational_line_Icc_le (p q : ℂ[X]) {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (a b : ℂ) {t₁ t₂ M : ℝ} (ht : t₁ ≤ t₂)
    (hM : ∀ t ∈ Icc t₁ t₂, ‖p.eval (a + b * (t : ℂ)) / q.eval (a + b * (t : ℂ))‖ ≤ M) :
    ∫ t in t₁..t₂, ‖deriv (fun s : ℝ ↦ p.eval (a + b * (s : ℂ)) /
        q.eval (a + b * (s : ℂ))) t‖ ≤ 2 * Real.pi * N * M :=
  (integrableOn_and_integral_line_Icc p q hp hq a b ht hM).right

private lemma integrable_and_integral_line (p q : ℂ[X]) {N : ℕ}
    (hq : q.natDegree ≤ N) (a b : ℂ) {M : ℝ}
    (hM : ∀ t : ℝ, ‖p.eval (a + b * (t : ℂ)) / q.eval (a + b * (t : ℂ))‖ ≤ M) :
    Integrable (fun t : ℝ ↦
        ‖deriv (fun s : ℝ ↦ p.eval (a + b * (s : ℂ)) / q.eval (a + b * (s : ℂ))) t‖) ∧
      ∫ t : ℝ, ‖deriv (fun s : ℝ ↦ p.eval (a + b * (s : ℂ)) / q.eval (a + b * (s : ℂ))) t‖ ≤
        2 * Real.pi * N * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let A : ℂ[X] := C a - C (-b) * X
  let P : ℂ[X] := p.comp A
  let Q : ℂ[X] := q.comp A
  have hP (s : ℝ) : P.eval (s : ℂ) = p.eval (a + b * (s : ℂ)) := by simp [P, A, eval_comp]
  have hQ (s : ℝ) : Q.eval (s : ℂ) = q.eval (a + b * (s : ℂ)) := by simp [Q, A, eval_comp]
  simp_rw [← hP, ← hQ]
  rcases eq_or_ne Q 0 with hQ0 | hQ0
  · rw [hQ0]
    exact ⟨by simp, by
      simp only [eval_zero, div_zero, deriv_const', norm_zero, integral_zero]; positivity⟩
  have hS : ¬ Bornology.IsBounded (Set.range ((↑) : ℝ → ℂ)) := fun hb ↦ by
    obtain ⟨C, hC⟩ := hb.subset_closedBall 0
    have h1 := hC ⟨|C| + 1, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at h1
    linarith [le_abs_self C]
  have hQdeg : Q.natDegree ≤ N := (natDegree_comp_C_sub_C_mul_X_le q a (-b)).trans hq
  have hPdeg : P.natDegree ≤ N := (natDegree_le_of_forall_norm_eval_div_le hQ0 hS
    (by rintro _ ⟨t, rfl⟩; simpa only [hP, hQ] using hM t)).trans hQdeg
  have hseg (n : ℕ) := integrableOn_and_integral_line_Icc P Q hPdeg hQdeg 0 1
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : -(n : ℝ) ≤ n)
    (fun t _ ↦ by simpa only [zero_add, one_mul, hP, hQ] using hM t)
  simp only [zero_add, one_mul] at hseg
  have ha : Filter.Tendsto (fun n : ℕ ↦ -(n : ℝ)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hb : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hint : Integrable (fun t : ℝ ↦ ‖deriv (fun s : ℝ ↦ P.eval (s : ℂ) / Q.eval (s : ℂ)) t‖) :=
    integrable_of_intervalIntegral_norm_bounded (2 * Real.pi * N * M)
      (fun n ↦ (hseg n).left) ha hb (Filter.Eventually.of_forall fun n ↦ by
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hseg n).right)
  exact ⟨hint,
    le_of_tendsto' (intervalIntegral_tendsto_integral hint ha hb) fun n ↦ (hseg n).right⟩

/-- A complex rational function bounded on `t ↦ a + b * t` has integrable derivative norm there. -/
theorem integrable_norm_deriv_rational_line (p q : ℂ[X]) (a b : ℂ) {M : ℝ}
    (hM : ∀ t : ℝ, ‖p.eval (a + b * (t : ℂ)) / q.eval (a + b * (t : ℂ))‖ ≤ M) :
    Integrable (fun t : ℝ ↦
      ‖deriv (fun s : ℝ ↦ p.eval (a + b * (s : ℂ)) / q.eval (a + b * (s : ℂ))) t‖) :=
  (integrable_and_integral_line p q le_rfl a b hM).left

/-- Spijker's lemma on a complex line `t ↦ a + b * t`: if `q.natDegree ≤ N` and
`‖p(a + b t) / q(a + b t)‖ ≤ M` for all `t : ℝ`, then the derivative-norm integral
`∫ t : ℝ, ‖deriv (fun s ↦ p(a + b s) / q(a + b s)) t‖` is at most `2π N M` (agreeing with the
image arc length after continuously extending across removable singularities). -/
theorem integral_norm_deriv_rational_line_le (p q : ℂ[X]) {N : ℕ}
    (hq : q.natDegree ≤ N) (a b : ℂ) {M : ℝ}
    (hM : ∀ t : ℝ, ‖p.eval (a + b * (t : ℂ)) / q.eval (a + b * (t : ℂ))‖ ≤ M) :
    ∫ t : ℝ, ‖deriv (fun s : ℝ ↦ p.eval (a + b * (s : ℂ)) / q.eval (a + b * (s : ℂ))) t‖ ≤
      2 * Real.pi * N * M :=
  (integrable_and_integral_line p q hq a b hM).right

/-! ### Sharpness and boundary examples -/

/-- Equality is attained in Spijker's lemma for `r(z) = z ^ N` on the unit circle. -/
example (N : ℕ) : ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖deriv (fun s : ℝ ↦ (X ^ N : ℂ[X]).eval (Complex.exp (s * I)) /
      (1 : ℂ[X]).eval (Complex.exp (s * I))) θ‖ = 2 * Real.pi * N * 1 := by
  have hfun : (fun s : ℝ ↦ (X ^ N : ℂ[X]).eval (Complex.exp (s * I)) /
      (1 : ℂ[X]).eval (Complex.exp (s * I))) =
      fun s : ℝ ↦ Complex.exp (((N : ℂ) * I) * (s : ℂ)) := by
    ext s; simp [← Complex.exp_natCast_mul]; ring_nf
  rw [hfun, intervalIntegral.integral_congr (g := fun _ ↦ (N : ℝ)) fun θ _ ↦ by
    rw [(Complex.hasDerivAt_exp_mul_ofReal ((N : ℂ) * I) θ).deriv, norm_mul,
      show ((N : ℂ) * I) * (θ : ℂ) = (((N : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_natCast], intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- The bound `hp : p.natDegree ≤ N` is necessary: `p = X ^ 2, q = 1, N = 1, M = 1` gives `4π`. -/
example : ¬ (∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖deriv (fun s : ℝ ↦ (X ^ 2 : ℂ[X]).eval (Complex.exp (s * I)) /
      (1 : ℂ[X]).eval (Complex.exp (s * I))) θ‖ ≤ 2 * Real.pi * (1 : ℕ) * 1) := by
  have hfun : (fun s : ℝ ↦ (X ^ 2 : ℂ[X]).eval (Complex.exp (s * I)) /
      (1 : ℂ[X]).eval (Complex.exp (s * I))) =
      fun s : ℝ ↦ Complex.exp ((2 * I) * (s : ℂ)) := by
    ext s; simp [sq, ← Complex.exp_add]; ring_nf
  rw [hfun, intervalIntegral.integral_congr (g := fun _ ↦ (2 : ℝ)) fun θ _ ↦ by
    rw [(Complex.hasDerivAt_exp_mul_ofReal (2 * I) θ).deriv, norm_mul,
      show (2 * I) * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat], intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  norm_num; linarith [Real.pi_pos]

/-- The bound `hq : q.natDegree ≤ N` is necessary: `p = 1, q = X ^ 2, N = 1, M = 1` gives `4π`. -/
example : ¬ (∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖deriv (fun s : ℝ ↦ (1 : ℂ[X]).eval (Complex.exp (s * I)) /
      (X ^ 2 : ℂ[X]).eval (Complex.exp (s * I))) θ‖ ≤ 2 * Real.pi * (1 : ℕ) * 1) := by
  have hfun : (fun s : ℝ ↦ (1 : ℂ[X]).eval (Complex.exp (s * I)) /
      (X ^ 2 : ℂ[X]).eval (Complex.exp (s * I))) =
      fun s : ℝ ↦ Complex.exp ((-2 * I) * (s : ℂ)) := by
    ext s; simp [sq, ← Complex.exp_add, ← Complex.exp_neg]; ring_nf
  rw [hfun, intervalIntegral.integral_congr (g := fun _ ↦ (2 : ℝ)) fun θ _ ↦ by
    rw [(Complex.hasDerivAt_exp_mul_ofReal (-2 * I) θ).deriv, norm_mul,
      show (-2 * I) * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_I, mul_one,
      norm_neg, Complex.norm_ofNat], intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  norm_num; linarith [Real.pi_pos]

end Polynomial
