/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The entropy derivative of a varying-exponent norm

For a positive family on a compact space with a finite measure, differentiating the logarithm
of its norm with a varying exponent gives an entropy term and a pairing with the derivative
of the family. Joint continuity of the family and its time derivative justifies differentiation
under the integral, without any differentiable structure on the compact space. In particular,
the result applies to smooth positive functions evolving on the circle.

This is the calculus identity used in the semigroup proof of hypercontractivity: the derivative
of the exponent multiplies the entropy, while the time derivative of the family supplies the
generator pairing.

The computation extends `MeasureTheory.hasDerivAt_lpNorm_ofReal` in
`TauCeti.MeasureTheory.Integral.Entropy.Finite.LpNorm`. Differentiation under the integral
uses `TauCeti.hasFDerivAt_integral_smul_of_continuousOn_fderiv`.

## References

* L. Gross, *Logarithmic Sobolev inequalities*, American Journal of Mathematics **97** (1975),
  1061–1083.
* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, Journal of Functional Analysis **37** (1980), 218–234.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {U : Set ℝ} {g g' : ℝ × X → ℝ} {q q' : ℝ → ℝ} {t : ℝ}

/-- Differentiate a moment whose positive integrand and exponent both vary in time.
The compact parameter space needs no differentiable structure, and the exponent may be any
real number. -/
theorem hasDerivAt_integral_rpow_of_continuousOn
    (hU : IsOpen U) (hg : ContinuousOn g (U ×ˢ univ))
    (hg' : ContinuousOn g' (U ×ˢ univ))
    (hdg : ∀ s ∈ U, ∀ x, HasDerivAt (fun r ↦ g (r, x)) (g' (s, x)) s)
    (hq' : ContinuousOn q' U) (hdq : ∀ s ∈ U, HasDerivAt q (q' s) s)
    (hpos : ∀ s ∈ U, ∀ x, 0 < g (s, x)) (ht : t ∈ U) :
    HasDerivAt (fun s ↦ ∫ x, g (s, x) ^ q s ∂μ)
      (∫ x, g' (t, x) * q t * g (t, x) ^ (q t - 1) +
        q' t * g (t, x) ^ q t * Real.log (g (t, x)) ∂μ) t := by
  have hq : ContinuousOn q U := fun s hs ↦ (hdq s hs).continuousAt.continuousWithinAt
  let F : ℝ × X → ℝ := fun p ↦ g p ^ q p.1
  let D : ℝ × X → ℝ := fun p ↦ g' p * q p.1 * g p ^ (q p.1 - 1) +
    q' p.1 * g p ^ q p.1 * Real.log (g p)
  have hqf : ContinuousOn (fun p : ℝ × X ↦ q p.1) (U ×ˢ univ) :=
    hq.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  have hqf' : ContinuousOn (fun p : ℝ × X ↦ q' p.1) (U ×ˢ univ) :=
    hq'.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  have hF : ContinuousOn F (U ×ˢ univ) :=
    hg.rpow hqf (fun p hp ↦ Or.inl (hpos p.1 hp.1 p.2).ne')
  have hD : ContinuousOn D (U ×ˢ univ) :=
    ((hg'.mul hqf).mul (hg.rpow (hqf.sub continuousOn_const)
      (fun p hp ↦ Or.inl (hpos p.1 hp.1 p.2).ne'))).add
        ((hqf'.mul hF).mul (hg.log (fun p hp ↦ (hpos p.1 hp.1 p.2).ne')))
  have hd (s : ℝ) (hs : s ∈ U) (x : X) :
      HasDerivAt (fun r ↦ F (r, x)) (D (s, x)) s :=
    (hdg s hs x).rpow (hdq s hs) (hpos s hs x)
  have hfderiv : EqOn (fun p : ℝ × X ↦ fderiv ℝ (fun r ↦ F (r, p.2)) p.1)
      (fun p ↦ D p • (1 : ℝ →L[ℝ] ℝ)) (U ×ˢ univ) := by
    intro p hp
    dsimp only
    rw [(hd p.1 hp.1 p.2).hasFDerivAt.fderiv]
    ext
    simp [mul_comm]
  have hc : ContinuousOn (fun p : ℝ × X ↦ fderiv ℝ (fun r ↦ F (r, p.2)) p.1)
      (U ×ˢ univ) := (hD.smul continuousOn_const).congr hfderiv
  have h := TauCeti.hasFDerivAt_integral_smul_of_continuousOn_fderiv
    (μ := μ) (g := fun _ ↦ (1 : ℝ)) (integrable_const 1) hU hF
    (fun x s hs ↦ (hd s hs x).differentiableAt.differentiableWithinAt)
    hc ht
  have hint : Integrable (fun x ↦ fderiv ℝ (fun r ↦ F (r, x)) t) μ := by
    simpa only [Function.comp_def, id_eq] using
      (hc.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ ↦ ⟨ht, mem_univ _⟩)).integrable_of_compactSpace (μ := μ)
  have happ (x : X) : fderiv ℝ (fun r ↦ F (r, x)) t 1 = D (t, x) := by
    have heq := hfderiv (x := (t, x)) ⟨ht, mem_univ _⟩
    dsimp only at heq
    rw [heq]
    simp
  have hreal : HasDerivAt (fun s ↦ ∫ x, F (s, x) ∂μ)
      ((∫ x, fderiv ℝ (fun r ↦ F (r, x)) t ∂μ) 1) t := by
    simpa only [one_smul] using h.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hint] at hreal
  have heval : (fun x ↦ fderiv ℝ (fun r ↦ F (r, x)) t 1) = fun x ↦ D (t, x) := funext happ
  rw [heval] at hreal
  exact hreal

/-- The derivative of the logarithmic `Lᵖ` norm of a positive smooth family on a compact
space, when the exponent also varies. The exponent derivative contributes the entropy of
the corresponding power. The measure may be any finite measure, including the zero measure. -/
theorem hasDerivAt_log_lpNorm_of_continuousOn
    (hU : IsOpen U) (hg : ContinuousOn g (U ×ˢ univ))
    (hg' : ContinuousOn g' (U ×ˢ univ))
    (hdg : ∀ s ∈ U, ∀ x, HasDerivAt (fun r ↦ g (r, x)) (g' (s, x)) s)
    (hq' : ContinuousOn q' U) (hdq : ∀ s ∈ U, HasDerivAt q (q' s) s)
    (hpos : ∀ s ∈ U, ∀ x, 0 < g (s, x)) (ht : t ∈ U) (hqt : 0 < q t) :
    HasDerivAt (fun s ↦ Real.log (lpNorm (fun x ↦ g (s, x)) (.ofReal (q s)) μ))
      ((q' t / q t ^ 2 * μ.entropy (fun x ↦ g (t, x) ^ q t) +
        ∫ x, g (t, x) ^ (q t - 1) * g' (t, x) ∂μ) /
        (∫ x, g (t, x) ^ q t ∂μ)) t := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp only [lpNorm_measure_zero, Real.log_zero, Measure.entropy_zero_measure,
      integral_zero_measure, mul_zero, zero_add, zero_div]
    exact hasDerivAt_const t 0
  let M : ℝ → ℝ := fun s ↦ ∫ x, g (s, x) ^ q s ∂μ
  let L : ℝ := ∫ x, g (t, x) ^ q t * Real.log (g (t, x)) ∂μ
  let D : ℝ := ∫ x, g (t, x) ^ (q t - 1) * g' (t, x) ∂μ
  have hgt : Continuous (fun x ↦ g (t, x)) :=
    hg.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, mem_univ _⟩)
  have hgt' : Continuous (fun x ↦ g' (t, x)) :=
    hg'.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, mem_univ _⟩)
  have hpow (r : ℝ) : Continuous (fun x ↦ g (t, x) ^ r) :=
    hgt.rpow_const (fun x ↦ Or.inl (hpos t ht x).ne')
  have hlog : Continuous (fun x ↦ Real.log (g (t, x))) :=
    hgt.log (fun x ↦ (hpos t ht x).ne')
  have hM : HasDerivAt M (q t * D + q' t * L) t := by
    have hDi : Integrable (fun x ↦ g (t, x) ^ (q t - 1) * g' (t, x)) μ :=
      ((hpow _).mul hgt').integrable_of_compactSpace
    have hLi : Integrable (fun x ↦ g (t, x) ^ q t * Real.log (g (t, x))) μ :=
      ((hpow _).mul hlog).integrable_of_compactSpace
    convert hasDerivAt_integral_rpow_of_continuousOn (μ := μ)
      hU hg hg' hdg hq' hdq hpos ht using 1
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hDi.const_mul _) (hLi.const_mul _)]
    apply integral_congr_ae
    exact ae_of_all _ fun _ ↦ by ring
  have hMpos : 0 < M t := by
    apply (integral_pos_iff_support_of_nonneg
      (fun x ↦ (Real.rpow_pos_of_pos (hpos t ht x) _).le)
      ((hpow _).integrable_of_compactSpace)).2
    have hne : ∀ x, g (t, x) ^ q t ≠ 0 := fun x ↦ (Real.rpow_pos_of_pos (hpos t ht x) _).ne'
    simpa [Function.support, hne] using (Measure.measure_univ_pos.mpr hμ.out)
  have hent : μ.entropy (fun x ↦ g (t, x) ^ q t) = q t * L - M t * Real.log (M t) := by
    rw [Measure.entropy_def, ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by dsimp only; rw [Real.log_rpow (hpos t ht x)]; ring
  have hev : (fun s ↦ Real.log (lpNorm (fun x ↦ g (s, x)) (.ofReal (q s)) μ))
      =ᶠ[𝓝 t] fun s ↦ Real.log (M s) / q s := by
    filter_upwards [hU.mem_nhds ht,
      (hdq t ht).continuousAt.eventually (lt_mem_nhds hqt)] with s hs hqs
    have hgs : Continuous (fun x ↦ g (s, x)) :=
      hg.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨hs, mem_univ _⟩)
    rw [log_lpNorm_eq_log_integral_norm_rpow_div hgs.aestronglyMeasurable hqs]
    simp only [Real.norm_of_nonneg (hpos s hs _).le, M]
  refine (((hM.log hMpos.ne').div (hdq t ht) hqt.ne').congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hent]
  dsimp only [M, D] at hMpos ⊢
  field_simp [hMpos.ne', hqt.ne']
  ring

end MeasureTheory
