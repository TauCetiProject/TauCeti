/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.InnerProductSpace.Modular.Basic
public import TauCeti.Analysis.InnerProductSpace.Modular.RegularizedOrbits
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Differentiability

/-!
# Analytic continuation of regularized modular orbits

Let `P` be a positive contraction with `W = P (1 - P)` of dense range. Suppose the unitaries
`U t` satisfy `U t (W y) = cfc (regularizedMultiplier t) P y` for all `y`. Then
`IsSelfAdjoint.hasRegularizedStripExtension_of_cfc` extends the orbit `t ↦ U t (P x)`
to a bounded continuous function on `-1 ≤ im z ≤ 0`, holomorphic in the interior.
Its values at `t - i/2` and `t - i` are `U t ((√W) x)` and `U t (x - P x)`, respectively.
The midline supplies the square-root term in the modular integral formula.

For `0 < p < 1`, the spectral multiplier is `p^(1 - i z) (1 - p)^(i z)`. On vectors `W y`,
the extra factor `p (1 - p)` gives `p^(2 - i z) (1 - p)^(1 + i z)`, holomorphic on
`-2 < im z < 1` even at the spectral endpoints. Contractivity on the closed unit strip
makes approximation by range vectors uniform there.

This is the strip argument for the product of powers in Rieffel and van Daele,
*A bounded operator approach to Tomita–Takesaki theory*, §3. Their Lemma 3.6 treats
the individual powers on a half-plane. Here we approximate on the range of `W`.
Adapted from Bora Basa’s `OperatorTheory.SpectralTheory.AnalyticOrbits`.
-/

open Set Complex Filter Topology

namespace TauCeti.Modular

/-- The spectral multiplier at imaginary part `v` on the closed strip. -/
private noncomputable def vertical (v : ℝ) (p : ℂ) : ℂ :=
  ((p.re ^ (1 + v) * (1 - p.re) ^ (-v) : ℝ) : ℂ)

/-- The multiplier on the range of the regularizer. -/
private noncomputable def stripSymbol (z p : ℂ) : ℂ :=
  (p.re : ℂ) ^ (2 - z * I) * ((1 - p.re : ℝ) : ℂ) ^ (1 + z * I)

private theorem stripSymbol_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {z : ℂ} (hz : z.im ∈ Icc (-1 : ℝ) 0) :
    stripSymbol z x = regularizedMultiplier z.re x * vertical z.im x := by
  have hl : 0 < (2 - z * I).re := by simp; linarith [hz.1]
  have hr : 0 < (1 + z * I).re := by simp; linarith [hz.2]
  rcases hx.1.eq_or_lt with h | h
  · subst x
    simp [stripSymbol, zero_cpow (ne_zero_of_re_pos hl)]
  rcases hx.2.eq_or_lt with h' | h'
  · subst x
    simp [stripSymbol, zero_cpow (ne_zero_of_re_pos hr)]
  have hq := sub_pos.mpr h'
  let lx : ℂ := Real.log x
  let lq : ℂ := Real.log (1 - x)
  have he : (Real.log ‖(1 - (x : ℂ)) / (x : ℂ)‖ : ℂ) = lq - lx := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_div, Complex.norm_of_nonneg (div_nonneg hq.le h.le)]
    simp only [Real.log_div hq.ne' h.ne', ofReal_sub, lx, lq]
  have hw : (x : ℂ) * (1 - x) = exp (lx + lq) := by
    simp [lx, lq, exp_add, ← ofReal_exp, Real.exp_log h, Real.exp_log hq]
  have hzI : z * I = z.re * I - z.im := by apply Complex.ext <;> simp
  have hexp : lx * (2 - z * I) + lq * (1 + z * I) =
      (lx + lq + z.re * (lq - lx) * I) + (lx * (1 + z.im) + lq * (-z.im)) := by
    linear_combination (lq - lx) * hzI
  rw [stripSymbol, regularizedMultiplier_apply, vertical, ofReal_re, hw]
  simpa only [cpow_def_of_ne_zero (ofReal_ne_zero.mpr h.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq.ne'), ← ofReal_log h.le, ← ofReal_log hq.le,
    Real.rpow_def_of_pos h, Real.rpow_def_of_pos hq, ofReal_mul, ofReal_exp, ofReal_add,
    ofReal_one, ofReal_neg, he, ← exp_add]
    using congrArg exp hexp

private theorem differentiableOn_cfc_stripSymbol {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] {p : A → Prop} [ContinuousFunctionalCalculus ℂ A p] (a : A) :
    DifferentiableOn ℂ (fun z => cfc (stripSymbol z) a) {z : ℂ | -2 < z.im ∧ z.im < 1} := by
  have hl (z : ℂ) (hz : -2 < z.im ∧ z.im < 1) : 0 < (2 - z * I).re := by
    simp
    linarith [hz.1]
  have hr (z : ℂ) (hz : -2 < z.im ∧ z.im < 1) : 0 < (1 + z * I).re := by
    simp
    linarith [hz.2]
  refine differentiableOn_cfc_fun a
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
    stripSymbol ?_ ?_
  · intro x hx
    have l : Continuous (fun y : ℂ × ℂ => (y.2.re, 2 - y.1 * I)) := by fun_prop
    have r : Continuous (fun y : ℂ × ℂ => (1 - y.2.re, 1 + y.1 * I)) := by fun_prop
    apply ContinuousAt.continuousWithinAt
    exact ((continuousAt_ofReal_cpow _ _ (.inl (hl _ hx.1))).comp (x := x) l.continuousAt).mul
      ((continuousAt_ofReal_cpow _ _ (.inl (hr _ hx.1))).comp (x := x) r.continuousAt)
  · intro x _
    exact ((differentiableOn_const _ |>.sub (differentiableOn_id.mul_const I)).const_cpow
      (.inr fun z hz => ne_zero_of_re_pos (hl z hz))).mul
      ((differentiableOn_const _ |>.add (differentiableOn_id.mul_const I)).const_cpow
        (.inr fun z hz => ne_zero_of_re_pos (hr z hz)))

private theorem continuous_vertical {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 0) :
    Continuous (vertical v) :=
  continuous_ofReal.comp
    (((Real.continuous_rpow_const (show 0 ≤ 1 + v by linarith [hv.1])).comp continuous_re).mul
      ((Real.continuous_rpow_const (neg_nonneg.mpr hv.2)).comp
        (continuous_const.sub continuous_re)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : H →L[ℂ] H} {U : ℝ → H ≃ₗᵢ[ℂ] H}

private theorem norm_vertical_le (hspec : ∀ p ∈ spectrum ℂ P, p.re ∈ Icc (0 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 0) :
    ‖cfc (vertical v) P‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro p hp
  obtain ⟨h₀, h₁⟩ := hspec p hp
  have hq := sub_nonneg.mpr h₁
  rw [vertical, norm_real, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg h₀ _) (Real.rpow_nonneg hq _))]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg hq _)
    (Real.rpow_le_one h₀ h₁ (by linarith [hv.1]))).trans
    (Real.rpow_le_one hq (sub_le_self _ h₀) (neg_nonneg.mpr hv.2))

/-- On the regularized range the shifted powers absorb both endpoint singularities. -/
private theorem orbit_on_range (hP : IsSelfAdjoint P)
    (hspec : ∀ p ∈ spectrum ℂ P, p.re ∈ Icc (0 : ℝ) 1)
    (hU : ∀ t x, U t (P (x - P x)) = cfc (regularizedMultiplier t) P x)
    (x : H) (z : ℂ) (hz : z.im ∈ Icc (-1 : ℝ) 0) :
    U z.re (cfc (vertical z.im) P ((P * (1 - P)) x)) = cfc (stripSymbol z) P x := by
  have comm := hP.commute_cfc
    ((Commute.refl P).mul_right ((Commute.one_right P).sub_right (Commute.refl P))) (vertical z.im)
  have hg : Continuous (regularizedMultiplier z.re) :=
    continuous_regularizedMultiplier.comp (Continuous.prodMk_right z.re)
  rw [← mul_apply_eq_comp, comm.eq, mul_apply_eq_comp, mul_apply_eq_comp,
    sub_apply, one_apply_eq_self, hU, ← mul_apply_eq_comp,
    ← cfc_mul _ _ _ hg.continuousOn (continuous_vertical hz).continuousOn]
  refine congrArg (fun A : H →L[ℂ] H => A x) (cfc_congr fun p hp => ?_)
  have e := stripSymbol_eq (hspec p hp) hz
  rw [← SpectrumRestricts.real_iff.mp hP.spectrumRestricts p hp] at e
  exact e.symm

/-- Approximation on the dense range is uniform on the whole closed strip. -/
private theorem analytic_orbit (hP : IsSelfAdjoint P)
    (hspec : ∀ p ∈ spectrum ℂ P, p.re ∈ Icc (0 : ℝ) 1)
    (hW : DenseRange (P * (1 - P) : H →L[ℂ] H))
    (hU : ∀ t x, U t (P (x - P x)) = cfc (regularizedMultiplier t) P x) (x : H) :
    let F (z : ℂ) := U z.re (cfc (vertical z.im) P x)
    ContinuousOn F {z | -1 ≤ z.im ∧ z.im ≤ 0} ∧
    DifferentiableOn ℂ F {z | -1 < z.im ∧ z.im < 0} := by
  let F (y : H) (z : ℂ) := U z.re (cfc (vertical z.im) P y)
  let s := {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0}
  let o := {z : ℂ | -1 < z.im ∧ z.im < 0}
  have hos : o ⊆ s := fun _ hz => ⟨hz.1.le, hz.2.le⟩
  let W := P * (1 - P)
  have := hW.nhdsWithin_neBot x
  have lim : TendstoUniformlyOn F (F x) (𝓝[range W] x) s := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)] with y hy z hz
    dsimp only [F]
    rw [(U z.re).isometry.dist_eq]
    exact ((cfc (vertical z.im) P).dist_le_opNorm x y).trans_lt
      ((mul_le_of_le_one_left dist_nonneg (norm_vertical_le hspec hz)).trans_lt
        (by rw [dist_comm]; exact hy))
  have hd : ∀ᶠ y in 𝓝[range W] x, DifferentiableOn ℂ (F y) s := by
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    obtain ⟨u, rfl⟩ := hy
    refine ((differentiableOn_cfc_stripSymbol P).clm_apply (differentiableOn_const u)).mono ?_
      |>.congr (fun z hz => orbit_on_range hP hspec hU u z hz)
    exact fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  exact ⟨lim.continuousOn (hd.mono fun _ h => h.continuousOn).frequently,
    (lim.mono hos).tendstoLocallyUniformlyOn.differentiableOn
      (hd.mono fun _ h => h.mono hos)
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))⟩

end TauCeti.Modular

open TauCeti.Modular

/-- **Bounded strip extension for regularized modular orbits.**
Let `P` be a positive contraction with `P (1 - P)` of dense range. If `U` acts on this
range by the regularized modular multiplier, the orbit of `P x` extends continuously
and boundedly to the strip of depths zero to one, holomorphically in the interior.
Its values at depths one half and one are the orbits of `√(P (1 - P)) x` and `x - P x`. -/
public theorem IsSelfAdjoint.hasRegularizedStripExtension_of_cfc
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : H →L[ℂ] H} (hP : IsSelfAdjoint P) (hs : spectrum ℝ P ⊆ Icc 0 1)
    (hW : DenseRange (P * (1 - P) : H →L[ℂ] H)) {U : ℝ → H ≃ₗᵢ[ℂ] H}
    (hU : ∀ t x, U t (P (x - P x)) = cfc (regularizedMultiplier t) P x) :
    HasRegularizedStripExtension U P (cfc (fun p : ℝ => Real.sqrt (p * (1 - p))) P) := by
  have hspec : ∀ p ∈ spectrum ℂ P, p.re ∈ Icc (0 : ℝ) 1 :=
    fun _ hp => hs (hP.spectrumRestricts.apply_mem hp)
  have top : cfc (vertical 0) P = P := by
    unfold vertical
    simpa using (cfc_real_eq_complex id hP).symm.trans (cfc_id ℝ P hP)
  have bot : cfc (vertical (-1)) P = 1 - P := by
    have e := (cfc_real_eq_complex (fun p => 1 - p) hP).symm
    rw [cfc_sub (fun _ : ℝ => 1) (fun x => x) P,
      cfc_const_one ℝ P hP, cfc_id' ℝ P hP] at e
    unfold vertical
    simpa using e
  have mid : cfc (vertical (-(1 / 2))) P = cfc (fun p : ℝ => Real.sqrt (p * (1 - p))) P := by
    rw [cfc_real_eq_complex _ hP]
    apply cfc_congr
    intro p hp
    obtain ⟨h₀, h₁⟩ := hspec p hp
    norm_num [vertical, Real.sqrt_eq_rpow, Real.mul_rpow h₀ (sub_nonneg.mpr h₁)]
  constructor
  intro x
  obtain ⟨hc, hd⟩ := analytic_orbit hP hspec hW hU x
  refine ⟨fun z => U z.re (cfc (vertical z.im) P x), hc, ?_, hd, ?_, ?_, ?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨‖x‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [(U z.re).norm_map]
    exact ((cfc (vertical z.im) P).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) (norm_vertical_le hspec hz))
  · intro t; simp [top]
  · intro t
    have him : ((t : ℂ) - ((1 / 2 : ℝ) : ℂ) * I).im = -(1 / 2 : ℝ) := by simp
    simp only [him, mid]
    simp
  · intro t; simp [bot]
