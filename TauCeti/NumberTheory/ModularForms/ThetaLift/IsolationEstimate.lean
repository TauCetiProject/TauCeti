/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Normed.Group.Basic
public import TauCeti.RepresentationTheory.DiscreteSeries.HolomorphicWeight
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.RepresentationTheory.DiscreteSeries.CircleMean
import TauCeti.MeasureTheory.Integral.Bochner.VanishingIntegral

/-!
# The isolation estimate

Let `G = U(ε)^Φ` be the real points of a product of unitary groups, with a left-invariant
measure `μ`, and let `F` be a function on a monoid `X` (the adelic group, with an embedding
`ι : G →* X`) such that `h ↦ F (y ι(h))` is holomorphic of weight `u`
(`TauCeti.DiscreteSeries.IsHolOfWeight`) for every `y`, and `F` has a peak (`TauCeti.IsPeak`:
`‖F y‖` exceeds half of `sup ‖F‖`). Let `K₀` be a bounded function on `G`. Suppose that at
every peak `y` of `F` some `K`, holomorphic of weight `u - u'`, with `‖K - K₀‖ ≤ δ w`, satisfies
`∫ conj (F (y ι(h))) K(h) m_{u'}(h) dh = 0`, where `m_u = TauCeti.DiscreteSeries.holMinorsPi ε u`
is the basic holomorphic function. If `∫ ‖m_u‖² > 0`, `‖m_{u'}‖ w` is integrable with
`∫ ‖m_{u'}‖ w ≤ B ∫ ‖m_u‖²`, `1 ≤ w` and `w 1 = 1`, then `‖K₀ 1‖ ≤ (4 B + 1) δ`.

This is part (b) of the isolation estimate, with the conclusion of part (a) (the bound for
`w h = ‖h‖ ^ (6 n_*)` and `B = b ^ n_*`) taken as the hypotheses on `w` and `B`.

The proof averages the orthogonality relations over the rotated peaks `x θ = z ι(diag (θ ^ o))`,
`θ` in the circle: replacing the kernel at `x θ` by the kernel at `z` costs at most
`2 δ (2 ‖F z‖) B ∫ ‖m_u‖²` (`TauCeti.norm_integral_le_of_norm_sub_le_of_integral_eq_zero`), as
`‖F‖ ≤ 2 ‖F z‖` at a peak. The circle mean
(`TauCeti.DiscreteSeries.IsHolOfWeight.integral_haarAddCircle_eq_holMinorsPi_mul`) and the
reproducing formula (`TauCeti.DiscreteSeries.IsHolOfWeight.integral_mul_conj_holMinorsPi`, applied
to `K m_{u'}`, holomorphic of weight `u`) turn the averaged integral into
`(∫ ‖m_u‖²) K(1) conj (F z)`, and `F z ≠ 0`. The averaging step is a private lemma for an
abstract family of rotated points and phases.

## Main results

* `TauCeti.ThetaLift.norm_apply_one_le_of_forall_isPeak`: the isolation estimate
  `‖K₀ 1‖ ≤ (4 B + 1) δ`.

## References

* `https://github.com/lsernau/grh-lean` (`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
  Copyright 2026 Anthropic, PBC),
  `grh/src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean`:
  `New.Data.norm_apply_one_le_of_forall_isPeak` and
  `New.Data.integral_mul_norm_apply_one_mul_le`, with the averaging step made abstract.

Adapted from Tau Ceti PR #48150 by suii00.
-/

public section

open MeasureTheory
open scoped ComplexConjugate

namespace TauCeti.ThetaLift

/-- The isolation estimate for an abstract averaging family. Suppose that at every peak `y` of
`F` some kernel `K` of class `P` with `‖K - K₀‖ ≤ δ w` satisfies
`∫ conj (F (act y h)) K(h) m'(h) dh = 0`. If the peak `z` has rotated points `x θ` whose
phase-corrected translates average to `conj (m(h) F z)`, the kernels of class `P` satisfy the
reproducing formula `∫ K m' conj m = (∫ ‖m‖²) K(e)`, the integrands are integrable for the
kernels of class `P` within `δ w` of `K₀`, `∫ ‖m'‖ w ≤ B ∫ ‖m‖²` and `w e = 1`, then
`‖K₀ e‖ ≤ (4 B + 1) δ`. -/
private theorem norm_apply_le_of_mean {X G Θ : Type*} [MeasurableSpace G] [MeasurableSpace Θ]
    {μ : Measure G} {ν : Measure Θ} [SFinite μ] [IsProbabilityMeasure ν]
    {act : X → G → X} {F : X → ℂ} {z : X} {x : Θ → X} {a : Θ → ℂ} {P : (G → ℂ) → Prop}
    {K₀ m m' : G → ℂ} {w : G → ℝ} {e : G} {B δ : ℝ}
    (hz : IsPeak F z) (hx : ∀ θ, ‖F z‖ ≤ ‖F (x θ)‖) (ha : ∀ θ, ‖a θ‖ ≤ 1)
    (hmean : ∀ h, ∫ θ, conj (F (act (x θ) h) * a θ) ∂ν = conj (m h * F z))
    (hm : 0 < ∫ h, ‖m h‖ ^ 2 ∂μ)
    (hrepr : ∀ K, P K → Integrable (fun h ↦ K h * m' h * conj (m h)) μ →
      ∫ h, K h * m' h * conj (m h) ∂μ = (∫ h, ‖m h‖ ^ 2 ∂μ : ℝ) * K e)
    (hint : ∀ K, P K → (∀ h, ‖K h - K₀ h‖ ≤ δ * w h) → Integrable
      (Function.uncurry fun θ h ↦ conj (F (act (x θ) h) * a θ) * K h * m' h) (ν.prod μ))
    (hint' : ∀ K, P K → (∀ h, ‖K h - K₀ h‖ ≤ δ * w h) → ∀ θ,
      Integrable (fun h ↦ conj (F (act (x θ) h)) * K h * m' h) μ)
    (hmw : Integrable (fun h ↦ ‖m' h‖ * w h) μ)
    (hB : ∫ h, ‖m' h‖ * w h ∂μ ≤ B * ∫ h, ‖m h‖ ^ 2 ∂μ) (hwe : w e = 1)
    (horth : ∀ y, IsPeak F y → ∃ K, P K ∧ (∀ h, ‖K h - K₀ h‖ ≤ δ * w h) ∧
      ∫ h, conj (F (act y h)) * K h * m' h ∂μ = 0) :
    ‖K₀ e‖ ≤ (4 * B + 1) * δ := by
  set I := ∫ h, ‖m h‖ ^ 2 ∂μ
  obtain ⟨K, hKP, hK, -⟩ := horth z hz
  have hKe₀ : ‖K e - K₀ e‖ ≤ δ := by simpa [hwe] using hK e
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hKe₀
  choose K' hK'P hK' hK'orth using fun θ ↦ horth (x θ) (hz.of_norm_le (hx θ))
  let W (θ : Θ) (h : G) : ℂ := conj (F (act (x θ) h) * a θ)
  have hW (θ : Θ) (h : G) : ‖W θ h‖ ≤ 2 * ‖F z‖ := by
    simpa [W] using mul_le_mul (hz.norm_le (act (x θ) h)) (ha θ) (norm_nonneg _) (by positivity)
  have hWK' (θ : Θ) (h : G) : W θ h * K' θ h * m' h =
      conj (F (act (x θ) h)) * K' θ h * m' h * conj (a θ) := by
    simp only [W, map_mul]; ring
  -- Replacing the kernel `K' θ` at the peak `x θ` by `K` costs `2 δ (2 ‖F z‖) B I`.
  have hslice (θ : Θ) : ‖∫ h, W θ h * K h * m' h ∂μ‖ ≤ 2 * δ * (2 * ‖F z‖) * (B * I) := by
    refine (norm_integral_le_of_norm_sub_le_of_integral_eq_zero
      (f' := fun h ↦ W θ h * K' θ h * m' h) ?_ ?_ (hmw.const_mul (2 * δ * (2 * ‖F z‖)))
      (.of_forall fun h ↦ ?_)).trans ?_
    · simpa only [hWK'] using (hint' _ (hK'P θ) (hK' θ) θ).mul_const (conj (a θ))
    · simp only [hWK', integral_mul_const, hK'orth θ, zero_mul]
    · calc ‖W θ h * K h * m' h - W θ h * K' θ h * m' h‖ = ‖W θ h * (K h - K' θ h) * m' h‖ := by
            rw [mul_sub, sub_mul]
        _ ≤ ‖W θ h‖ * ‖K h - K' θ h‖ * ‖m' h‖ := norm_mul₃_le
        _ ≤ 2 * ‖F z‖ * (δ * w h + δ * w h) * ‖m' h‖ := by
            grw [hW θ h, norm_sub_le_norm_sub_add_norm_sub _ (K₀ h), norm_sub_rev (K₀ h), hK,
              hK' θ]
        _ = 2 * δ * (2 * ‖F z‖) * (‖m' h‖ * w h) := by ring
    · rw [integral_const_mul]; gcongr
  have havg : ‖∫ θ, ∫ h, W θ h * K h * m' h ∂μ ∂ν‖ ≤ 2 * δ * (2 * ‖F z‖) * (B * I) := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (.of_forall hslice)
  -- The mean over `θ` and the reproducing formula evaluate the averaged integral.
  have hinner (h : G) :
      ∫ θ, W θ h * K h * m' h ∂ν = K h * m' h * conj (m h) * conj (F z) := by
    calc ∫ θ, W θ h * K h * m' h ∂ν = ∫ θ, K h * m' h * W θ h ∂ν := by
          congr with θ; ring
      _ = _ := by rw [integral_const_mul, show ∫ θ, W θ h ∂ν = _ from hmean h, map_mul]; ring
  have hKint : Integrable (fun h ↦ K h * m' h * conj (m h)) μ := by
    rw [← integrable_mul_const_iff (c := conj (F z)) (by simpa using hz.ne_zero)]
    exact (hint K hKP hK).integral_prod_right.congr (.of_forall hinner)
  have hmain : I * ‖K e‖ * ‖F z‖ ≤ 2 * δ * (2 * ‖F z‖) * (B * I) := by
    calc I * ‖K e‖ * ‖F z‖ = ‖∫ h, ∫ θ, W θ h * K h * m' h ∂ν ∂μ‖ := by
          simp only [hinner, integral_mul_const, hrepr K hKP hKint, norm_mul,
            Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hm.le]
      _ = ‖∫ θ, ∫ h, W θ h * K h * m' h ∂μ ∂ν‖ := by
          rw [integral_integral_swap (hint K hKP hK)]
      _ ≤ _ := havg
  have hKe : ‖K e‖ ≤ 4 * B * δ := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hm (norm_pos_iff.2 hz.ne_zero))
    linarith
  linarith [norm_le_insert (K e) (K₀ e)]

open DiscreteSeries in
/-- **The isolation estimate.** Let `F` be a function on a monoid `X` (the adelic group, with
`ι` the embedding of the real group `G = U(ε)^Φ`) that is holomorphic of weight `u` in the
archimedean variable and has a peak, let `K₀` be bounded, and let `μ` be a left-invariant
measure on `G`. Suppose that at every peak `y` of `F` some `K`, holomorphic of weight `u - u'`
with `‖K - K₀‖ ≤ δ w`, satisfies `∫ conj (F (y ι(h))) K(h) m_{u'}(h) dh = 0`. If
`∫ ‖m_{u'}‖ w ≤ B ∫ ‖m_u‖²` with `∫ ‖m_u‖² > 0`, `1 ≤ w` and `w 1 = 1`, then
`‖K₀ 1‖ ≤ (4 B + 1) δ`. Here `m_u = holMinorsPi ε u`. -/
theorem norm_apply_one_le_of_forall_isPeak {n Φ X : Type*} [Fintype n] [DecidableEq n]
    [Fintype Φ] [Monoid X] {ε : n → ℤˣ} {o : n → ℤ} {u u' : Φ → n → ℤ}
    [MeasurableSpace (Φ → Fock.unitaryGroup ε)] [BorelSpace (Φ → Fock.unitaryGroup ε)]
    {μ : Measure (Φ → Fock.unitaryGroup ε)} [SFinite μ] [μ.IsMulLeftInvariant]
    {ι : (Φ → Fock.unitaryGroup ε) →* X} {F : X → ℂ} {K₀ : (Φ → Fock.unitaryGroup ε) → ℂ}
    {w : (Φ → Fock.unitaryGroup ε) → ℝ} {B C δ : ℝ}
    (ho : IsPosFirstOrder ε o) (hu : ∀ τ, IsKDominant ε o (u τ))
    (hu' : ∀ τ, IsKDominant ε o (u' τ)) (hF : ∀ y, IsHolOfWeight ε o u fun h ↦ F (y * ι h))
    (hpeak : ∃ z, IsPeak F z) (hK₀ : ∀ h, ‖K₀ h‖ ≤ C)
    (hm : 0 < ∫ h, ‖holMinorsPi ε u h‖ ^ 2 ∂μ)
    (hmw : Integrable (fun h ↦ ‖holMinorsPi ε u' h‖ * w h) μ)
    (hB : ∫ h, ‖holMinorsPi ε u' h‖ * w h ∂μ ≤ B * ∫ h, ‖holMinorsPi ε u h‖ ^ 2 ∂μ)
    (hw : ∀ h, 1 ≤ w h) (hw1 : w 1 = 1)
    (horth : ∀ y, IsPeak F y → ∃ K, IsHolOfWeight ε o (u - u') K ∧
      (∀ h, ‖K h - K₀ h‖ ≤ δ * w h) ∧
      ∫ h, conj (F (y * ι h)) * K h * holMinorsPi ε u' h ∂μ = 0) :
    ‖K₀ 1‖ ≤ (4 * B + 1) * δ := by
  obtain ⟨z, hz⟩ := hpeak
  have hm' : IsHolOfWeight ε o u' (holMinorsPi ε u') := isHolOfWeight_holMinorsPi ho hu'
  -- The rotations `r θ = diag (θ ^ o)` and the phases `a θ = χ_u(θ)⁻¹`, of modulus one.
  let r (θ : UnitAddCircle) : Φ → Fock.unitaryGroup ε :=
    fun _ ↦ Fock.diagTorus ε fun i ↦ θ.toCircle ^ o i
  let a (θ : UnitAddCircle) : Circle := (∏ τ, ∏ i, (θ.toCircle ^ o i) ^ u τ i)⁻¹
  have hr : Continuous r := continuous_pi fun _ ↦ by fun_prop
  have ha : Continuous fun θ ↦ (a θ : ℂ) := by fun_prop
  have hFr (θ : UnitAddCircle) (h) : F (z * ι (r θ) * ι h) = F (z * ι (r θ * h)) := by
    rw [mul_assoc, map_mul]
  obtain ⟨K₁, -, hK₁, -⟩ := horth z hz
  have hδ : 0 ≤ δ := by simpa [hw1] using (norm_nonneg _).trans (hK₁ 1)
  -- The integrands are bounded by `2 ‖F z‖ (C + δ) ‖m_{u'}‖ w`.
  have hbd {K : (Φ → Fock.unitaryGroup ε) → ℂ} (hK : ∀ h, ‖K h - K₀ h‖ ≤ δ * w h) (y : X) (h) :
      ‖conj (F y) * K h * holMinorsPi ε u' h‖ ≤
        2 * ‖F z‖ * (C + δ) * (‖holMinorsPi ε u' h‖ * w h) := by
    have hKh : ‖K h‖ ≤ (C + δ) * w h := by
      nlinarith [norm_le_insert' (K h) (K₀ h), hK h, hK₀ h, hw h, norm_nonneg (K₀ h), hδ]
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have := hz.norm_le y
    have := norm_nonneg (holMinorsPi ε u' h)
    calc _ ≤ 2 * ‖F z‖ * ((C + δ) * w h) * ‖holMinorsPi ε u' h‖ := by gcongr
      _ = _ := by ring
  refine norm_apply_le_of_mean (ν := AddCircle.haarAddCircle) (act := fun y h ↦ y * ι h)
    (x := fun θ ↦ z * ι (r θ)) (a := fun θ ↦ a θ) (P := IsHolOfWeight ε o (u - u')) (e := 1)
    (m := holMinorsPi ε u) hz (fun θ ↦ ?_) (fun θ ↦ by simp) (fun h ↦ ?_) hm
    (fun K hK hint ↦ ?_) (fun K hK hKδ ↦ ?_) (fun K hK hKδ θ ↦ ?_) hmw hB hw1 horth
  · have := (hF z).apply_mul_diagTorus (h := 1) (by simp) fun _ i ↦ θ.toCircle ^ o i
    simp only [one_mul, map_one, mul_one] at this
    rw [this, norm_mul]
    simp
  · rw [integral_conj]
    congr 1
    simpa [a, r, mul_assoc, Circle.coe_prod, Circle.coe_zpow, Circle.coe_inv] using
      (hF z).integral_haarAddCircle_eq_holMinorsPi_mul ho hu h
  · have hKm := hK.mul (isPosFirstOrder_iff.1 ho).1 hm'
    rw [sub_add_cancel] at hKm
    simpa using hKm.integral_mul_conj_holMinorsPi ho hu hint
  · refine ((integrable_const (1 : ℝ)).mul_prod (hmw.const_mul (2 * ‖F z‖ * (C + δ)))).mono'
      (Continuous.aestronglyMeasurable ?_) (.of_forall fun p ↦ ?_)
    · have hFc : Continuous fun p : UnitAddCircle × _ ↦ F (z * ι (r p.1) * ι p.2) :=
        ((hF z).continuous.comp ((hr.comp continuous_fst).mul continuous_snd)).congr
          fun p ↦ (hFr p.1 p.2).symm
      exact ((Complex.continuous_conj.comp (hFc.mul (ha.comp continuous_fst))).mul
        (hK.continuous.comp continuous_snd)).mul (hm'.continuous.comp continuous_snd)
    · simpa [Function.uncurry, map_mul, mul_assoc] using hbd hKδ _ p.2
  · refine (hmw.const_mul (2 * ‖F z‖ * (C + δ))).mono' (Continuous.aestronglyMeasurable ?_)
      (.of_forall fun h ↦ hbd hKδ _ h)
    exact ((Complex.continuous_conj.comp (hF _).continuous).mul hK.continuous).mul
      hm'.continuous

end TauCeti.ThetaLift
