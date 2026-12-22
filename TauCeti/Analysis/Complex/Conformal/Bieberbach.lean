/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.AreaTheorem
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Curve.Circle.Basic
import TauCeti.Analysis.Complex.Conformal.SquareRoots
import TauCeti.Analysis.Convex.SimplyConnected
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Bieberbach's first coefficient bound

This file proves Bieberbach's first coefficient theorem for normalized univalent functions on the
unit disc, in the form needed for the parabolic branch of the uniformization theorem: if
`f : ℂ → ℂ` is holomorphic and injective on `𝔻`, with `f 0 = 0` and `deriv f 0 = 1`, then
`‖iteratedDeriv 2 f 0‖ ≤ 4` (equivalently, the coefficient `a₂` of `z²` has `‖a₂‖ ≤ 2`).

The proof is the classical odd-symmetrization argument. Writing `f = w * q` with `q = dslope f 0`,
the even function `q (z ^ 2)` has a holomorphic square root `s` on `𝔻`, normalized by `s 0 = 1`.
Then `F z = z * s z` is odd and injective on `𝔻`, satisfies `F z ^ 2 = f (z ^ 2)` and `F' 0 = 1`,
so `g ζ = 1 / F (1 / ζ)` is exterior univalent at infinity and the exterior area theorem bounds its
coefficient of `ζ⁻¹` by `1`. A residue computation identifies this coefficient with
`- iteratedDeriv 2 f 0 / 4`, giving the bound.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Real Topology

namespace TauCeti

/-- **Bieberbach's first coefficient bound**: if `f : 𝔻 → ℂ` is holomorphic and injective with
`f 0 = 0` and `deriv f 0 = 1`, then `‖iteratedDeriv 2 f 0‖ ≤ 4`. -/
abbrev BieberbachFirstCoefficient : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) →
    Set.InjOn f (Metric.ball 0 1) → f 0 = 0 → deriv f 0 = 1 →
    ‖iteratedDeriv 2 f 0‖ ≤ 4

private lemma sq_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)

/-- The second derivative of a product of two holomorphic functions on the unit disc at `0`. -/
private lemma iteratedDeriv_two_mul {u v : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u (Metric.ball 0 1))
    (hv : AnalyticOnNhd ℂ v (Metric.ball 0 1)) :
    iteratedDeriv 2 (fun w => u w * v w) 0 =
      iteratedDeriv 2 u 0 * v 0 + 2 * deriv u 0 * deriv v 0 + u 0 * iteratedDeriv 2 v 0 := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hu' : AnalyticOnNhd ℂ (deriv u) (Metric.ball 0 1) := hu.deriv
  have hv' : AnalyticOnNhd ℂ (deriv v) (Metric.ball 0 1) := hv.deriv
  have hderiv : deriv (fun w => u w * v w) =ᶠ[𝓝 0]
      fun w => deriv u w * v w + u w * deriv v w := by
    filter_upwards [hball.mem_nhds h0] with w hw
    exact (((hu w hw).differentiableAt.hasDerivAt).mul
      ((hv w hw).differentiableAt.hasDerivAt)).deriv
  have htwo : iteratedDeriv 2 (fun w => u w * v w) 0 =
      deriv (deriv (fun w => u w * v w)) 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  have h1 : HasDerivAt (fun w => deriv u w * v w)
      (deriv (deriv u) 0 * v 0 + deriv u 0 * deriv v 0) 0 :=
    ((hu' 0 h0).differentiableAt.hasDerivAt).mul ((hv 0 h0).differentiableAt.hasDerivAt)
  have h2 : HasDerivAt (fun w => u w * deriv v w)
      (deriv u 0 * deriv v 0 + u 0 * deriv (deriv v) 0) 0 :=
    ((hu 0 h0).differentiableAt.hasDerivAt).mul ((hv' 0 h0).differentiableAt.hasDerivAt)
  have hsum : HasDerivAt (fun w => deriv u w * v w + u w * deriv v w)
      (deriv (deriv u) 0 * v 0 + deriv u 0 * deriv v 0 +
        (deriv u 0 * deriv v 0 + u 0 * deriv (deriv v) 0)) 0 := by
    have h := h1.add h2
    have hfun : (fun w => deriv u w * v w + u w * deriv v w) =
        (fun w => deriv u w * v w) + fun w => u w * deriv v w := rfl
    rw [hfun]
    exact h
  have hu2 : iteratedDeriv 2 u 0 = deriv (deriv u) 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  have hv2 : iteratedDeriv 2 v 0 = deriv (deriv v) 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  rw [htwo, hderiv.deriv_eq, hsum.deriv, hu2, hv2]
  ring

/-- The second derivative of `w ↦ q (w ^ 2)` at `0` for holomorphic `q` on the unit disc. -/
private lemma iteratedDeriv_two_comp_square {q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q (Metric.ball 0 1)) :
    iteratedDeriv 2 (fun w => q (w ^ 2)) 0 = 2 * deriv q 0 := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hq' : AnalyticOnNhd ℂ (deriv q) (Metric.ball 0 1) := hq.deriv
  have hderiv : deriv (fun w => q (w ^ 2)) =ᶠ[𝓝 0]
      fun w => 2 * w * deriv q (w ^ 2) := by
    filter_upwards [hball.mem_nhds h0] with w hw
    have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * w) w := by
      simpa using hasDerivAt_pow 2 w
    have hqat : HasDerivAt q (deriv q (w ^ 2)) (w ^ 2) :=
      (hq (w ^ 2) (sq_mem_ball hw)).differentiableAt.hasDerivAt
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (HasDerivAt.comp (h := fun z : ℂ => z ^ 2) w hqat hsq).deriv
  have htwo : iteratedDeriv 2 (fun w => q (w ^ 2)) 0 =
      deriv (deriv (fun w => q (w ^ 2))) 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  have h1 : HasDerivAt (fun w : ℂ => 2 * w) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => deriv q (w ^ 2)) 0 0 := by
    have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * 0) 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℂ)
    have hqat : HasDerivAt (deriv q) (deriv (deriv q) 0) ((fun z : ℂ => z ^ 2) 0) := by
      simpa using (hq' 0 h0).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun w : ℂ => deriv q (w ^ 2)) 0 0 := by
      simpa [Function.comp_def] using
        (HasDerivAt.comp (h := fun z : ℂ => z ^ 2) 0 hqat hsq)
    exact hcomp
  rw [htwo, hderiv.deriv_eq]
  have hprod : HasDerivAt (fun w : ℂ => 2 * w * deriv q (w ^ 2)) (2 * deriv q 0) 0 := by
    have h := h1.mul h2
    have hfun : (fun w : ℂ => 2 * w * deriv q (w ^ 2)) =
        (fun w : ℂ => 2 * w) * fun w : ℂ => deriv q (w ^ 2) := rfl
    rw [hfun]
    simpa using h
  exact hprod.deriv

/-- Factoring `f w = w * q w` with `q = dslope f 0`, then normalizing a holomorphic square root of
`z ↦ q (z ^ 2)` on the unit disc. -/
private lemma exists_squareRoot_dslope {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hderiv : deriv f 0 = 1) :
    ∃ (q s : ℂ → ℂ),
      AnalyticOnNhd ℂ q (Metric.ball 0 1) ∧ q 0 = 1 ∧ (∀ w : ℂ, w * q w = f w) ∧
        (∀ w ∈ Metric.ball 0 1, q w ≠ 0) ∧
        AnalyticOnNhd ℂ s (Metric.ball 0 1) ∧ s 0 = 1 ∧
        (∀ z ∈ Metric.ball 0 1, s z ^ 2 = q (z ^ 2)) ∧
        (∀ z ∈ Metric.ball 0 1, s z ≠ 0) := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  let q : ℂ → ℂ := dslope f 0
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (f := f) (c := 0) (s := Metric.ball 0 1)
      (hball.mem_nhds h0ball)).mpr hf
  have hq_analytic : AnalyticOnNhd ℂ q (Metric.ball 0 1) := hq_diff.analyticOnNhd hball
  have hq_zero : q 0 = 1 := by
    simp [q, dslope_same, hderiv]
  have hq_mul : ∀ w : ℂ, w * q w = f w := by
    intro w
    have h := sub_smul_dslope_of_zero (f := f) (a := 0) hf0 w
    simpa [q, sub_zero, smul_eq_mul] using h
  have hq_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, q w ≠ 0 := by
    intro w hw hzero
    by_cases hw0 : w = 0
    · subst hw0
      rw [hq_zero] at hzero
      exact one_ne_zero hzero
    · have hfw : f w = 0 := by
        have h := hq_mul w
        rw [hzero, mul_zero] at h
        exact h.symm
      have hw_eq : w = 0 := hinj hw h0ball (by simpa [hf0] using hfw)
      exact hw0 hw_eq
  let G : ℂ → ℂ := fun z => q (z ^ 2)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := by
    refine hq_diff.comp (differentiableOn_id.pow 2) ?_
    intro z hz
    exact sq_mem_ball hz
  have hG_ne : (0 : ℂ) ∉ G '' Metric.ball 0 1 := by
    rintro ⟨z, hz, hGz⟩
    exact hq_ne (z ^ 2) (sq_mem_ball hz) hGz
  have hSC : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    _root_.Convex.isSimplyConnected (_root_.convex_ball (0 : ℂ) 1)
      (nonempty_ball.2 zero_lt_one)
  obtain ⟨s, hs_diff, hs_sq⟩ :=
    (IsSimplyConnected.hasHolomorphicSquareRoots hSC hball).exists_differentiableOn_sq_eq
      hG_diff hG_ne
  have hs0_sq : s 0 ^ 2 = 1 := by
    have h := hs_sq h0ball
    simpa [G, hq_zero] using h
  have hs0_ne : s 0 ≠ 0 := by
    intro h
    rw [h] at hs0_sq
    norm_num at hs0_sq
  let s' : ℂ → ℂ := fun z => (s 0)⁻¹ * s z
  have hs'_diff : DifferentiableOn ℂ s' (Metric.ball 0 1) :=
    (differentiableOn_const (s 0)⁻¹).mul hs_diff
  have hs'_zero : s' 0 = 1 := by
    simp [s', hs0_ne]
  have hs'_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1, s' z ^ 2 = q (z ^ 2) := by
    intro z hz
    have h1 : s z ^ 2 = q (z ^ 2) := hs_sq hz
    have h2 : (s 0)⁻¹ ^ 2 = 1 := by
      rw [inv_pow, hs0_sq, inv_one]
    calc
      s' z ^ 2 = (s 0)⁻¹ ^ 2 * s z ^ 2 := by simp [s', mul_pow]
      _ = 1 * q (z ^ 2) := by rw [h2, h1]
      _ = q (z ^ 2) := one_mul _
  have hs'_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, s' z ≠ 0 := by
    intro z hz hz0
    have h := hs'_sq z hz
    rw [hz0, zero_pow two_ne_zero] at h
    exact hq_ne (z ^ 2) (sq_mem_ball hz) h.symm
  exact ⟨q, s', hq_analytic, hq_zero, hq_mul, hq_ne,
    hs'_diff.analyticOnNhd hball, hs'_zero, hs'_sq, hs'_ne⟩

/-- A holomorphic square root `s` of `z ↦ q (z ^ 2)` with `s 0 = 1` is even. -/
private lemma even_of_sq_eq_comp_square {q s : ℂ → ℂ}
    (hs : AnalyticOnNhd ℂ s (Metric.ball 0 1))
    (hsq : ∀ z ∈ Metric.ball 0 1, s z ^ 2 = q (z ^ 2))
    (hsz : ∀ z ∈ Metric.ball 0 1, s z ≠ 0) :
    ∀ z ∈ Metric.ball 0 1, s (-z) = s z := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hs_diff : DifferentiableOn ℂ s (Metric.ball 0 1) := hs.differentiableOn
  let eh : ℂ → ℂ := fun z => s (-z) / s z
  have hneg : MapsTo (fun z : ℂ => -z) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    simpa [mem_ball_zero_iff, norm_neg] using hz
  have heh_diff : DifferentiableOn ℂ eh (Metric.ball 0 1) :=
    (hs_diff.comp differentiableOn_id.neg hneg).div hs_diff hsz
  have heh_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1, eh z ^ 2 = 1 := by
    intro z hz
    have hzneg : -z ∈ Metric.ball (0 : ℂ) 1 := hneg hz
    have h1 : s (-z) ^ 2 = s z ^ 2 := by
      rw [hsq (-z) hzneg, hsq z hz]
      congr 1
      ring
    dsimp only [eh]
    rw [div_pow, h1]
    exact div_self (pow_ne_zero 2 (hsz z hz))
  have heh_zero : eh 0 = 1 := by
    dsimp only [eh]
    simpa using div_self (hsz 0 h0ball)
  have heh_deriv_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv eh z = 0 := by
    intro z hz
    have hz_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z := hball.mem_nhds hz
    have heq : eh ^ 2 =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
      filter_upwards [hz_nhds] with w hw
      exact heh_sq w hw
    have hd1 : deriv (eh ^ 2) z = 0 := by
      rw [heq.deriv_eq, deriv_const]
    have hd2 : deriv (eh ^ 2) z = 2 * eh z * deriv eh z := by
      have hdat : DifferentiableAt ℂ eh z := heh_diff.differentiableAt hz_nhds
      simpa using (hdat.hasDerivAt.pow 2).deriv
    have heh_ne : eh z ≠ 0 := by
      intro h
      have := heh_sq z hz
      rw [h] at this
      norm_num at this
    have h2 : 2 * eh z * deriv eh z = 0 := hd2.symm.trans hd1
    rcases mul_eq_zero.mp h2 with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · norm_num at h'
      · exact absurd h' heh_ne
    · exact h
  have heh_const : ∀ z ∈ Metric.ball (0 : ℂ) 1, eh z = 1 := by
    intro z hz
    have h := hball.is_const_of_deriv_eq_zero (_root_.convex_ball (0 : ℂ) 1).isPreconnected
      heh_diff heh_deriv_zero hz h0ball
    simpa [heh_zero] using h
  intro z hz
  have h := heh_const z hz
  dsimp only [eh] at h
  exact (div_eq_one_iff_eq (hsz z hz)).mp h

/-- First derivative at `0` of an even holomorphic square root of `z ↦ q (z ^ 2)` vanishes. -/
private lemma deriv_eq_zero_of_sq_eq_comp_square {q s : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 1))
    (hs : AnalyticOnNhd ℂ s (Metric.ball 0 1))
    (hs0 : s 0 = 1)
    (hsq : ∀ z ∈ Metric.ball 0 1, s z ^ 2 = q (z ^ 2)) :
    deriv s 0 = 0 := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hs_at0 : DifferentiableAt ℂ s 0 := (hs 0 h0ball).differentiableAt
  have hsq_eq : (fun w : ℂ => s w ^ 2) =ᶠ[𝓝 0] fun w => q (w ^ 2) := by
    filter_upwards [hball.mem_nhds h0ball] with w hw
    exact hsq w hw
  have hderiv_eq : deriv (fun w : ℂ => s w ^ 2) 0 = deriv (fun w : ℂ => q (w ^ 2)) 0 :=
    hsq_eq.deriv_eq
  have hL : deriv (fun w : ℂ => s w ^ 2) 0 = 2 * deriv s 0 := by
    have h := (hs_at0.hasDerivAt.pow 2).deriv
    have h' : deriv (s ^ 2) 0 = 2 * deriv s 0 := by simpa [hs0] using h
    exact h'
  have hR : deriv (fun w : ℂ => q (w ^ 2)) 0 = 0 := by
    have hq_d0 : HasDerivAt q (deriv q 0) 0 := (hq 0 h0ball).differentiableAt.hasDerivAt
    have hsq_d0 : HasDerivAt (fun w : ℂ => w ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℂ)
    have hqat : HasDerivAt q (deriv q 0) ((fun z : ℂ => z ^ 2) 0) := by simpa using hq_d0
    have hcomp : HasDerivAt (fun w : ℂ => q (w ^ 2)) 0 0 := by
      simpa [Function.comp_def] using
        (HasDerivAt.comp (h := fun z : ℂ => z ^ 2) 0 hqat hsq_d0)
    exact hcomp.deriv
  have h2 : 2 * deriv s 0 = 0 := hL.symm.trans (hderiv_eq.trans hR)
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Second derivative at `0` of an even holomorphic square root of `z ↦ q (z ^ 2)`. -/
private lemma iteratedDeriv_two_of_sq_eq_comp_square {q s : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 1))
    (hs : AnalyticOnNhd ℂ s (Metric.ball 0 1))
    (hs0 : s 0 = 1) (hsderiv0 : deriv s 0 = 0)
    (hsq : ∀ z ∈ Metric.ball 0 1, s z ^ 2 = q (z ^ 2)) :
    iteratedDeriv 2 s 0 = deriv q 0 := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hsq_fun : (fun w : ℂ => s w ^ 2) =ᶠ[𝓝 0] fun w => s w * s w :=
    Filter.Eventually.of_forall fun w => pow_two (s w)
  have h1 : iteratedDeriv 2 (fun w : ℂ => s w ^ 2) 0 =
      iteratedDeriv 2 (fun w : ℂ => s w * s w) 0 := hsq_fun.iteratedDeriv_eq 2
  have h2 : iteratedDeriv 2 (fun w : ℂ => s w * s w) 0 = 2 * iteratedDeriv 2 s 0 := by
    rw [iteratedDeriv_two_mul hs hs, hs0, hsderiv0]
    ring
  have h3 : iteratedDeriv 2 (fun w : ℂ => q (w ^ 2)) 0 = 2 * deriv q 0 :=
    iteratedDeriv_two_comp_square hq
  have h4 : iteratedDeriv 2 (fun w : ℂ => s w ^ 2) 0 =
      iteratedDeriv 2 (fun w : ℂ => q (w ^ 2)) 0 := by
    refine Filter.EventuallyEq.iteratedDeriv_eq 2 ?_
    filter_upwards [hball.mem_nhds h0ball] with w hw
    exact hsq w hw
  have h5 : 2 * iteratedDeriv 2 s 0 = 2 * deriv q 0 := by
    rw [← h2, ← h3, ← h1]
    exact h4
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h5

/-- A holomorphic function on the unit disc whose second derivative at `0` equals `2 * deriv q 0`
when it agrees near `0` with `w ↦ w * q w`. -/
private lemma iteratedDeriv_two_dslope_mul {f q : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 1))
    (hq0 : q 0 = 1)
    (hfq : f =ᶠ[𝓝 0] fun w => w * q w) :
    iteratedDeriv 2 f 0 = 2 * deriv q 0 := by
  have h1 : iteratedDeriv 2 f 0 = iteratedDeriv 2 (fun w : ℂ => w * q w) 0 :=
    hfq.iteratedDeriv_eq 2
  have h2 : iteratedDeriv 2 (fun w : ℂ => w * q w) 0 = 2 * deriv q 0 := by
    rw [iteratedDeriv_two_mul analyticOnNhd_id hq]
    have hId2 : iteratedDeriv 2 (fun x : ℂ => x) 0 = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
      have hid : deriv (fun x : ℂ => x) = fun _ => 1 := by
        funext x
        exact (hasDerivAt_id x).deriv
      rw [hid, deriv_const]
    have hId1 : deriv (fun x : ℂ => x) 0 = 1 := (hasDerivAt_id 0).deriv
    rw [hId2, hId1, hq0]
    simp
  rw [h1, h2]

/-- The reciprocal of an even holomorphic square root of `z ↦ q (z ^ 2)` has second derivative
`-deriv q 0` at `0`. -/
private lemma iteratedDeriv_two_inv_of_sq_eq_comp_square {q s : ℂ → ℂ}
    (hs : AnalyticOnNhd ℂ s (Metric.ball 0 1))
    (hsz : ∀ z ∈ Metric.ball 0 1, s z ≠ 0)
    (hs0 : s 0 = 1) (hsderiv0 : deriv s 0 = 0)
    (hssecond : iteratedDeriv 2 s 0 = deriv q 0) :
    iteratedDeriv 2 (fun w => (s w)⁻¹) 0 = -deriv q 0 := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  let h : ℂ → ℂ := fun w => (s w)⁻¹
  have hh_analytic : AnalyticOnNhd ℂ h (Metric.ball 0 1) := hs.inv hsz
  have hh_zero : h 0 = 1 := by simp [h, hs0]
  have hconst : (fun w : ℂ => h w * s w) =ᶠ[𝓝 0] fun _ => (1 : ℂ) := by
    filter_upwards [hball.mem_nhds h0ball] with w hw
    exact inv_mul_cancel₀ (hsz w hw)
  have h1 : iteratedDeriv 2 (fun w : ℂ => h w * s w) 0 = 0 := by
    rw [hconst.iteratedDeriv_eq 2, iteratedDeriv_const]
    simp
  have h2 : iteratedDeriv 2 (fun w : ℂ => h w * s w) 0 =
      iteratedDeriv 2 h 0 * s 0 + 2 * deriv h 0 * deriv s 0 +
        h 0 * iteratedDeriv 2 s 0 :=
    iteratedDeriv_two_mul hh_analytic hs
  rw [h2, hs0, hsderiv0, hssecond, hh_zero] at h1
  have hsum : iteratedDeriv 2 h 0 + deriv q 0 = 0 := by simpa using h1
  exact eq_neg_of_add_eq_zero_left hsum

/-- The odd symmetrization `z ↦ z * s z` is injective on the unit disc. -/
private lemma injOn_mul_of_sq_eq {f s : ℂ → ℂ}
    (hinj : Set.InjOn f (Metric.ball 0 1))
    (hF_sq : ∀ z ∈ Metric.ball 0 1, (z * s z) ^ 2 = f (z ^ 2))
    (hF_odd : ∀ z ∈ Metric.ball 0 1, (-z) * s (-z) = -(z * s z))
    (hsz : ∀ z ∈ Metric.ball 0 1, s z ≠ 0) :
    Set.InjOn (fun z => z * s z) (Metric.ball 0 1) := by
  intro z1 hz1 z2 hz2 hEq
  dsimp only at hEq
  have h1 : (z1 * s z1) ^ 2 = (z2 * s z2) ^ 2 := by rw [hEq]
  have h2 : f (z1 ^ 2) = f (z2 ^ 2) := by
    rw [← hF_sq z1 hz1, ← hF_sq z2 hz2, h1]
  have h3 : z1 ^ 2 = z2 ^ 2 := hinj (sq_mem_ball hz1) (sq_mem_ball hz2) h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h | h
  · exact h
  · have hz2eq : z2 = -z1 := by rw [h]; ring
    have hFz : z1 * s z1 = -(z1 * s z1) := by
      calc z1 * s z1 = z2 * s z2 := hEq
        _ = (-z1) * s (-z1) := by rw [hz2eq]
        _ = -(z1 * s z1) := hF_odd z1 hz1
    have hsum : z1 * s z1 + z1 * s z1 = 0 := by
      nth_rw 1 [hFz]
      ring
    have hzero : z1 * s z1 = 0 := by
      have h2' : (2 : ℂ) * (z1 * s z1) = 0 := by
        rw [two_mul]
        exact hsum
      exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
    have hz1zero : z1 = 0 := (mul_eq_zero.mp hzero).resolve_right (hsz z1 hz1)
    rw [hz2eq, hz1zero, neg_zero]

/-- The exterior map `ζ ↦ 1 / (ζ⁻¹ * s (ζ⁻¹))` is holomorphic outside the closed unit disc. -/
private lemma exteriorMap_differentiableOn {s : ℂ → ℂ}
    (hs : DifferentiableOn ℂ s (Metric.ball 0 1))
    (hsz : ∀ z ∈ Metric.ball 0 1, s z ≠ 0) :
    DifferentiableOn ℂ (fun ζ : ℂ => if ζ = 0 then 0 else (ζ⁻¹ * s ζ⁻¹)⁻¹) {z : ℂ | 1 < ‖z‖} := by
  intro ζ hζ
  have hζ' : 1 < ‖ζ‖ := hζ
  have hζne : ζ ≠ 0 := by
    intro h0
    rw [h0] at hζ'
    norm_num at hζ'
  have hwball : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]
    have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζne
    exact (inv_lt_one₀ hpos).2 hζ'
  have hFne : ζ⁻¹ * s ζ⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hζne) (hsz ζ⁻¹ hwball)
  have hFd : DifferentiableAt ℂ (fun z : ℂ => z * s z) ζ⁻¹ :=
    (differentiableAt_id.mul (hs.differentiableAt (isOpen_ball.mem_nhds hwball)))
  have hinv : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) ζ := differentiableAt_inv hζne
  have hcomp : DifferentiableAt ℂ (fun z : ℂ => z⁻¹ * s z⁻¹) ζ := hFd.comp ζ hinv
  have hloc : (fun z : ℂ => (z⁻¹ * s z⁻¹)⁻¹) =ᶠ[𝓝 ζ]
      fun z : ℂ => if z = 0 then 0 else (z⁻¹ * s z⁻¹)⁻¹ := by
    filter_upwards [(isOpen_ne (x := (0 : ℂ))).mem_nhds hζne] with z hz
    simp [hz]
  exact ((hcomp.inv hFne).congr_of_eventuallyEq hloc.symm).differentiableWithinAt

/-- The exterior map `ζ ↦ 1 / (ζ⁻¹ * s (ζ⁻¹))` is injective outside the closed unit disc. -/
private lemma exteriorMap_injOn {s : ℂ → ℂ}
    (hinj : Set.InjOn (fun z => z * s z) (Metric.ball 0 1)) :
    Set.InjOn (fun ζ : ℂ => if ζ = 0 then 0 else (ζ⁻¹ * s ζ⁻¹)⁻¹) {z : ℂ | 1 < ‖z‖} := by
  intro ζ1 hζ1 ζ2 hζ2 hEq
  dsimp only at hEq
  have hζ1' : 1 < ‖ζ1‖ := hζ1
  have hζ2' : 1 < ‖ζ2‖ := hζ2
  have hζ1ne : ζ1 ≠ 0 := by
    intro h0
    rw [h0] at hζ1'
    norm_num at hζ1'
  have hζ2ne : ζ2 ≠ 0 := by
    intro h0
    rw [h0] at hζ2'
    norm_num at hζ2'
  have hw1 : ζ1⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]
    exact (inv_lt_one₀ (norm_pos_iff.mpr hζ1ne)).2 hζ1'
  have hw2 : ζ2⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]
    exact (inv_lt_one₀ (norm_pos_iff.mpr hζ2ne)).2 hζ2'
  have hg1 : (if ζ1 = 0 then 0 else (ζ1⁻¹ * s ζ1⁻¹)⁻¹) = (ζ1⁻¹ * s ζ1⁻¹)⁻¹ := by
    simp [hζ1ne]
  have hg2 : (if ζ2 = 0 then 0 else (ζ2⁻¹ * s ζ2⁻¹)⁻¹) = (ζ2⁻¹ * s ζ2⁻¹)⁻¹ := by
    simp [hζ2ne]
  rw [hg1, hg2] at hEq
  have hF_eq : ζ1⁻¹ * s ζ1⁻¹ = ζ2⁻¹ * s ζ2⁻¹ := inv_injective hEq
  have hwinv : ζ1⁻¹ = ζ2⁻¹ := hinj hw1 hw2 hF_eq
  simpa using congrArg Inv.inv hwinv

/-- The exterior map tends to `0` at infinity after subtracting the identity. -/
private lemma exteriorMap_tendsto_sub {s : ℂ → ℂ}
    (hs : AnalyticOnNhd ℂ s (Metric.ball 0 1)) (hs0 : s 0 = 1)
    (hsz : ∀ z ∈ Metric.ball 0 1, s z ≠ 0) (hsderiv0 : deriv s 0 = 0) :
    Tendsto (fun ζ : ℂ => (if ζ = 0 then 0 else (ζ⁻¹ * s ζ⁻¹)⁻¹) - ζ) (cocompact ℂ) (𝓝 0) := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hs_diff : DifferentiableOn ℂ s (Metric.ball 0 1) := hs.differentiableOn
  have hs_at0 : DifferentiableAt ℂ s 0 := hs_diff.differentiableAt (hball.mem_nhds h0ball)
  let A : ℂ → ℂ := dslope s 0
  have hA_analytic : AnalyticOnNhd ℂ A (Metric.ball 0 1) := hs.dslope 0
  have hA_zero : A 0 = 0 := by simp [A, dslope_same, hsderiv0]
  let H : ℂ → ℂ := fun w => -(A w) * (s w)⁻¹
  have hH_cont : ContinuousAt H 0 := by
    have hA_cont : ContinuousAt (fun w => -(A w)) 0 :=
      (hA_analytic 0 h0ball).differentiableAt.continuousAt.neg
    have hs_inv_cont : ContinuousAt (fun w => (s w)⁻¹) 0 :=
      hs_at0.continuousAt.inv₀ (by rw [hs0]; norm_num)
    exact hA_cont.mul hs_inv_cont
  have hH_zero : H 0 = 0 := by simp [H, hA_zero]
  have hH_tendsto : Tendsto H (𝓝 0) (𝓝 0) := by simpa [hH_zero] using hH_cont.tendsto
  have hw_inv : Tendsto (fun ζ : ℂ => ζ⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hcomp := hH_tendsto.comp hw_inv
  refine hcomp.congr' ?_
  filter_upwards [mem_cocompact.mpr ⟨Metric.closedBall (0 : ℂ) 1, isCompact_closedBall 0 1,
    subset_rfl⟩] with ζ hζ
  have hζ1 : 1 < ‖ζ‖ := by
    have hnot : ζ ∉ Metric.closedBall (0 : ℂ) 1 := hζ
    rw [mem_closedBall, dist_zero_right, not_le] at hnot
    exact hnot
  have hζne : ζ ≠ 0 := by
    intro h0
    rw [h0] at hζ1
    norm_num at hζ1
  have hwball : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]
    exact (inv_lt_one₀ (norm_pos_iff.mpr hζne)).2 hζ1
  have hszw : s ζ⁻¹ ≠ 0 := hsz ζ⁻¹ hwball
  have hwne : ζ⁻¹ ≠ 0 := inv_ne_zero hζne
  have hAval : A ζ⁻¹ = ζ * (s ζ⁻¹ - 1) := by
    dsimp only [A]
    rw [dslope_of_ne s hwne, slope]
    simp [hs0, inv_inv]
  have hHval : H ζ⁻¹ = (ζ⁻¹ * s ζ⁻¹)⁻¹ - ζ := by
    dsimp only [H]
    rw [hAval]
    field_simp [hwne, hszw]
    ring
  have hg : (if ζ = 0 then 0 else (ζ⁻¹ * s ζ⁻¹)⁻¹) = (ζ⁻¹ * s ζ⁻¹)⁻¹ := by
    simp [hζne]
  simp only [Function.comp_apply]
  rw [hg, hHval]

/-- The `(-1)`-st Laurent coefficient of an exterior holomorphic function at radius `2` is the
residue at `0` of `w ↦ g (w⁻¹) / w²`. This is the substitution `w = 1 / ζ` in the circle
integral. -/
private lemma circleLaurentCoeff_two_neg_one_eq_residue {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}) :
    circleLaurentCoeff g 0 2 (-1) =
      TauCeti.Contour.residue (fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹) 0 := by
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹)
      (Metric.closedBall 0 (1 / 2 : ℝ) \ {0}) := by
    intro w hw
    have hwne : w ≠ 0 := hw.2
    have hwnorm : ‖w‖ ≤ 1 / 2 := by
      simpa [mem_closedBall, dist_zero_right] using hw.1
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
    have hwinv : 1 < ‖w⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ hwpos).2 (by linarith)
    have hgat : DifferentiableAt ℂ g w⁻¹ :=
      hg.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hwinv)
    have hinvat : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) w := differentiableAt_inv hwne
    have hcomp : DifferentiableAt ℂ (fun z : ℂ => g z⁻¹) w := hgat.comp w hinvat
    have hsq : DifferentiableAt ℂ (fun z : ℂ => (z ^ 2)⁻¹) w :=
      (differentiableAt_id.pow 2).inv (pow_ne_zero 2 hwne)
    exact (hsq.smul hcomp).differentiableWithinAt
  have hres := TauCeti.Contour.residue_eq_circleIntegral (f := fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹)
    (z₀ := 0) (r := (1 / 2 : ℝ)) (by norm_num) hdiff
  have hbase := TauCeti.Contour.circleIntegral_neg_inv_sq_smul_comp_inv g (1 / 2 : ℝ)
  have hbase' : (∮ w in C(0, (1 / 2 : ℝ)), -(w ^ 2)⁻¹ • g w⁻¹) =
      -∮ z in C(0, 2), g z := by
    simpa [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] using hbase
  have hneg : (∮ w in C(0, (1 / 2 : ℝ)), -(w ^ 2)⁻¹ • g w⁻¹) =
      -∮ w in C(0, (1 / 2 : ℝ)), (w ^ 2)⁻¹ • g w⁻¹ := by
    have hfun : (fun w : ℂ => -(w ^ 2)⁻¹ • g w⁻¹) =
        fun w : ℂ => (-1 : ℂ) • ((w ^ 2)⁻¹ • g w⁻¹) := by
      funext w
      simp only [smul_eq_mul]
      ring
    rw [hfun, circleIntegral.integral_smul]
    simp
  rw [hneg] at hbase'
  have hinv : (∮ w in C(0, (1 / 2 : ℝ)), (w ^ 2)⁻¹ • g w⁻¹) =
      ∮ z in C(0, 2), g z := neg_inj.mp hbase'
  rw [circleLaurentCoeff_def, hres, hinv]
  have hexp : (-(-1 : ℤ) - 1) = 0 := by norm_num
  rw [hexp]
  simp

/-- **Coefficient of the exterior map.** For an even holomorphic square root `s` of
`z ↦ q (z ^ 2)` normalized by `s 0 = 1`, the exterior map `g ζ = 1 / (ζ⁻¹ * s (ζ⁻¹))` has
`(-1)`-st Laurent coefficient `-deriv q 0 / 2` at infinity. -/
private lemma circleLaurentCoeff_exteriorMap_neg_one_eq {q s g : ℂ → ℂ}
    (hs : AnalyticOnNhd ℂ s (Metric.ball 0 1))
    (hsz : ∀ z ∈ Metric.ball 0 1, s z ≠ 0)
    (hg_eq : ∀ ζ : ℂ, ζ ≠ 0 → g ζ = (ζ⁻¹ * s ζ⁻¹)⁻¹)
    (hg_diff : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖})
    (hhsecond : iteratedDeriv 2 (fun w => (s w)⁻¹) 0 = -deriv q 0) :
    circleLaurentCoeff g 0 2 (-1) = -(deriv q 0) / 2 := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  let h : ℂ → ℂ := fun w => (s w)⁻¹
  have hh_analytic : AnalyticOnNhd ℂ h (Metric.ball 0 1) := hs.inv hsz
  have hres_eq : TauCeti.Contour.residue (fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹) 0 =
      TauCeti.Contour.residue (fun w : ℂ => h w / (w - 0) ^ 3) 0 := by
    refine TauCeti.Contour.residue_congr_nhdsNE ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hball.mem_nhds h0ball)] with w hw hwball
    have hwne : w ≠ 0 := hw
    have hszw : s w ≠ 0 := hsz w hwball
    have hgw : g w⁻¹ = (w * s w)⁻¹ := by
      have h := hg_eq w⁻¹ (inv_ne_zero hwne)
      simpa [inv_inv] using h
    calc
      (w ^ 2)⁻¹ • g w⁻¹ = (w ^ 2)⁻¹ * (w * s w)⁻¹ := by rw [hgw, smul_eq_mul]
      _ = h w / (w - 0) ^ 3 := by
        dsimp only [h]
        simp only [sub_zero, mul_inv]
        field_simp [hwne, hszw]
  have hres_h : TauCeti.Contour.residue (fun w : ℂ => h w / (w - 0) ^ 3) 0 =
      iteratedDeriv 2 h 0 / 2 := by
    have h := TauCeti.Contour.residue_div_sub_pow_of_analyticAt (g := h) (z₀ := 0)
      (hh_analytic 0 h0ball) 2
    simpa using h
  rw [circleLaurentCoeff_two_neg_one_eq_residue hg_diff, hres_eq, hres_h]
  dsimp only [h] at hhsecond ⊢
  rw [hhsecond]

/-- **Bieberbach's first coefficient theorem.** -/
theorem bieberbachFirstCoefficient : BieberbachFirstCoefficient := by
  intro f hf hinj hf0 hderiv
  obtain ⟨q, s, hq, hq0, hqmul, _hqne, hs, hs0, hsq, hsne⟩ :=
    exists_squareRoot_dslope hf hinj hf0 hderiv
  have hs_deriv0 : deriv s 0 = 0 := deriv_eq_zero_of_sq_eq_comp_square hq hs hs0 hsq
  have hs_even : ∀ z ∈ Metric.ball (0 : ℂ) 1, s (-z) = s z :=
    even_of_sq_eq_comp_square hs hsq hsne
  have hF_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1, (z * s z) ^ 2 = f (z ^ 2) := by
    intro z hz
    calc
      (z * s z) ^ 2 = z ^ 2 * s z ^ 2 := by ring
      _ = z ^ 2 * q (z ^ 2) := by rw [hsq z hz]
      _ = f (z ^ 2) := hqmul (z ^ 2)
  have hF_odd : ∀ z ∈ Metric.ball (0 : ℂ) 1, (-z) * s (-z) = -(z * s z) := by
    intro z hz
    rw [hs_even z hz]
    ring
  have hF_inj : Set.InjOn (fun z => z * s z) (Metric.ball (0 : ℂ) 1) :=
    injOn_mul_of_sq_eq hinj hF_sq hF_odd hsne
  let g : ℂ → ℂ := fun ζ => if ζ = 0 then 0 else (ζ⁻¹ * s ζ⁻¹)⁻¹
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖} :=
    exteriorMap_differentiableOn hs.differentiableOn hsne
  have hg_inj : Set.InjOn g {z : ℂ | 1 < ‖z‖} := exteriorMap_injOn hF_inj
  have hg_tendsto : Tendsto (fun ζ : ℂ => g ζ - ζ) (cocompact ℂ) (𝓝 0) :=
    exteriorMap_tendsto_sub hs hs0 hsne hs_deriv0
  have hg : IsExteriorUnivalent g 0 := ⟨hg_diff, hg_inj, hg_tendsto⟩
  have hs_second : iteratedDeriv 2 s 0 = deriv q 0 :=
    iteratedDeriv_two_of_sq_eq_comp_square hq hs hs0 hs_deriv0 hsq
  have hf_second : iteratedDeriv 2 f 0 = 2 * deriv q 0 :=
    iteratedDeriv_two_dslope_mul hq hq0 (Filter.Eventually.of_forall fun w => (hqmul w).symm)
  have hh_second : iteratedDeriv 2 (fun w => (s w)⁻¹) 0 = -deriv q 0 :=
    iteratedDeriv_two_inv_of_sq_eq_comp_square hs hsne hs0 hs_deriv0 hs_second
  have hb : circleLaurentCoeff g 0 2 (-1) = -(deriv q 0) / 2 :=
    circleLaurentCoeff_exteriorMap_neg_one_eq hs hsne
      (fun ζ hζ => by simp [g, hζ]) hg_diff hh_second
  have hb_le := IsExteriorUnivalent.norm_circleLaurentCoeff_neg_one_le hg
  have hf_eq : iteratedDeriv 2 f 0 = -4 * circleLaurentCoeff g 0 2 (-1) := by
    rw [hb, hf_second]
    ring
  rw [hf_eq, norm_mul, norm_neg]
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4]
  nlinarith [norm_nonneg (circleLaurentCoeff g 0 2 (-1))]

end TauCeti

end

end
