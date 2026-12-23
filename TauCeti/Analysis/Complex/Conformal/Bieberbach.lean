/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import TauCeti.Analysis.Complex.Conformal.Area.Exterior
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Curve.Circle.Basic
import TauCeti.Analysis.Complex.Conformal.SquareRoots
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Covering.PowerSubstitution
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedDeriv.CompSquare
import TauCeti.Analysis.Calculus.Deriv.Parity
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Bieberbach's second coefficient bound

This file proves Bieberbach's second coefficient theorem for univalent functions on the unit disc,
in the form needed for the parabolic branch of the uniformization theorem: if `f : ℂ → ℂ` is
holomorphic and injective on `𝔻`, then
`‖iteratedDeriv 2 f 0‖ ≤ 4 * ‖deriv f 0‖`. For normalized `f` with `f 0 = 0` and `deriv f 0 = 1`
this is `‖iteratedDeriv 2 f 0‖ ≤ 4` (equivalently, the coefficient `a₂` of `z²` has `‖a₂‖ ≤ 2`).

The proof is the classical odd-symmetrization argument. Writing `f = w * q` with `q = dslope f 0`,
the even function `q (z ^ 2)` has a holomorphic square root `s` on `𝔻`, normalized by `s 0 = 1`.
Then `F z = z * s z` is odd and injective on `𝔻`, satisfies `F z ^ 2 = f (z ^ 2)` and `F' 0 = 1`,
so `g ζ = 1 / F (1 / ζ)` is exterior univalent at infinity and the exterior area theorem bounds its
coefficient of `ζ⁻¹` by `1`. A residue computation identifies this coefficient with
`- iteratedDeriv 2 f 0 / 4`, giving the bound. Scaling and translating a general univalent `f`
reduces the scale-invariant form to the normalized one.

## Main declarations

* `TauCeti.bieberbachSecondCoefficient`: for holomorphic injective `f` on `𝔻` with `f 0 = 0` and
  `deriv f 0 = 1`, `‖iteratedDeriv 2 f 0‖ ≤ 4`.
* `TauCeti.norm_iteratedDeriv_two_le_four_mul_norm_deriv`: the scale- and translation-invariant
  form `‖iteratedDeriv 2 f 0‖ ≤ 4 * ‖deriv f 0‖` for every holomorphic injective `f` on `𝔻`.

## References

* L. Bieberbach, *Über die Koeffizienten derjenigen Potenzreihen, welche eine schlichte Abbildung
  des Einheitskreises vermitteln*, Sitzungsberichte der Preußischen Akademie der Wissenschaften
  (1916), 940–955.
* P. L. Duren, *Univalent Functions*, Grundlehren der mathematischen Wissenschaften 259, Springer,
  1983, §2.2 (Theorem 2.2 and the square-root transform).
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Real Topology

namespace TauCeti

/-- The open unit disc is closed under squaring. -/
private lemma sq_mapsTo_ball_zero :
    MapsTo (fun z : ℂ => z ^ 2) (Metric.ball 0 1) (Metric.ball 0 1) :=
  mapsTo_pow_ball_zero two_ne_zero (by norm_num : (1 : ℝ) ^ 2 ≤ 1)

/-- If `1 < ‖ζ‖`, then `ζ ≠ 0`. -/
private lemma ne_zero_of_one_lt_norm {ζ : ℂ} (hζ : 1 < ‖ζ‖) : ζ ≠ 0 := by
  intro h0
  rw [h0] at hζ
  norm_num at hζ

/-- If `1 < ‖ζ‖`, then `ζ⁻¹` lies in the open unit disc. -/
private lemma inv_mem_ball_of_one_lt_norm {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_inv]
  exact inv_lt_one_of_one_lt₀ hζ

/-- Factoring `f w = w * q w` with `q = dslope f 0`: the quotient `q` is holomorphic on the unit
disc, satisfies `q 0 = 1`, and never vanishes. -/
private lemma exists_dslope_factor {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hderiv : deriv f 0 = 1) :
    ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q (Metric.ball 0 1) ∧ q 0 = 1 ∧
      (∀ w : ℂ, w * q w = f w) ∧ (∀ w ∈ Metric.ball 0 1, q w ≠ 0) := by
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
  exact ⟨q, hq_analytic, hq_zero, hq_mul, hq_ne⟩

/-- A holomorphic nowhere-zero function `q` on the simply connected unit disc with `q 0 = 1` has
a holomorphic square root `s` of `z ↦ q (z ^ 2)` normalized by `s 0 = 1`. -/
private lemma exists_squareRoot_of_dslope {q : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1)
    (hqne : ∀ w ∈ Metric.ball 0 1, q w ≠ 0) :
    ∃ s : ℂ → ℂ, AnalyticOnNhd ℂ s (Metric.ball 0 1) ∧ s 0 = 1 ∧
      (∀ z ∈ Metric.ball 0 1, s z ^ 2 = q (z ^ 2)) ∧
      (∀ z ∈ Metric.ball 0 1, s z ≠ 0) := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hq.differentiableOn
  -- The composite `G z = q (z ^ 2)` is holomorphic and omits `0` on the disc.
  let G : ℂ → ℂ := fun z => q (z ^ 2)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    hq_diff.comp (differentiableOn_id.pow 2) fun z hz => sq_mapsTo_ball_zero hz
  have hG_ne : (0 : ℂ) ∉ G '' Metric.ball 0 1 := by
    rintro ⟨z, hz, hGz⟩
    exact hqne (z ^ 2) (sq_mapsTo_ball_zero hz) hGz
  have hSC : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    _root_.Convex.isSimplyConnected (_root_.convex_ball (0 : ℂ) 1)
      (nonempty_ball.2 zero_lt_one)
  obtain ⟨s, hs_diff, hs_sq⟩ :=
    (IsSimplyConnected.hasHolomorphicSquareRoots hSC hball).exists_differentiableOn_sq_eq
      hG_diff hG_ne
  -- Normalize the square root so that `s 0 = 1`.
  have hs0_sq : s 0 ^ 2 = 1 := by
    have h := hs_sq h0ball
    simpa [G, hq0] using h
  have hs0_ne : s 0 ≠ 0 := by
    intro h
    rw [h] at hs0_sq
    norm_num at hs0_sq
  let s' : ℂ → ℂ := fun z => (s 0)⁻¹ * s z
  have hs'_diff : DifferentiableOn ℂ s' (Metric.ball 0 1) :=
    (differentiableOn_const (s 0)⁻¹).mul hs_diff
  have hs'_zero : s' 0 = 1 := by simp [s', hs0_ne]
  have hs'_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1, s' z ^ 2 = q (z ^ 2) := by
    intro z hz
    have h1 : s z ^ 2 = q (z ^ 2) := hs_sq hz
    have h2 : (s 0)⁻¹ ^ 2 = 1 := by rw [inv_pow, hs0_sq, inv_one]
    calc
      s' z ^ 2 = (s 0)⁻¹ ^ 2 * s z ^ 2 := by simp [s', mul_pow]
      _ = 1 * q (z ^ 2) := by rw [h2, h1]
      _ = q (z ^ 2) := one_mul _
  have hs'_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, s' z ≠ 0 := by
    intro z hz hz0
    have h := hs'_sq z hz
    rw [hz0, zero_pow two_ne_zero] at h
    exact hqne (z ^ 2) (sq_mapsTo_ball_zero hz) h.symm
  exact ⟨s', hs'_diff.analyticOnNhd hball, hs'_zero, hs'_sq, hs'_ne⟩

/-- A holomorphic square root `s` of `z ↦ q (z ^ 2)` with `s 0 = 1` is even, by connectedness of
the disc and uniqueness of the square root with a prescribed value at `0`. -/
private lemma even_of_sq_eq_comp_square {q s : ℂ → ℂ}
    (hs : AnalyticOnNhd ℂ s (Metric.ball 0 1))
    (hsq : ∀ z ∈ Metric.ball 0 1, s z ^ 2 = q (z ^ 2))
    (hsz : ∀ z ∈ Metric.ball 0 1, s z ≠ 0) :
    ∀ z ∈ Metric.ball 0 1, s (-z) = s z := by
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hneg : MapsTo (fun z : ℂ => -z) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    simpa [mem_ball_zero_iff, norm_neg] using hz
  have hcont : ContinuousOn s (Metric.ball 0 1) := hs.continuousOn
  have hcont_neg : ContinuousOn (fun z : ℂ => s (-z)) (Metric.ball 0 1) :=
    hs.continuousOn.comp continuous_neg.continuousOn hneg
  have hsq : EqOn ((fun z : ℂ => s (-z)) ^ 2) (s ^ 2) (Metric.ball 0 1) := by
    intro z hz
    have hzneg : -z ∈ Metric.ball (0 : ℂ) 1 := hneg hz
    simp only [Pi.pow_apply]
    rw [hsq (-z) hzneg, hsq z hz]
    congr 1
    ring
  have hEq : EqOn (fun z : ℂ => s (-z)) s (Metric.ball 0 1) :=
    (_root_.convex_ball (0 : ℂ) 1).isPreconnected.eq_of_sq_eq (f := fun z : ℂ => s (-z))
      (g := s) hcont_neg hcont hsq (fun {z} hz => hsz z hz) h0ball (by simp)
  intro z hz
  exact hEq hz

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
    rw [iteratedDeriv_two_fun_mul ((hs 0 h0ball).contDiffAt.of_le le_top)
      ((hs 0 h0ball).contDiffAt.of_le le_top), hs0, hsderiv0]
    ring
  have h3 : iteratedDeriv 2 (fun w : ℂ => q (w ^ 2)) 0 = 2 * deriv q 0 :=
    iteratedDeriv_two_comp_square ((hq 0 h0ball).contDiffAt.of_le le_top)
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
    (hfq : f =ᶠ[𝓝 0] fun w => w * q w) :
    iteratedDeriv 2 f 0 = 2 * deriv q 0 := by
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have h1 : iteratedDeriv 2 f 0 = iteratedDeriv 2 (fun w : ℂ => w * q w) 0 :=
    hfq.iteratedDeriv_eq 2
  have h2 : iteratedDeriv 2 (fun w : ℂ => w * q w) 0 = 2 * deriv q 0 := by
    have h := iteratedDeriv_succ_id_smul (𝕜 := ℂ) (n := 1) (h := q) (x := 0)
      ((hq 0 h0ball).contDiffAt.of_le le_top)
    simpa [smul_eq_mul] using h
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
      iteratedDeriv 2 h 0 * s 0 + 2 * (deriv h 0 * deriv s 0) +
        h 0 * iteratedDeriv 2 s 0 :=
    iteratedDeriv_two_fun_mul ((hh_analytic 0 h0ball).contDiffAt.of_le le_top)
      ((hs 0 h0ball).contDiffAt.of_le le_top)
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
  have h3 : z1 ^ 2 = z2 ^ 2 := hinj (sq_mapsTo_ball_zero hz1) (sq_mapsTo_ball_zero hz2) h2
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

/-- The exterior map `ζ ↦ (ζ⁻¹ * s (ζ⁻¹))⁻¹` is holomorphic outside the closed unit disc.
Totalized inversion makes the formula meaningful at `0` without a case split. -/
private lemma exteriorMap_differentiableOn {s : ℂ → ℂ}
    (hs : DifferentiableOn ℂ s (Metric.ball 0 1))
    (hsz : ∀ z ∈ Metric.ball 0 1, s z ≠ 0) :
    DifferentiableOn ℂ (fun ζ : ℂ => (ζ⁻¹ * s ζ⁻¹)⁻¹) {z : ℂ | 1 < ‖z‖} := by
  intro ζ hζ
  have hζ' : 1 < ‖ζ‖ := by simpa using hζ
  have hζne : ζ ≠ 0 := ne_zero_of_one_lt_norm hζ'
  have hwball : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := inv_mem_ball_of_one_lt_norm hζ'
  have hFne : ζ⁻¹ * s ζ⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hζne) (hsz ζ⁻¹ hwball)
  have hFd : DifferentiableAt ℂ (fun z : ℂ => z * s z) ζ⁻¹ :=
    (differentiableAt_id.mul (hs.differentiableAt (isOpen_ball.mem_nhds hwball)))
  have hinv : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) ζ := differentiableAt_inv hζne
  have hcomp : DifferentiableAt ℂ (fun z : ℂ => z⁻¹ * s z⁻¹) ζ := hFd.comp ζ hinv
  exact (hcomp.inv hFne).differentiableWithinAt

/-- The exterior map `ζ ↦ (ζ⁻¹ * s (ζ⁻¹))⁻¹` is injective outside the closed unit disc. -/
private lemma exteriorMap_injOn {s : ℂ → ℂ}
    (hinj : Set.InjOn (fun z => z * s z) (Metric.ball 0 1)) :
    Set.InjOn (fun ζ : ℂ => (ζ⁻¹ * s ζ⁻¹)⁻¹) {z : ℂ | 1 < ‖z‖} := by
  have hmaps : MapsTo (fun ζ : ℂ => ζ⁻¹) {z : ℂ | 1 < ‖z‖} (Metric.ball 0 1) := by
    intro ζ hζ
    exact inv_mem_ball_of_one_lt_norm (by simpa using hζ)
  exact inv_injective.comp_injOn (hinj.comp inv_injective.injOn hmaps)

/-- The exterior map tends to `0` at infinity after subtracting the identity. -/
private lemma exteriorMap_tendsto_sub {s : ℂ → ℂ}
    (hs : AnalyticOnNhd ℂ s (Metric.ball 0 1)) (hs0 : s 0 = 1)
    (hsz : ∀ z ∈ Metric.ball 0 1, s z ≠ 0) (hsderiv0 : deriv s 0 = 0) :
    Tendsto (fun ζ : ℂ => (ζ⁻¹ * s ζ⁻¹)⁻¹ - ζ) (cocompact ℂ) (𝓝 0) := by
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hs_at0 : DifferentiableAt ℂ s 0 := (hs 0 h0ball).differentiableAt
  -- Near `0`, `(w * s w)⁻¹ - w⁻¹ = -(dslope s 0 w) / s w`, which tends to `0`.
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
  refine (hH_tendsto.comp hw_inv).congr' ?_
  filter_upwards [mem_cocompact.mpr ⟨Metric.closedBall (0 : ℂ) 1, isCompact_closedBall 0 1,
    subset_rfl⟩] with ζ hζ
  have hζ1 : 1 < ‖ζ‖ := by
    rw [Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hζ
    exact hζ
  have hζne : ζ ≠ 0 := ne_zero_of_one_lt_norm hζ1
  have hwball : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := inv_mem_ball_of_one_lt_norm hζ1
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
  simp only [Function.comp_apply]
  rw [hHval]

/-- **Coefficient of the exterior map.** For an even holomorphic square root `s` of
`z ↦ q (z ^ 2)` normalized by `s 0 = 1`, the exterior map `g ζ = (ζ⁻¹ * s (ζ⁻¹))⁻¹` has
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
  have hcoeff : circleLaurentCoeff g 0 2 (-1) =
      TauCeti.Contour.residue (fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹) 0 :=
    TauCeti.Contour.circleLaurentCoeff_neg_one_eq_residue (R := 2) (by norm_num) hg_diff
  rw [hcoeff, hres_eq, hres_h]
  dsimp only [h] at hhsecond ⊢
  rw [hhsecond]

/-- **Bieberbach's second coefficient theorem.** If `f : 𝔻 → ℂ` is holomorphic and injective with
`f 0 = 0` and `deriv f 0 = 1`, then `‖iteratedDeriv 2 f 0‖ ≤ 4`; equivalently, the coefficient
`a₂` of `z²` has `‖a₂‖ ≤ 2`. -/
theorem bieberbachSecondCoefficient {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hderiv : deriv f 0 = 1) :
    ‖iteratedDeriv 2 f 0‖ ≤ 4 := by
  obtain ⟨q, hq, hq0, hqmul, hqne⟩ := exists_dslope_factor hf hinj hf0 hderiv
  obtain ⟨s, hs, hs0, hsq, hsne⟩ := exists_squareRoot_of_dslope hq hq0 hqne
  have hs_even : ∀ z ∈ Metric.ball (0 : ℂ) 1, s (-z) = s z :=
    even_of_sq_eq_comp_square hs hsq hsne
  have hs_deriv0 : deriv s 0 = 0 := by
    have hnear : ∀ᶠ y in 𝓝 (0 : ℂ), s (-y) = s y := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with y hy
      exact hs_even y hy
    have hneg := TauCeti.deriv_neg_eq_neg_of_eventually_even (f := s) hnear
    rw [neg_zero] at hneg
    exact self_eq_neg.mp hneg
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
  let g : ℂ → ℂ := fun ζ => (ζ⁻¹ * s ζ⁻¹)⁻¹
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖} :=
    exteriorMap_differentiableOn hs.differentiableOn hsne
  have hg_inj : Set.InjOn g {z : ℂ | 1 < ‖z‖} := exteriorMap_injOn hF_inj
  have hg_tendsto : Tendsto (fun ζ : ℂ => g ζ - ζ) (cocompact ℂ) (𝓝 0) :=
    exteriorMap_tendsto_sub hs hs0 hsne hs_deriv0
  have hg : IsExteriorUnivalent g 0 := ⟨⟨hg_diff, hg_tendsto⟩, hg_inj⟩
  have hs_second : iteratedDeriv 2 s 0 = deriv q 0 :=
    iteratedDeriv_two_of_sq_eq_comp_square hq hs hs0 hs_deriv0 hsq
  have hf_second : iteratedDeriv 2 f 0 = 2 * deriv q 0 :=
    iteratedDeriv_two_dslope_mul hq (Filter.Eventually.of_forall fun w => (hqmul w).symm)
  have hh_second : iteratedDeriv 2 (fun w => (s w)⁻¹) 0 = -deriv q 0 :=
    iteratedDeriv_two_inv_of_sq_eq_comp_square hs hsne hs0 hs_deriv0 hs_second
  have hb : circleLaurentCoeff g 0 2 (-1) = -(deriv q 0) / 2 :=
    circleLaurentCoeff_exteriorMap_neg_one_eq hs hsne
      (fun _ _ => rfl) hg_diff hh_second
  have hb_le : ‖circleLaurentCoeff g 0 2 (-1)‖ ≤ 1 :=
    IsExteriorUnivalent.norm_circleLaurentCoeff_neg_one_le hg (r := 2) (by norm_num)
  have hf_eq : iteratedDeriv 2 f 0 = -4 * circleLaurentCoeff g 0 2 (-1) := by
    rw [hb, hf_second]
    ring
  rw [hf_eq, norm_mul, norm_neg]
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4]
  nlinarith [norm_nonneg (circleLaurentCoeff g 0 2 (-1))]

/-- **Bieberbach's second coefficient theorem, scale- and translation-invariant form.** For every
holomorphic injective `f` on the unit disc, `‖iteratedDeriv 2 f 0‖ ≤ 4 * ‖deriv f 0‖`. -/
theorem norm_iteratedDeriv_two_le_four_mul_norm_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1)) :
    ‖iteratedDeriv 2 f 0‖ ≤ 4 * ‖deriv f 0‖ := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hf0_ne : deriv f 0 ≠ 0 := deriv_ne_zero_of_injOn hf hball hinj h0ball
  -- Normalize `f` by subtracting `f 0` and rescaling by `deriv f 0`.
  let c : ℂ := (deriv f 0)⁻¹
  let F : ℂ → ℂ := fun w => c * (f w - f 0)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (differentiableOn_const c).mul (hf.sub_const (f 0))
  have hF_inj : Set.InjOn F (Metric.ball 0 1) := by
    intro w1 hw1 w2 hw2 hEq
    dsimp only [F] at hEq
    have h1 : f w1 - f 0 = f w2 - f 0 := mul_left_cancel₀ (inv_ne_zero hf0_ne) hEq
    have h2 : f w1 = f w2 := by
      have := congrArg (fun x => x + f 0) h1
      simpa using this
    exact hinj hw1 hw2 h2
  have hF0 : F 0 = 0 := by simp [F]
  have hF_deriv0 : deriv F 0 = 1 := by
    have hfd : DifferentiableAt ℂ f 0 := hf.differentiableAt (hball.mem_nhds h0ball)
    have hsub : HasDerivAt (fun w => f w - f 0) (deriv f 0) 0 :=
      hfd.hasDerivAt.sub_const (f 0)
    have hmul := hsub.const_mul c
    have hval : c * deriv f 0 = 1 := inv_mul_cancel₀ hf0_ne
    have hmul' : HasDerivAt F (c * deriv f 0) 0 := by
      simpa [F] using hmul
    exact hmul'.deriv.trans hval
  have hbound : ‖iteratedDeriv 2 F 0‖ ≤ 4 :=
    bieberbachSecondCoefficient hF_diff hF_inj hF0 hF_deriv0
  -- Compute the second derivative of the normalized function.
  have hF_second : iteratedDeriv 2 F 0 = c * iteratedDeriv 2 f 0 := by
    have hF_eq : F = fun w => (-(c * f 0)) + c * f w := by
      funext w
      dsimp only [F]
      ring
    rw [hF_eq, iteratedDeriv_const_add (f := fun w => c * f w) (x := 0) (by norm_num) (-(c * f 0))]
    simp
  have hb : ‖c * iteratedDeriv 2 f 0‖ ≤ 4 := by
    simpa [hF_second] using hbound
  rw [norm_mul, norm_inv] at hb
  have hpos : 0 < ‖deriv f 0‖ := norm_pos_iff.mpr hf0_ne
  calc
    ‖iteratedDeriv 2 f 0‖ =
        (‖deriv f 0‖⁻¹ * ‖iteratedDeriv 2 f 0‖) * ‖deriv f 0‖ := by
      rw [mul_comm (‖deriv f 0‖⁻¹) (‖iteratedDeriv 2 f 0‖), mul_assoc,
        inv_mul_cancel₀ hpos.ne', mul_one]
    _ ≤ 4 * ‖deriv f 0‖ := mul_le_mul_of_nonneg_right hb hpos.le

end TauCeti

end

end
