/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Complex.Conformal.Area.Exterior
import TauCeti.Analysis.Contour.Residue.Exterior
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.AffineDisc
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedDeriv.CompSq
import TauCeti.Analysis.Calculus.Deriv.Second
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Bieberbach's second coefficient bound

This file proves Bieberbach's second coefficient theorem for univalent functions on the unit disc.
If `f : ℂ → ℂ` is holomorphic and injective on `𝔻`, then
`‖iteratedDeriv 2 f 0‖ ≤ 4 * ‖deriv f 0‖`, and on a general disc `ball c R` with `R > 0`,
`R * ‖iteratedDeriv 2 f c‖ ≤ 4 * ‖deriv f c‖`. For normalized `f` on `𝔻` with `f 0 = 0` and
`deriv f 0 = 1` this is `‖iteratedDeriv 2 f 0‖ ≤ 4` (equivalently, the coefficient `a₂` of `z²`
has `‖a₂‖ ≤ 2`). The scale- and translation-invariant form is the coefficient bound behind the
pre-Schwarzian and compact-subdisc growth estimates of
`TauCeti.Analysis.Complex.Conformal.UnivalentGrowth`.

The proof is the classical odd-symmetrization argument. Writing `f = w * q` with `q = dslope f 0`,
the even function `q (z ^ 2)` has a holomorphic square root `s` on `𝔻`, normalized by `s 0 = 1`.
Then `F z = z * s z` is odd and injective on `𝔻`, satisfies `F z ^ 2 = f (z ^ 2)` and `F' 0 = 1`,
so `g ζ = 1 / F (1 / ζ)` is exterior univalent at infinity and the exterior area theorem bounds its
coefficient of `ζ⁻¹` by `1`. A residue computation identifies this coefficient with
`- iteratedDeriv 2 f 0 / 4`, giving the bound. Scaling and translating a general univalent `f`
reduces the scale-invariant form to the normalized one.

## Main declarations

* `DifferentiableOn.norm_iteratedDeriv_two_le_four_of_injOn`: **Bieberbach's second coefficient
  theorem** for holomorphic injective `f` on `𝔻` with `deriv f 0 = 1`: `‖iteratedDeriv 2 f 0‖ ≤ 4`.
* `TauCeti.mul_norm_iteratedDeriv_two_le_four_mul_norm_deriv_of_injOn`: the scale- and
  translation-invariant form `R * ‖iteratedDeriv 2 f c‖ ≤ 4 * ‖deriv f c‖` for every holomorphic
  injective `f` on `ball c R` with `R > 0`; the unit-disc form is the case `c = 0`, `R = 1`.
* `ContinuousOn.comp_neg_eq_of_sq_comp_neg_eq`: evenness of a zero-free continuous function whose
  square is even, used for the odd symmetrization.

The general analytic root and second-order calculus lemmas used here live in their topic files:
`AnalyticOnNhd.exists_pow_eq_ball` in `TauCeti.Analysis.Complex.BranchLogRoot`,
`ContDiffAt.iteratedDeriv_two_of_sq_eq_comp_sq` in
`TauCeti.Analysis.Calculus.IteratedDeriv.CompSq`, and `TauCeti.iteratedDeriv_two_fun_inv` in
`TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz`.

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
  have h3 : z1 ^ 2 = z2 ^ 2 :=
    hinj (mapsTo_pow_ball_zero (n := 2) two_ne_zero (by norm_num) hz1)
      (mapsTo_pow_ball_zero (n := 2) two_ne_zero (by norm_num) hz2) h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h | h
  · exact h
  · have hz2eq : z2 = -z1 := by rw [h]; ring
    have hFz : z1 * s z1 = -(z1 * s z1) := by
      calc z1 * s z1 = z2 * s z2 := hEq
        _ = (-z1) * s (-z1) := by rw [hz2eq]
        _ = -(z1 * s z1) := hF_odd z1 hz1
    have hzero : z1 * s z1 = 0 := self_eq_neg.mp hFz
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
  have hζne : ζ ≠ 0 := ne_zero_of_norm_ne_zero (by linarith)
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
  have hζne : ζ ≠ 0 := ne_zero_of_norm_ne_zero (by linarith)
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

/-- **Evenness of a zero-free continuous function with even square.** Let `s` be continuous on a
preconnected set `S ⊆ ℂ` that is symmetric under negation and contains `0`. If `s z ≠ 0` on `S`
and `s (-z) ^ 2 = s z ^ 2` there, then `s (-z) = s z` on `S`. -/
theorem _root_.ContinuousOn.comp_neg_eq_of_sq_comp_neg_eq {s : ℂ → ℂ} {S : Set ℂ}
    (hs : ContinuousOn s S) (hS : IsPreconnected S) (hneg : ∀ z ∈ S, -z ∈ S)
    (h0 : (0 : ℂ) ∈ S) (hsq : ∀ z ∈ S, s (-z) ^ 2 = s z ^ 2)
    (hsz : ∀ z ∈ S, s z ≠ 0) : ∀ z ∈ S, s (-z) = s z := by
  have hcont_neg : ContinuousOn (fun z : ℂ => s (-z)) S :=
    hs.comp continuous_neg.continuousOn hneg
  have hsq' : EqOn ((fun z : ℂ => s (-z)) ^ 2) (s ^ 2) S := by
    intro z hz
    simpa [Pi.pow_apply] using hsq z hz
  have hEq : EqOn (fun z : ℂ => s (-z)) s S :=
    hS.eq_of_sq_eq (f := fun z : ℂ => s (-z)) (g := s) hcont_neg hs hsq'
      (fun {z} hz => hsz z hz) h0 (by simp)
  intro z hz
  exact hEq hz

/-- The derivative at `0` of a normalized square root of a composed square vanishes. -/
private lemma deriv_eq_zero_of_sq_eq_comp_sq_on_ball {q s : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 1)) (hs : AnalyticOnNhd ℂ s (Metric.ball 0 1))
    (hs0 : s 0 = 1) (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, s z ^ 2 = q (z ^ 2)) :
    deriv s 0 = 0 := by
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  refine ContDiffAt.deriv_eq_zero_of_sq_eq_comp_sq ((hq 0 h0ball).contDiffAt.of_le le_top)
    ((hs 0 h0ball).contDiffAt.of_le le_top) hs0 ?_
  filter_upwards [isOpen_ball.mem_nhds h0ball] with z hz
  simpa [Pi.pow_apply] using hsq z hz

/-- **Coefficient of the exterior map.** Let `s` be analytic and nowhere zero on the unit disc,
let `g` be holomorphic outside the closed unit disc with `g ζ = (ζ⁻¹ * s (ζ⁻¹))⁻¹` for `ζ ≠ 0`,
and suppose `(1 / s)''(0) = -q'(0)`. Then the `(-1)`-st circle Laurent coefficient of `g` at
radius `2` is `-q'(0) / 2`. -/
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
    TauCeti.Contour.circleLaurentCoeff_neg_one_eq_residue (ρ := 1) (R := 2)
      (by norm_num) (by norm_num) hg_diff
  rw [hcoeff, hres_eq, hres_h]
  dsimp only [h] at hhsecond ⊢
  rw [hhsecond]

/-- The second derivative of a normalized factor: if `f = w * q` near `0` and `q` is `C²` at `0`,
then `f'' 0 = 2 q' 0`. -/
private lemma iteratedDeriv_two_eq_two_mul_deriv_of_eq_smul {f q : ℂ → ℂ}
    (hq : ContDiffAt ℂ 2 q 0) (hfq : f =ᶠ[𝓝 (0 : ℂ)] fun w => w • q w) :
    iteratedDeriv 2 f 0 = 2 * deriv q 0 := by
  have h := iteratedDeriv_two_of_eventuallyEq_id_smul (f := f) (q := q) (x := 0) hq hfq
  simpa [smul_eq_mul] using h

/-- The second derivative of the reciprocal of a normalized square root: if `s w ^ 2 = q (w ^ 2)`
near `0`, `s 0 = 1`, and `q`, `s` are `C²` at `0`, then `(1 / s)'' 0 = -q' 0`. -/
private lemma iteratedDeriv_two_inv_eq_neg_deriv_of_sq_eq_comp_sq {q s : ℂ → ℂ}
    (hq : ContDiffAt ℂ 2 q 0) (hs : ContDiffAt ℂ 2 s 0) (hs0 : s 0 = 1)
    (hsq : s ^ 2 =ᶠ[𝓝 0] fun z => q (z ^ 2)) :
    iteratedDeriv 2 (fun w => (s w)⁻¹) 0 = -deriv q 0 := by
  have hderiv : deriv s 0 = 0 := ContDiffAt.deriv_eq_zero_of_sq_eq_comp_sq hq hs hs0 hsq
  have hs_second : iteratedDeriv 2 s 0 = deriv q 0 :=
    ContDiffAt.iteratedDeriv_two_of_sq_eq_comp_sq hq hs hs0 hsq
  have hsx : s 0 ≠ 0 := by rw [hs0]; norm_num
  rw [iteratedDeriv_two_fun_inv hs hsx, hderiv, hs_second, hs0]
  norm_num

/-- The even function `z ↦ q (z ^ 2)` for a normalized zero-free analytic `q` on `𝔻` has an even,
zero-free analytic square root `s` on `𝔻` with `s 0 = 1` and `deriv s 0 = 0`. -/
private lemma exists_even_sq_root {q : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1)
    (hqne : ∀ z ∈ Metric.ball 0 1, q z ≠ 0) :
    ∃ s : ℂ → ℂ, AnalyticOnNhd ℂ s (Metric.ball 0 1) ∧ s 0 = 1 ∧
      (∀ z ∈ Metric.ball 0 1, s z ^ 2 = q (z ^ 2)) ∧
      (∀ z ∈ Metric.ball 0 1, s z ≠ 0) ∧
      (∀ z ∈ Metric.ball 0 1, s (-z) = s z) ∧ deriv s 0 = 0 := by
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  let G : ℂ → ℂ := fun z => q (z ^ 2)
  have hsq_maps : MapsTo (fun z : ℂ => z ^ 2) (Metric.ball 0 1) (Metric.ball 0 1) :=
    mapsTo_pow_ball_zero (n := 2) two_ne_zero (by norm_num)
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 1) :=
    (hq.differentiableOn.comp (differentiableOn_id.pow 2) fun z hz => hsq_maps hz).analyticOnNhd
      isOpen_ball
  have hG_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z ≠ 0 := fun z hz => hqne (z ^ 2) (hsq_maps hz)
  obtain ⟨s, hs, hs0, hsqG, hsne⟩ :=
    hG_an.exists_pow_eq_ball (n := 2) (w₀ := 1) two_ne_zero hG_ne (by simp [G, hq0])
  have hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, s z ^ 2 = q (z ^ 2) := fun z hz => hsqG z hz
  have hs_even : ∀ z ∈ Metric.ball (0 : ℂ) 1, s (-z) = s z := by
    refine hs.continuousOn.comp_neg_eq_of_sq_comp_neg_eq
      (_root_.convex_ball (0 : ℂ) 1).isPreconnected (fun z hz => ?_) h0ball (fun z hz => ?_) hsne
    · simpa [mem_ball_zero_iff, norm_neg] using hz
    · have hzneg : -z ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [mem_ball_zero_iff, norm_neg] using hz
      rw [hsq (-z) hzneg, hsq z hz]
      congr 1
      ring
  exact ⟨s, hs, hs0, hsq, hsne, hs_even, deriv_eq_zero_of_sq_eq_comp_sq_on_ball hq hs hs0 hsq⟩

/-- **The odd-symmetrization transform.** For a normalized univalent holomorphic `f` on the unit
disc, write `f = w * q` with `q = dslope f 0`; the even function `q (z ^ 2)` has an even square
root `s` on `𝔻` with `s 0 = 1`, and `g ζ = (ζ⁻¹ * s (ζ⁻¹))⁻¹` is exterior univalent at infinity.
This lemma assembles that transform and records the derivative identities at `0` used by the
coefficient calculation. -/
private lemma exists_odd_transform {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hderiv : deriv f 0 = 1) :
    ∃ q s g : ℂ → ℂ,
      AnalyticOnNhd ℂ s (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball 0 1, s z ≠ 0) ∧
      IsExteriorUnivalent g 0 ∧
      (∀ ζ : ℂ, ζ ≠ 0 → g ζ = (ζ⁻¹ * s ζ⁻¹)⁻¹) ∧
      iteratedDeriv 2 f 0 = 2 * deriv q 0 ∧
      iteratedDeriv 2 (fun w => (s w)⁻¹) 0 = -deriv q 0 := by
  obtain ⟨q, hq, hq0, hqmul, hqne⟩ := exists_dslope_factor hf hinj hf0 hderiv
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  obtain ⟨s, hs, hs0, hsq, hsne, hs_even, hs_deriv0⟩ := exists_even_sq_root hq hq0 hqne
  -- The odd map `F z = z * s z` is injective on the disc, since `F z ^ 2 = f (z ^ 2)`.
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
  -- The exterior map `g ζ = (ζ⁻¹ * s (ζ⁻¹))⁻¹` is univalent at infinity.
  let g : ℂ → ℂ := fun ζ => (ζ⁻¹ * s ζ⁻¹)⁻¹
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖} :=
    exteriorMap_differentiableOn hs.differentiableOn hsne
  have hg_inj : Set.InjOn g {z : ℂ | 1 < ‖z‖} := exteriorMap_injOn hF_inj
  have hg_tendsto : Tendsto (fun ζ : ℂ => g ζ - ζ) (cocompact ℂ) (𝓝 0) :=
    exteriorMap_tendsto_sub hs hs0 hsne hs_deriv0
  have hg : IsExteriorUnivalent g 0 := ⟨⟨hg_diff, hg_tendsto⟩, hg_inj⟩
  -- Second-derivative identities at `0`: `f'' 0 = 2 q' 0` and `(1 / s)'' 0 = -q' 0`.
  have hsecond_eventually : s ^ 2 =ᶠ[𝓝 (0 : ℂ)] fun z => q (z ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds h0ball] with z hz
    simpa [Pi.pow_apply] using hsq z hz
  have hf_second : iteratedDeriv 2 f 0 = 2 * deriv q 0 := by
    have hfq : f =ᶠ[𝓝 (0 : ℂ)] fun w => w • q w :=
      Filter.Eventually.of_forall fun w => by
        simpa [smul_eq_mul] using (hqmul w).symm
    exact iteratedDeriv_two_eq_two_mul_deriv_of_eq_smul
      ((hq 0 h0ball).contDiffAt.of_le le_top) hfq
  have hh_second : iteratedDeriv 2 (fun w => (s w)⁻¹) 0 = -deriv q 0 :=
    iteratedDeriv_two_inv_eq_neg_deriv_of_sq_eq_comp_sq
      ((hq 0 h0ball).contDiffAt.of_le le_top) ((hs 0 h0ball).contDiffAt.of_le le_top) hs0
      hsecond_eventually
  exact ⟨q, s, g, hs, hsne, hg, fun _ _ => rfl, hf_second, hh_second⟩

/-- **Bieberbach's second coefficient theorem, normalized at `0`.** If `f : 𝔻 → ℂ` is holomorphic
and injective with `f 0 = 0` and `deriv f 0 = 1`, then `‖iteratedDeriv 2 f 0‖ ≤ 4`. -/
private lemma norm_iteratedDeriv_two_le_four_of_injOn_of_apply_eq_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hderiv : deriv f 0 = 1) :
    ‖iteratedDeriv 2 f 0‖ ≤ 4 := by
  obtain ⟨q, s, g, hs, hsne, hg, hg_eq, hf_second, hh_second⟩ :=
    exists_odd_transform hf hinj hf0 hderiv
  -- The `(-1)`-st Laurent coefficient of the exterior map is `-deriv q 0 / 2`.
  have hb : circleLaurentCoeff g 0 2 (-1) = -(deriv q 0) / 2 :=
    circleLaurentCoeff_exteriorMap_neg_one_eq hs hsne hg_eq
      hg.toIsExteriorHolomorphic.differentiableOn hh_second
  have hb_le : ‖circleLaurentCoeff g 0 2 (-1)‖ ≤ 1 :=
    IsExteriorUnivalent.norm_circleLaurentCoeff_neg_one_le_one hg (r := 2) (by norm_num)
  have hf_eq : iteratedDeriv 2 f 0 = -4 * circleLaurentCoeff g 0 2 (-1) := by
    rw [hb, hf_second]
    ring
  rw [hf_eq, norm_mul, norm_neg]
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4]
  nlinarith [norm_nonneg (circleLaurentCoeff g 0 2 (-1))]

/-- Bieberbach's second coefficient bound on the unit disc in scale-invariant form: for a
holomorphic injective `F` on `𝔻`, `‖iteratedDeriv 2 F 0‖ ≤ 4 * ‖deriv F 0‖`. This is the
normalized bound applied to `(deriv F 0)⁻¹ * (F - F 0)`. -/
private lemma norm_iteratedDeriv_two_le_four_mul_norm_deriv_of_injOn_ball {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hinj : Set.InjOn F (Metric.ball 0 1)) :
    ‖iteratedDeriv 2 F 0‖ ≤ 4 * ‖deriv F 0‖ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hF0 : DifferentiableAt ℂ F 0 := hF.differentiableAt (Metric.isOpen_ball.mem_nhds h0)
  have hF_deriv_ne : deriv F 0 ≠ 0 :=
    deriv_ne_zero_of_injOn hF Metric.isOpen_ball hinj h0
  let D : ℂ := deriv F 0
  let G : ℂ → ℂ := fun w => D⁻¹ * (F w - F 0)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    (differentiableOn_const D⁻¹).mul (hF.sub_const (F 0))
  have hG_inj : Set.InjOn G (Metric.ball 0 1) := by
    intro w1 hw1 w2 hw2 hEq
    dsimp only [G] at hEq
    have hsub : F w1 - F 0 = F w2 - F 0 :=
      mul_left_cancel₀ (inv_ne_zero hF_deriv_ne) hEq
    have hFeq : F w1 = F w2 := by
      have h := congrArg (fun x : ℂ => x + F 0) hsub
      simpa using h
    exact hinj hw1 hw2 hFeq
  have hG0 : G 0 = 0 := by simp [G]
  have hG_deriv : deriv G 0 = 1 := by
    have h := (hF0.hasDerivAt.sub_const (F 0)).const_mul D⁻¹
    have h1 : D⁻¹ * deriv F 0 = 1 := inv_mul_cancel₀ hF_deriv_ne
    exact h.deriv.trans h1
  have hb : ‖iteratedDeriv 2 G 0‖ ≤ 4 :=
    norm_iteratedDeriv_two_le_four_of_injOn_of_apply_eq_zero hG_diff hG_inj hG0 hG_deriv
  have hG_second : iteratedDeriv 2 G 0 = D⁻¹ * iteratedDeriv 2 F 0 := by
    have hG_eq : G = fun w : ℂ => (-(D⁻¹ * F 0)) + D⁻¹ * F w := by
      funext w
      dsimp only [G]
      ring
    rw [hG_eq, iteratedDeriv_const_add (f := fun w : ℂ => D⁻¹ * F w) (x := 0) (by norm_num)
      (-(D⁻¹ * F 0))]
    simp
  rw [hG_second, norm_mul, norm_inv] at hb
  have hDpos : 0 < ‖D‖ := norm_pos_iff.mpr hF_deriv_ne
  have hbdiv : ‖iteratedDeriv 2 F 0‖ / ‖D‖ ≤ 4 := by
    simpa [div_eq_inv_mul] using hb
  have h := (div_le_iff₀ hDpos).mp hbdiv
  simpa [D] using h

/-- **Bieberbach's second coefficient theorem, scale- and translation-invariant form.** For every
`R > 0` and every holomorphic injective `f` on `ball c R`,
`R * ‖iteratedDeriv 2 f c‖ ≤ 4 * ‖deriv f c‖`. The unit-disc form is the case `c = 0`, `R = 1`. -/
theorem mul_norm_iteratedDeriv_two_le_four_mul_norm_deriv_of_injOn {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hinj : Set.InjOn f (Metric.ball c R)) :
    R * ‖iteratedDeriv 2 f c‖ ≤ 4 * ‖deriv f c‖ := by
  have hF_diff : DifferentiableOn ℂ (fun w : ℂ => f (c + (R : ℂ) * w)) (Metric.ball 0 1) :=
    hf.comp_affine_ball hR
  have hF_inj : Set.InjOn (fun w : ℂ => f (c + (R : ℂ) * w)) (Metric.ball 0 1) :=
    hinj.comp_affine_ball hR
  have hb := norm_iteratedDeriv_two_le_four_mul_norm_deriv_of_injOn_ball hF_diff hF_inj
  -- The affine derivative formulas for `w ↦ f (c + R * w)` at `0`.
  have hsecond : iteratedDeriv 2 (fun w : ℂ => f (c + (R : ℂ) * w)) 0 =
      (R : ℂ) ^ 2 • iteratedDeriv 2 f c := by
    simpa using congrFun (iteratedDeriv_comp_affine (n := 2) c (R : ℂ) f) 0
  have hfirst : deriv (fun w : ℂ => f (c + (R : ℂ) * w)) 0 = (R : ℂ) • deriv f c := by
    simpa using congrFun (deriv_comp_affine c (R : ℂ) f) 0
  rw [hsecond, hfirst] at hb
  have hb' : R ^ 2 * ‖iteratedDeriv 2 f c‖ ≤ 4 * (R * ‖deriv f c‖) := by
    simpa only [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      using hb
  have hb'' : R * (R * ‖iteratedDeriv 2 f c‖) ≤ R * (4 * ‖deriv f c‖) := by
    calc
      R * (R * ‖iteratedDeriv 2 f c‖) = R ^ 2 * ‖iteratedDeriv 2 f c‖ := by ring
      _ ≤ 4 * (R * ‖deriv f c‖) := hb'
      _ = R * (4 * ‖deriv f c‖) := by ring
  exact le_of_mul_le_mul_left hb'' hR

/-- **Bieberbach's second coefficient theorem.** If `f : 𝔻 → ℂ` is holomorphic and injective with
`deriv f 0 = 1`, then `‖iteratedDeriv 2 f 0‖ ≤ 4`; equivalently, the coefficient `a₂` of `z²` has
`‖a₂‖ ≤ 2`. No normalization `f 0 = 0` is needed: this is the scale-invariant form at `c = 0`,
`R = 1`. -/
theorem _root_.DifferentiableOn.norm_iteratedDeriv_two_le_four_of_injOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hderiv : deriv f 0 = 1) :
    ‖iteratedDeriv 2 f 0‖ ≤ 4 := by
  have h := mul_norm_iteratedDeriv_two_le_four_mul_norm_deriv_of_injOn (c := 0) (R := 1)
    zero_lt_one hf hinj
  simpa [hderiv] using h

end TauCeti

end

end
