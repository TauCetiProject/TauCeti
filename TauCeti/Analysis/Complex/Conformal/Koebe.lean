/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
public import TauCeti.Analysis.Complex.Conformal.ExtremalFamily
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# The Koebe square-root step

The Riemann mapping theorem is proved by maximizing `‖deriv f z₀‖` over the holomorphic injections
of a domain into the unit disc that fix a base point. Compactness (`ExtremalFamily.lean`) produces a
maximizer; this file supplies the other half: a maximizer cannot omit a value of the disc.

The engine is a statement about the disc alone: **a proper open subset of the unit disc containing
the origin and having holomorphic square roots admits a holomorphic injection back into the disc
that fixes the origin and has derivative of norm exceeding `1` there** — no proper subdomain is
extremal. Simple connectivity enters this step only through the square roots
(`IsSimplyConnected.hasHolomorphicSquareRoots`), and it enters the Riemann mapping theorem only
through them and through connectedness.

## The construction

Write `μ c` for the Möbius factor `z ↦ (z - c) / (1 - conj c * z)`, which is
`TauCeti.blaschkeFactor c` for `‖c‖ < 1`. For `‖b‖ < 1` the *Koebe map*
`TauCeti.koebeMap b := μ (b ^ 2) ∘ (· ^ 2) ∘ μ (-b)` is an automorphism followed by squaring
followed by an automorphism; it fixes the origin and is branched over `-b ^ 2`.

A holomorphic map `f` into the disc that omits `-b ^ 2` lifts through `koebeMap b` wherever square
roots exist: `μ (-b ^ 2) ∘ f` does not vanish, so it has a holomorphic square root `h`, and
`μ b ∘ h` is a lift (`TauCeti.exists_lift_koebeMap`). For a proper subdomain `U` of the disc,
choose `b` with `-b ^ 2 ∈ ball 0 1 \ U`; the improved map `f` is the lift of the identity of `U`
fixing the origin.

## Why the derivative grows

The Koebe map is a left inverse of the improved map `f` on `U`; in particular `f` is injective
there. Its derivative at the origin has norm `2 * ‖b‖ / (1 + ‖b‖ ^ 2) < 1`
(`TauCeti.norm_deriv_koebeMap_zero`), so differentiating `koebeMap b ∘ f = id` at `0` forces
`1 < ‖deriv f 0‖`.

## Main declarations

* `TauCeti.koebeMap` — the Koebe map, a holomorphic self-map of the disc branched over `-b ^ 2`.
* `TauCeti.koebeMap_eq_comp` — the Koebe map in terms of `TauCeti.blaschkeFactor`.
* `TauCeti.koebeMap_eq_neg_sq_iff` — the fibre over the branch value is the single point `-b`.
* `TauCeti.norm_deriv_koebeMap_zero` — the norm of its derivative at the origin.
* `TauCeti.exists_lift_koebeMap` — holomorphic lifting through the Koebe map.
* `TauCeti.exists_isPointedDiscInjectionOn_one_lt_norm_deriv` — a proper subdomain of the disc with
  holomorphic square roots expands.
* `TauCeti.surjOn_ball_of_isMaxOn` — an extremal pointed disc injection is surjective onto the disc.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 6 §1.2.
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. VII §4.
-/

public section

namespace TauCeti

open Complex Set Metric Topology

/-- **The Koebe map** with parameter `b`: the disc automorphism taking `0` to `b`, followed by
squaring, followed by the disc automorphism taking `b ^ 2` to `0`. For `‖b‖ < 1` it is a holomorphic
self-map of the unit disc fixing the origin, with a square-root branch point over `-b ^ 2`. For
`1 ≤ ‖b‖` the outer factor, and so the map, is the constant `-b ^ 2`. -/
noncomputable def koebeMap (b w : ℂ) : ℂ := blaschkeFactor (b ^ 2) (blaschkeFactor (-b) w ^ 2)

/-- The Koebe map as an explicit rational expression. -/
theorem koebeMap_apply {b : ℂ} (hb : ‖b‖ < 1) (w : ℂ) :
    koebeMap b w = (((w + b) / (1 + (starRingEnd ℂ) b * w)) ^ 2 - b ^ 2) /
      (1 - (starRingEnd ℂ) b ^ 2 * ((w + b) / (1 + (starRingEnd ℂ) b * w)) ^ 2) := by
  rw [koebeMap, blaschkeFactor_of_norm_lt_one (norm_pow_lt_one hb two_ne_zero),
    blaschkeFactor_of_norm_lt_one (by rwa [norm_neg])]
  simp

/-- The Koebe map fixes the origin. -/
@[simp]
theorem koebeMap_zero {b : ℂ} (hb : ‖b‖ < 1) : koebeMap b 0 = 0 := by
  simp [koebeMap_apply hb]

/-- The Koebe map is the composition of a Blaschke factor, squaring and another Blaschke factor. -/
theorem koebeMap_eq_comp (b : ℂ) :
    koebeMap b = blaschkeFactor (b ^ 2) ∘ fun w => blaschkeFactor (-b) w ^ 2 := by
  ext w
  rw [koebeMap, Function.comp_apply]

/-- The inner factor `w ↦ blaschkeFactor (-b) w ^ 2` of the Koebe map has norm less than `1` on the
unit disc. -/
private theorem norm_blaschkeFactor_neg_sq_lt_one {b w : ℂ} (hb : ‖b‖ < 1)
    (hw : w ∈ ball (0 : ℂ) 1) : ‖blaschkeFactor (-b) w ^ 2‖ < 1 :=
  norm_pow_lt_one (norm_blaschkeFactor_lt_one (by rwa [norm_neg]) (mem_ball_zero_iff.mp hw))
    two_ne_zero

/-- The Koebe map takes the unit disc into itself. -/
theorem mapsTo_koebeMap {b : ℂ} (hb : ‖b‖ < 1) :
    MapsTo (koebeMap b) (ball 0 1) (ball 0 1) := fun _ hw =>
  mem_ball_zero_iff.mpr <| norm_blaschkeFactor_lt_one (norm_pow_lt_one hb two_ne_zero)
    (norm_blaschkeFactor_neg_sq_lt_one hb hw)

/-- The Koebe map is holomorphic on the unit disc. -/
theorem differentiableOn_koebeMap (b : ℂ) : DifferentiableOn ℂ (koebeMap b) (ball 0 1) := by
  rcases lt_or_ge ‖b‖ 1 with hb | hb
  swap
  · refine (differentiableOn_const (-b ^ 2)).congr fun w _ => ?_
    rw [koebeMap, blaschkeFactor_of_one_le_norm (by rw [norm_pow]; exact one_le_pow₀ hb)]
  rw [koebeMap_eq_comp]
  exact (analyticOnNhd_blaschkeFactor _).differentiableOn.comp
    (((analyticOnNhd_blaschkeFactor _).differentiableOn.mono ball_subset_closedBall).fun_pow 2)
    fun _ hw => mem_closedBall_zero_iff.mpr (norm_blaschkeFactor_neg_sq_lt_one hb hw).le

/-- The Koebe map takes its branch point `-b` to its branch value `-b ^ 2`. -/
@[simp]
theorem koebeMap_neg_self (b : ℂ) : koebeMap b (-b) = -b ^ 2 := by
  rcases lt_or_ge ‖b‖ 1 with hb | hb
  · simp [koebeMap_apply hb]
  · rw [koebeMap, blaschkeFactor_of_one_le_norm (by rw [norm_pow]; exact one_le_pow₀ hb)]

/-- The branch point `-b` is the only point of the unit disc over the branch value `-b ^ 2` of the
Koebe map. -/
theorem koebeMap_eq_neg_sq_iff {b w : ℂ} (hb : ‖b‖ < 1) (hw : w ∈ ball (0 : ℂ) 1) :
    koebeMap b w = -b ^ 2 ↔ w = -b := by
  refine ⟨fun h => ?_, fun h => h ▸ koebeMap_neg_self b⟩
  have hb2 : ‖b ^ 2‖ < 1 := norm_pow_lt_one hb two_ne_zero
  -- Undo the outer disc automorphism: the inner square vanishes.
  have hsq : blaschkeFactor (-b) w ^ 2 = 0 := by
    rw [← blaschkeFactor_neg_apply_blaschkeFactor hb2 (norm_blaschkeFactor_neg_sq_lt_one hb hw).le,
      ← koebeMap, h, blaschkeFactor_eq_zero_iff (by rw [norm_neg]; exact hb2.le)]
    exact ⟨by rwa [norm_neg], rfl⟩
  exact ((blaschkeFactor_eq_zero_iff (mem_ball_zero_iff.mp hw).le).mp
    ((pow_eq_zero_iff two_ne_zero).mp hsq)).2

/-- The derivative of the Koebe map at the origin is `2 * b / (1 + ‖b‖ ^ 2)`. -/
theorem hasDerivAt_koebeMap_zero {b : ℂ} (hb : ‖b‖ < 1) :
    HasDerivAt (koebeMap b) (2 * b / (1 + (‖b‖ : ℂ) ^ 2)) 0 := by
  have hnb : ‖-b‖ < 1 := by rwa [norm_neg]
  have hconj := conj_mul' b
  have hsq : (starRingEnd ℂ) (b ^ 2) * b ^ 2 = (‖b‖ : ℂ) ^ 4 := by
    rw [map_pow, ← mul_pow, hconj]
    ring
  have h₁ : (1 - (‖b‖ : ℂ) ^ 2) ≠ 0 := by
    norm_cast
    exact (sub_pos.mpr (pow_lt_one₀ (norm_nonneg b) hb two_ne_zero)).ne'
  have h₂ : (1 + (‖b‖ : ℂ) ^ 2) ≠ 0 := by
    norm_cast
    positivity
  have h₃ : 1 - (‖b‖ : ℂ) ^ 4 = (1 - (‖b‖ : ℂ) ^ 2) * (1 + (‖b‖ : ℂ) ^ 2) := by ring
  have h₀ : blaschkeFactor (-b) 0 = b := by simp [blaschkeFactor_of_norm_lt_one hnb]
  have hin : HasDerivAt (blaschkeFactor (-b)) (1 - (‖b‖ : ℂ) ^ 2) 0 := by
    rw [funext (blaschkeFactor_of_norm_lt_one hnb)]
    simpa [hconj] using hasDerivAt_unitDiscMoebiusFormula (-b) 0 (by simp)
  have hout : HasDerivAt (blaschkeFactor (b ^ 2))
      ((1 - (‖b‖ : ℂ) ^ 4) / (1 - (‖b‖ : ℂ) ^ 4) ^ 2) (blaschkeFactor (-b) 0 ^ 2) := by
    rw [h₀, ← hsq, funext (blaschkeFactor_of_norm_lt_one (norm_pow_lt_one hb two_ne_zero))]
    exact hasDerivAt_unitDiscMoebiusFormula _ _ (by rw [hsq, h₃]; exact mul_ne_zero h₁ h₂)
  rw [koebeMap_eq_comp]
  refine (hout.comp 0 (hin.fun_pow 2)).congr_deriv ?_
  rw [h₀, h₃]
  field_simp
  ring

/-- The derivative of the Koebe map at the origin has norm `2 * ‖b‖ / (1 + ‖b‖ ^ 2)`. -/
theorem norm_deriv_koebeMap_zero {b : ℂ} (hb : ‖b‖ < 1) :
    ‖deriv (koebeMap b) 0‖ = 2 * ‖b‖ / (1 + ‖b‖ ^ 2) := by
  have h : ‖1 + (‖b‖ : ℂ) ^ 2‖ = 1 + ‖b‖ ^ 2 := by
    norm_cast
    exact abs_of_pos (by positivity)
  rw [(hasDerivAt_koebeMap_zero hb).deriv, norm_div, norm_mul, h, Complex.norm_two]

/-- **Holomorphic lifting through the Koebe map.** Let `W` have holomorphic square roots, and let
`f` be a holomorphic map of `W` into the unit disc omitting the branch value `-b ^ 2`. Then `f`
lifts through the Koebe map to a holomorphic map `g` of `W` into the disc, taking a prescribed
value `z` over `f w` at `w`. -/
theorem exists_lift_koebeMap {W : Set ℂ} (hW : HasHolomorphicSquareRoots W) {b : ℂ} (hb : ‖b‖ < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f W) (hfm : MapsTo f W (ball 0 1))
    (hfb : ∀ x ∈ W, f x ≠ -b ^ 2) {w z : ℂ} (hw : w ∈ W) (hz : z ∈ ball (0 : ℂ) 1)
    (hzw : koebeMap b z = f w) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g W ∧ MapsTo g W (ball 0 1) ∧
      EqOn (koebeMap b ∘ g) f W ∧ g w = z := by
  have hb2 : ‖b ^ 2‖ < 1 := norm_pow_lt_one hb two_ne_zero
  have hnb2 : ‖-b ^ 2‖ < 1 := by rwa [norm_neg]
  -- The Blaschke factor of `f` centred at the branch value has a holomorphic square root `h`.
  obtain ⟨h, hhd, hhsq⟩ := hW.exists_differentiableOn_sq_eq
    ((analyticOnNhd_blaschkeFactor (-b ^ 2)).differentiableOn.comp hf
      (hfm.mono_right ball_subset_closedBall)) (by
      rintro ⟨x, hx, hx0⟩
      exact hfb x hx ((blaschkeFactor_eq_zero_iff (mem_ball_zero_iff.mp (hfm hx)).le).mp hx0).2)
  -- One of the two square roots takes the value `blaschkeFactor (-b) z` at `w`.
  obtain ⟨k, hkd, hksq, hkw⟩ : ∃ k : ℂ → ℂ, DifferentiableOn ℂ k W ∧
      (∀ x ∈ W, k x ^ 2 = blaschkeFactor (-b ^ 2) (f x)) ∧ k w = blaschkeFactor (-b) z := by
    have hroot : h w ^ 2 = blaschkeFactor (-b) z ^ 2 := by
      refine (hhsq hw).trans ?_
      rw [Function.comp_apply, ← hzw, koebeMap,
        blaschkeFactor_neg_apply_blaschkeFactor hb2 (norm_blaschkeFactor_neg_sq_lt_one hb hz).le]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hroot with hh | hh
    · exact ⟨h, hhd, fun x hx => hhsq hx, hh⟩
    · exact ⟨-h, hhd.neg, fun x hx => (neg_sq _).trans (hhsq hx), by simp [hh]⟩
  have hkm : ∀ x ∈ W, ‖k x‖ < 1 := fun x hx => by
    rw [← norm_pow_lt_one_iff two_ne_zero, hksq x hx]
    exact norm_blaschkeFactor_lt_one hnb2 (mem_ball_zero_iff.mp (hfm hx))
  refine ⟨fun x => blaschkeFactor b (k x),
    (analyticOnNhd_blaschkeFactor b).differentiableOn.comp hkd fun x hx =>
      mem_closedBall_zero_iff.mpr (hkm x hx).le,
    fun x hx => mem_ball_zero_iff.mpr (norm_blaschkeFactor_lt_one hb (hkm x hx)),
    fun x hx => ?_, ?_⟩
  · rw [Function.comp_apply, koebeMap, blaschkeFactor_neg_apply_blaschkeFactor hb (hkm x hx).le,
      hksq x hx]
    simpa using blaschkeFactor_neg_apply_blaschkeFactor hnb2 (mem_ball_zero_iff.mp (hfm hx)).le
  · simpa [hkw] using blaschkeFactor_neg_apply_blaschkeFactor (a := -b) (by rwa [norm_neg])
      (mem_ball_zero_iff.mp hz).le

/-- **A proper subdomain of the disc with holomorphic square roots expands.** If `U` is an open
proper subset of the unit disc with `0 ∈ U` on which nowhere-zero holomorphic functions have
holomorphic square roots — for instance a simply connected one — then there is a holomorphic
injection of `U` into the disc fixing the origin whose derivative there has norm exceeding `1`.

This is the engine of the Riemann mapping theorem: no proper subdomain can be extremal. -/
theorem exists_isPointedDiscInjectionOn_one_lt_norm_deriv {U : Set ℂ} (hUo : IsOpen U)
    (hUs : HasHolomorphicSquareRoots U) (hU₀ : (0 : ℂ) ∈ U) (hUd : U ⊆ ball 0 1)
    (hUne : U ≠ ball 0 1) :
    ∃ f : ℂ → ℂ, IsPointedDiscInjectionOn f U 0 ∧ 1 < ‖deriv f 0‖ := by
  -- A value of the disc omitted by `U`, written as the branch value of a Koebe map.
  obtain ⟨a, haU, haU'⟩ := Set.exists_of_ssubset (hUd.ssubset_of_ne hUne)
  obtain ⟨b, hb2⟩ := IsAlgClosed.exists_pow_nat_eq (-a) two_pos
  obtain rfl : a = -b ^ 2 := by rw [hb2, neg_neg]
  have hb : ‖b‖ < 1 := by
    rw [← norm_pow_lt_one_iff two_ne_zero]
    simpa using haU
  -- The improved map is the lift of the identity through that Koebe map fixing the origin.
  obtain ⟨f, hfd, hfm, hGf, hf0⟩ := exists_lift_koebeMap hUs hb differentiableOn_id hUd
    (fun x hx hxb => haU' (mem_of_eq_of_mem hxb.symm hx)) hU₀ (mem_ball_self one_pos)
    (koebeMap_zero hb)
  replace hGf : LeftInvOn (koebeMap b) f U := fun x hx => by simpa using hGf hx
  refine ⟨f, ⟨hfd, hfm, hGf.injOn, hf0⟩, ?_⟩
  -- The Koebe map contracts at the origin and inverts `f`, so `f` expands there.
  have hmul := hGf.deriv_mul_deriv_eq_one (hUo.uniqueDiffWithinAt hU₀) hU₀
    (by rw [hf0]; exact (hasDerivAt_koebeMap_zero hb).differentiableAt)
    (hfd.differentiableAt (hUo.mem_nhds hU₀))
  have hlt : ‖deriv (koebeMap b) 0‖ < 1 := by
    rw [norm_deriv_koebeMap_zero hb, div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hb)]
  replace hmul := congrArg norm hmul
  rw [hf0, norm_mul, norm_one] at hmul
  nlinarith [norm_nonneg (deriv f 0), norm_nonneg (deriv (koebeMap b) 0)]

/-- **An extremal pointed disc injection is surjective onto the disc.** If `Ω` is open with
holomorphic square roots — for instance simply connected — and `g` maximizes `‖deriv · z₀‖` over
the holomorphic injections of `Ω` into the disc fixing `z₀`, then `g` omits no value of the disc.

Otherwise `U := g '' Ω` would be an open proper subdomain of the disc containing `0` and, as an
injective holomorphic image of `Ω`, having holomorphic square roots; composing `g` with the map
that `TauCeti.exists_isPointedDiscInjectionOn_one_lt_norm_deriv` produces on `U` would beat `g`. -/
theorem surjOn_ball_of_isMaxOn {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : HasHolomorphicSquareRoots Ω)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) {g : ℂ → ℂ} (hg : IsPointedDiscInjectionOn g Ω z₀)
    (hmax : ∀ f : ℂ → ℂ, IsPointedDiscInjectionOn f Ω z₀ → ‖deriv f z₀‖ ≤ ‖deriv g z₀‖) :
    SurjOn g Ω (ball 0 1) := by
  by_cases hUeq : g '' Ω = ball (0 : ℂ) 1
  · exact hUeq.ge
  exfalso
  have hUo : IsOpen (g '' Ω) :=
    isOpen_image_of_differentiableOn_of_injOn hΩo hg.differentiableOn hg.injOn
  have hUs : HasHolomorphicSquareRoots (g '' Ω) :=
    hΩs.image hΩo hg.differentiableOn hg.injOn
  have hU₀ : (0 : ℂ) ∈ g '' Ω := ⟨z₀, hz₀, hg.map_base⟩
  obtain ⟨f, hf, hfd1⟩ := exists_isPointedDiscInjectionOn_one_lt_norm_deriv hUo hUs hU₀
    hg.mapsTo.image_subset hUeq
  -- `f ∘ g` competes on `Ω`, and its derivative at the base point is strictly larger.
  have hmt : MapsTo g Ω (g '' Ω) := fun z hz => mem_image_of_mem g hz
  have hcomp : IsPointedDiscInjectionOn (f ∘ g) Ω z₀ :=
    ⟨hf.differentiableOn.comp hg.differentiableOn hmt, hf.mapsTo.comp hmt,
      hf.injOn.comp hg.injOn hmt, by simp [hg.map_base, hf.map_base]⟩
  have hderiv : deriv (f ∘ g) z₀ = deriv f 0 * deriv g z₀ := by
    have hg_at : HasDerivAt g (deriv g z₀) z₀ :=
      (hg.differentiableOn.differentiableAt (hΩo.mem_nhds hz₀)).hasDerivAt
    have hf_at : HasDerivAt f (deriv f 0) (g z₀) := by
      rw [hg.map_base]
      exact (hf.differentiableOn.differentiableAt (hUo.mem_nhds hU₀)).hasDerivAt
    exact (hf_at.comp z₀ hg_at).deriv
  have hpos : 0 < ‖deriv g z₀‖ := norm_pos_iff.mpr (hg.deriv_ne_zero hΩo hz₀)
  have := hmax _ hcomp
  rw [hderiv, norm_mul] at this
  nlinarith

end TauCeti
