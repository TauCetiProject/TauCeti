/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Circle.Signed
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.RotatingField
import TauCeti.Algebra.AddCircle
import TauCeti.Analysis.Normed.Group.AddCircle
import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Endpoints

/-!
# The integral continuation maps of the rotating field on the circle

On the circle `S¹ = ℝ ⧸ 2πℤ`, let `X` be a pseudo-gradient adapted to `f_0 = δ cos (2 θ)`,
`δ > 0`, and let `t ↦ r t` be a smooth path of angles, equal to `r₀` for `t ≤ t₀` and to `r₁` for
`t ≥ t₁`, where `t₀, t₁ ∈ (0, 1)`. The rotating continuation field
`C t (1 - t²) ∂_t + X (θ - r t)` on the cylinder (`TauCeti.circleRotatingContinuationField X r C`)
is a smooth continuation field at rate `C` from the rotation of `X` by `r₀`, adapted to
`f_{r₀} = δ cos (2 (θ - r₀))`, to its rotation by `r₁`, adapted to `f_{r₁}`
(`TauCeti.isContinuationField_circleRotatingContinuationField`). This file computes its integral
continuation map, along the transition diffeomorphisms of the slab
(`TauCeti.continuationTransition`), for all large rates `C`.

Let `n` be an integer with `|r₁ - r₀ - n π| < π / 2`, so that the rotation by the residual angle
`c = r₁ - r₀ - n π` carries the critical points of `f_{r₀}` to those of `f_{r₁}`, preserving their
indices. For every orientation data `𝔬₀` and `𝔬₁` of the two ends, for all large rates `C` and all
sufficiently negative `a` and sufficiently positive `b`, the coefficient of `q` in the image of `p`
is the product of the signs of `p` and `q` when `q = p + c`, and `0` otherwise
(`eventually_signedContinuationCoeff_circleRotatingContinuationField`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`, like the other results below). The sign of a critical point is
its augmentation sign at a minimum and its fundamental sign at a maximum. So the integral
continuation map sends `p` to `±(p + c)`
(`eventually_signedContinuationMap_single_circleRotatingContinuationField`).

Two facts give this. For window times `s₀ < U(t₀) / C` and `s₁ > U(t₁) / C`, where
`U` is the time coordinate of the base flow (`TauCeti.intervalBaseTimeCoordinate`), the transition
diffeomorphism from `a ≤ s₀` to `b ≥ s₁` is the one from `s₀` to `s₁`, preceded and followed by
flows of the end fields (`TauCeti.continuationTransition_circleRotatingContinuationField_apply`),
and the end flows do not change the coefficients
(`TauCeti.IsAdaptedPseudoGradient.signedContinuationCoeff_eq_of_apply_eq_flow`). For large rates,
the transition from `s₀` to `s₁` and its inverse move every angle by less than `π / 2 - |c|`
(`TauCeti.eventually_dist_timeDependentFlowOf_circleRotatingContinuationField_lt`), so it is close
to the rotation by `c` at the critical points, and it preserves orientations
(`TauCeti.isOrientationPreservingAt_continuationTransition`): this is the setting of
`TauCeti.IsAdaptedPseudoGradient.signedContinuationCoeff_circleCosTwo`.

**The examples.** Let `ρ` be smooth, `0` for `t ≤ 1/3` and `1` for `t ≥ 2/3`. Orient the maxima of
the two ends alike, and the minima alike, for instance all maxima by `+∂_θ` and all minima
negatively, as in `exists_morseOrientation_fundamentalSign_circleCosTwo_eq_one`. Then the nonzero
coefficients below are all `1`.

* For the half-turn `r = r₀ + π ρ`, from `f_{r₀}` to the same function `f_{r₀ + π}`
  (`TauCeti.circleCosTwo_add_pi`), the integral continuation map sends each critical point to the
  critical point at the same angle: `p_j(r₀) ↦ p_{j + 1}(r₀ + π)` and `q_j(r₀) ↦ q_{j + 1}(r₀ + π)`
  (`eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi`,
  `eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_pi`). It is `I` in the fixed
  spatial basis and the exchange `S` in the labels tracked along the path, in both degrees.
* For a third-turn `r = r₀ + (π / 3) ρ` it is `I` in the tracked labels
  (`eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi_div_three`,
  `eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_pi_div_three`), and so is the
  third-turn `r₀ + π / 3 + (π / 3) ρ` starting where it ends. Their concatenation, run at double
  speed on `[0, 1/2]` and `[1/2, 1]` (`ContDiff.ite_add_mul_comp_two_mul`), gives `S`
  (`eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_two_mul_pi_div_three`,
  `eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_two_mul_pi_div_three`). So
  `Φ_{Γ₁} = Φ_{Γ₂} = I` but `Φ_{Γ₂ * Γ₁} = S` over `ℤ` as well: integral continuation maps do not
  compose strictly.

These are the integral counterparts of the mod-two computations of
`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Circle.Basic`, here for the rotating field
of a pseudo-gradient adapted to the end functions. With these orientations the integral Morse
differential is `I - S` (`signedMorseBoundaryCoeff_circleCosTwo_eq_ite`), and `S` is chain
homotopic to `I` through `K = -I` (`circleCosTwoExchangeHomotopy`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `eventually_signedContinuationCoeff_circleRotatingContinuationField`: the coefficients of the
  integral continuation map of the rotating field, for large rates.
* `eventually_signedContinuationMap_single_circleRotatingContinuationField`: it sends `p` to
  `±(p + c)`.
* `eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi` and its analogues: the
  half-turn, the third-turns and their concatenation.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1–4.2 (continuation maps over `ℤ`).
-/

public section

open Filter Module Set
open scoped ContDiff Manifold Real

/-- **Concatenating two flat paths of rotations is smooth.** Let `ρ` be smooth, `0` for `t ≤ 1/3`
and `1` for `t ≥ 2/3`. The concatenation of the paths `r₀ + c ρ` and `r₀ + c + c ρ`, run at double
speed on `[0, 1/2]` and `[1/2, 1]`, is smooth: near `t = 1/2` both pieces equal `r₀ + c`. -/
theorem ContDiff.ite_add_mul_comp_two_mul {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (h0 : ∀ t ≤ 1 / 3, ρ t = 0) (h1 : ∀ t, 2 / 3 ≤ t → ρ t = 1) (r₀ c : ℝ) :
    ContDiff ℝ ∞ fun t : ℝ ↦
      if t ≤ 1 / 2 then r₀ + c * ρ (2 * t) else r₀ + c + c * ρ (2 * t - 1) := by
  -- The concatenation is `r₀ + c (ρ (2 t) + ρ (2 t - 1))`: one of the two terms is constant on
  -- each half.
  have h : (fun t : ℝ ↦ if t ≤ 1 / 2 then r₀ + c * ρ (2 * t) else r₀ + c + c * ρ (2 * t - 1)) =
      fun t ↦ r₀ + c * (ρ (2 * t) + ρ (2 * t - 1)) := by
    funext t
    split_ifs with ht
    · rw [h0 (2 * t - 1) (by linarith), add_zero]
    · rw [h1 (2 * t) (by linarith)]
      ring
  rw [h]
  fun_prop

namespace TauCeti

local instance circleRotatingSignedTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

namespace IsAdaptedPseudoGradient

variable {δ r₀ r₁ t₀ t₁ : ℝ} {r : ℝ → ℝ} {X : (θ : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) θ}
  (hX : IsAdaptedPseudoGradient (circleCosTwo δ 0) X)
  (𝔬₀ : MorseOrientation (circleCosTwo δ r₀) (circleRotatedField X r₀))

/-! ### The coefficients for large rates -/

section Coeff

variable (𝔬₁ : MorseOrientation (circleCosTwo δ r₁) (circleRotatedField X r₁))

open scoped Classical in
/-- **The integral continuation coefficients of the rotating field.** Let `X` be a pseudo-gradient
adapted to `δ cos (2 θ)`, `δ > 0`, and `r` a smooth path of angles, `r₀` for `t ≤ t₀` and `r₁` for
`t ≥ t₁`, with `t₀, t₁ ∈ (0, 1)`. Let `n` be an integer with `|c| < π / 2`, where
`c = r₁ - r₀ - n π`. For all large rates `C`, all sufficiently negative `a` and sufficiently
positive `b`, the coefficient of `q` in the image of `p` under the integral continuation map of the
rotating field along its transition diffeomorphism from `a` to `b` is the product of the signs of
`p` and `q` when `q = p + c`, and `0` otherwise. The sign of a critical point is its augmentation
sign at a minimum and its fundamental sign for `oM` at a maximum, the other summand being `0`. -/
theorem eventually_signedContinuationCoeff_circleRotatingContinuationField (hδ : 0 < δ)
    (hr : ContDiff ℝ ∞ r) (ht₀ : t₀ ∈ Ioo 0 1) (ht₁ : t₁ ∈ Ioo 0 1) (hr₀ : ∀ t ≤ t₀, r t = r₀)
    (hr₁ : ∀ t ≥ t₁, r t = r₁) (n : ℤ) (hn : |r₁ - r₀ - n * π| < π / 2)
    (oM : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) :
    ∀ᶠ C in atTop, ∀ᶠ a in atBot, ∀ᶠ b in atTop, ∀ p q,
      (hX.circleRotatedField_circleCosTwo r₀).signedContinuationCoeff
          (hX.circleRotatedField_circleCosTwo r₁) 𝔬₀ 𝔬₁
          (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff hr C)
            a b) p q =
        if (q : AddCircle (2 * π)) = p + ((r₁ - r₀ - n * π : ℝ) : AddCircle (2 * π)) then
          (𝔬₀.augmentationSign p +
              (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM p) *
            (𝔬₁.augmentationSign q +
              (hX.circleRotatedField_circleCosTwo r₁).fundamentalSign 𝔬₁ oM q)
        else 0 := by
  have hε : 0 < π / 2 - |r₁ - r₀ - n * π| := sub_pos.2 hn
  filter_upwards [eventually_gt_atTop 0,
    eventually_dist_timeDependentFlowOf_circleRotatingContinuationField_lt hX.contMDiff hr t₀ t₁
      hε] with C hC hW
  set s₀ := (intervalBaseTimeCoordinate t₀ - 1) / C
  set s₁ := (intervalBaseTimeCoordinate t₁ + 1) / C
  have hs₀ : s₀ < intervalBaseTimeCoordinate t₀ / C := div_lt_div_of_pos_right (by linarith) hC
  have hs₁ : intervalBaseTimeCoordinate t₁ / C < s₁ := div_lt_div_of_pos_right (by linarith) hC
  -- The transition diffeomorphism from `s₀` to `s₁` is the time-dependent flow across the window,
  -- and its inverse is the flow back across it.
  have hΨ (θ : AddCircle (2 * π)) :
      continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff hr C) s₀ s₁
          θ =
        timeDependentFlowOf (continuationSpaceField C (circleRotatingContinuationField X r C)) s₀
          s₁ θ := by
    rw [continuationTransition_circleRotatingContinuationField_apply hX hr ht₀ ht₁ hr₀ hr₁ hC hs₀
      hs₁ le_rfl le_rfl, sub_self, sub_self, Flow.map_zero_apply, Flow.map_zero_apply]
  have hΨs (θ : AddCircle (2 * π)) :
      (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff hr C) s₀
          s₁).symm θ =
        timeDependentFlowOf (continuationSpaceField C (circleRotatingContinuationField X r C)) s₁
          s₀ θ := by
    rw [continuationTransition_circleRotatingContinuationField_symm_apply hX hr ht₀ ht₁ hr₀ hr₁ hC
      hs₀ hs₁ le_rfl le_rfl, sub_self, sub_self, Flow.map_zero_apply, Flow.map_zero_apply]
  filter_upwards [eventually_le_atBot s₀] with a ha
  filter_upwards [eventually_ge_atTop s₁] with b hb
  intro p q
  -- The end flows do not change the coefficients, so they are those along the transition from
  -- `s₀` to `s₁`.
  rw [signedContinuationCoeff_eq_of_apply_eq_flow (s := s₀ - a) (t := b - s₁) 𝔬₀ 𝔬₁
    (isMorse_circleCosTwo hδ.ne' r₀) (fun x ↦ ?flow)]
  case flow =>
    rw [continuationTransition_circleRotatingContinuationField_apply hX hr ht₀ ht₁ hr₀ hr₁ hC hs₀
      hs₁ ha hb, hΨ]
    simp only [flow_apply]
  -- That transition moves each minimum of `f_{r₀}` by `c + e` and, backwards, each maximum of
  -- `f_{r₁}` by `-(c + e)`, with `|e| < π / 2`, since it moves every angle by less than
  -- `π / 2 - |c|`.
  refine (hX.circleRotatedField_circleCosTwo r₀).signedContinuationCoeff_circleCosTwo
    (hX.circleRotatedField_circleCosTwo r₁) 𝔬₀ 𝔬₁ _ hδ hδ n oM (fun i ↦ ?_) (fun j ↦ ?_)
    (fun j ↦ isOrientationPreservingAt_continuationTransition _ oM s₀ s₁ _) p q
  · obtain ⟨d, hd, hd'⟩ :=
      AddCircle.exists_eq_add_coe_abs_lt_of_dist_lt (hW (circleCosTwoMin r₀ i)).1
    refine ⟨d - (r₁ - r₀ - n * π), (abs_sub _ _).trans_lt (by linarith), ?_⟩
    rw [hΨ, hd, add_sub_cancel]
  · obtain ⟨d, hd, hd'⟩ :=
      AddCircle.exists_eq_add_coe_abs_lt_of_dist_lt (hW (circleCosTwoMax r₁ j)).2
    refine ⟨-d - (r₁ - r₀ - n * π), (abs_sub _ _).trans_lt (by rw [abs_neg]; linarith), ?_⟩
    rw [hΨs, hd, add_sub_cancel, AddCircle.coe_neg, sub_neg_eq_add]

/-- **The integral continuation map of the rotating field sends `p` to `±(p + c)`.** Under the
hypotheses of `eventually_signedContinuationCoeff_circleRotatingContinuationField`, for all large
rates `C`, all sufficiently negative `a` and sufficiently positive `b`, the integral continuation
map of the rotating field along its transition diffeomorphism from `a` to `b`, with coefficients in
a ring `R`, sends the critical point `p` of `f_{r₀}` to the critical point `q = p + c` of
`f_{r₁}`, weighted by the product of their signs. -/
theorem eventually_signedContinuationMap_single_circleRotatingContinuationField (hδ : 0 < δ)
    (hr : ContDiff ℝ ∞ r) (ht₀ : t₀ ∈ Ioo 0 1) (ht₁ : t₁ ∈ Ioo 0 1) (hr₀ : ∀ t ≤ t₀, r t = r₀)
    (hr₁ : ∀ t ≥ t₁, r t = r₁) (n : ℤ) (hn : |r₁ - r₀ - n * π| < π / 2)
    (oM : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r₀)} {q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r₁)}
    (hpq : (q : AddCircle (2 * π)) = p + ((r₁ - r₀ - n * π : ℝ) : AddCircle (2 * π)))
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
          (hX.circleRotatedField_circleCosTwo r₁) 𝔬₀ 𝔬₁
          (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff hr C)
            a b) (isMorse_circleCosTwo hδ.ne' r₁) R (Finsupp.single p 1) =
        Finsupp.single q
          (((𝔬₀.augmentationSign p +
              (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM p) *
            (𝔬₁.augmentationSign q +
              (hX.circleRotatedField_circleCosTwo r₁).fundamentalSign 𝔬₁ oM q) : ℤ) : R) := by
  classical
  filter_upwards [hX.eventually_signedContinuationCoeff_circleRotatingContinuationField 𝔬₀ 𝔬₁ hδ
    hr ht₀ ht₁ hr₀ hr₁ n hn oM] with C hC
  filter_upwards [hC] with a ha
  filter_upwards [ha] with b hb
  ext q'
  rw [signedContinuationMap_single_apply, one_mul, hb, Finsupp.single_apply]
  by_cases h : q = q'
  · subst h
    rw [ite_eq_left hpq, ite_eq_left rfl]
  · rw [ite_eq_right fun h' ↦ h (Subtype.ext (hpq.trans h'.symm)), ite_eq_right h, Int.cast_zero]

end Coeff

/-! ### The half-turn, the third-turns and their concatenation -/

section Examples

variable {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ t ≤ 1 / 3, ρ t = 0)
  (h1 : ∀ t, 2 / 3 ≤ t → ρ t = 1) (hδ : 0 < δ)
  (oM : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))

/-- Two critical points of the same sign at the two ends contribute the coefficient `1`. -/
private theorem eventually_signedContinuationMap_single_of_sign_eq {r₁ : ℝ}
    (𝔬₁ : MorseOrientation (circleCosTwo δ r₁) (circleRotatedField X r₁)) (hr : ContDiff ℝ ∞ r)
    (ht₀ : t₀ ∈ Ioo 0 1) (ht₁ : t₁ ∈ Ioo 0 1) (hr₀ : ∀ t ≤ t₀, r t = r₀)
    (hr₁ : ∀ t ≥ t₁, r t = r₁) (n : ℤ) (hn : |r₁ - r₀ - n * π| < π / 2)
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r₀)} {q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r₁)}
    (hpq : (q : AddCircle (2 * π)) = p + ((r₁ - r₀ - n * π : ℝ) : AddCircle (2 * π)))
    (hs : 𝔬₀.augmentationSign p + (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM p =
      𝔬₁.augmentationSign q + (hX.circleRotatedField_circleCosTwo r₁).fundamentalSign 𝔬₁ oM q)
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
          (hX.circleRotatedField_circleCosTwo r₁) 𝔬₀ 𝔬₁
          (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff hr C)
            a b) (isMorse_circleCosTwo hδ.ne' r₁) R (Finsupp.single p 1) =
        Finsupp.single q 1 := by
  have h := hX.eventually_signedContinuationMap_single_circleRotatingContinuationField 𝔬₀ 𝔬₁ hδ hr
    ht₀ ht₁ hr₀ hr₁ n hn oM hpq R
  rwa [← hs, augmentationSign_add_fundamentalSign_mul_self_of_finrank_eq_one (finrank_self ℝ) p,
    Int.cast_one] at h

include hδ in
/-- At maxima the sign is the fundamental sign. -/
private theorem sign_circleCosTwoMaxCrit_eq {r₁ : ℝ}
    (𝔬₁ : MorseOrientation (circleCosTwo δ r₁) (circleRotatedField X r₁)) {i j : Fin 2}
    (hs : (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM
        (circleCosTwoMaxCrit δ r₀ i) =
      (hX.circleRotatedField_circleCosTwo r₁).fundamentalSign 𝔬₁ oM
        (circleCosTwoMaxCrit δ r₁ j)) :
    𝔬₀.augmentationSign (circleCosTwoMaxCrit δ r₀ i) +
        (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM
          (circleCosTwoMaxCrit δ r₀ i) =
      𝔬₁.augmentationSign (circleCosTwoMaxCrit δ r₁ j) +
        (hX.circleRotatedField_circleCosTwo r₁).fundamentalSign 𝔬₁ oM
          (circleCosTwoMaxCrit δ r₁ j) := by
  rw [MorseOrientation.augmentationSign_of_morseIndex_ne_zero _ (by
      rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ]; exact one_ne_zero),
    MorseOrientation.augmentationSign_of_morseIndex_ne_zero _ (by
      rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ]; exact one_ne_zero), hs]

include hδ in
/-- At minima the sign is the augmentation sign. -/
private theorem sign_circleCosTwoMinCrit_eq {r₁ : ℝ}
    (𝔬₁ : MorseOrientation (circleCosTwo δ r₁) (circleRotatedField X r₁)) {i j : Fin 2}
    (hs : 𝔬₀.augmentationSign (circleCosTwoMinCrit δ r₀ i) =
      𝔬₁.augmentationSign (circleCosTwoMinCrit δ r₁ j)) :
    𝔬₀.augmentationSign (circleCosTwoMinCrit δ r₀ i) +
        (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM
          (circleCosTwoMinCrit δ r₀ i) =
      𝔬₁.augmentationSign (circleCosTwoMinCrit δ r₁ j) +
        (hX.circleRotatedField_circleCosTwo r₁).fundamentalSign 𝔬₁ oM
          (circleCosTwoMinCrit δ r₁ j) := by
  rw [fundamentalSign_of_morseIndex_ne (by
      rw [manifoldMorseIndex_circleCosTwoMinCrit hδ, finrank_self]; exact zero_ne_one),
    fundamentalSign_of_morseIndex_ne (by
      rw [manifoldMorseIndex_circleCosTwoMinCrit hδ, finrank_self]; exact zero_ne_one), hs]

include h0 in
/-- The path `r₀ + c ρ` is `r₀` for `t ≤ 1/3`. -/
private theorem add_mul_eq_left (c : ℝ) : ∀ t ≤ 1 / 3, r₀ + c * ρ t = r₀ := fun t ht ↦ by
  rw [h0 t ht, mul_zero, add_zero]

include h1 in
/-- The path `r₀ + c ρ` is `r₀ + c` for `t ≥ 2/3`. -/
private theorem add_mul_eq_right (c : ℝ) : ∀ t ≥ 2 / 3, r₀ + c * ρ t = r₀ + c := fun t ht ↦ by
  rw [h1 t ht, mul_one]

include hρ h0 h1

/-- The half-turn `r₀ + π ρ` has residual rotation `0`: it carries each critical point to the
critical point of the end function at the same angle. -/
private theorem eventually_signedContinuationMap_single_add_pi
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + π)) (circleRotatedField X (r₀ + π)))
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r₀)}
    {q : criticalPoints 𝓘(ℝ) (circleCosTwo δ (r₀ + π))} (hpq : (q : AddCircle (2 * π)) = p)
    (hs : 𝔬₀.augmentationSign p + (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM p =
      𝔬₁.augmentationSign q +
        (hX.circleRotatedField_circleCosTwo (r₀ + π)).fundamentalSign 𝔬₁ oM q)
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
          (hX.circleRotatedField_circleCosTwo (r₀ + π)) 𝔬₀ 𝔬₁
          (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
            (contDiff_const.add (contDiff_const.mul hρ) : ContDiff ℝ ∞ fun t ↦ r₀ + π * ρ t) C) a b)
          (isMorse_circleCosTwo hδ.ne' (r₀ + π)) R (Finsupp.single p 1) =
        Finsupp.single q 1 := by
  have hc : r₀ + π - r₀ - ((1 : ℤ) : ℝ) * π = 0 := by push_cast; ring
  exact hX.eventually_signedContinuationMap_single_of_sign_eq 𝔬₀ hδ oM 𝔬₁
    (contDiff_const.add (contDiff_const.mul hρ) : ContDiff ℝ ∞ fun t ↦ r₀ + π * ρ t)
    (t₀ := 1 / 3) (t₁ := 2 / 3) (by norm_num) (by norm_num) (add_mul_eq_left h0 π)
    (add_mul_eq_right h1 π) 1 (by rw [hc, abs_zero]; positivity)
    (by rw [hc, AddCircle.coe_zero, add_zero, hpq]) hs R

/-- **The half-turn sends each maximum to the maximum at the same angle.** For the path
`r = r₀ + π ρ`, from `δ cos (2 (θ - r₀))` to the same function `δ cos (2 (θ - r₀ - π))`, with the
maxima `p_j(r₀)` and `p_{j + 1}(r₀ + π)` oriented alike, the integral continuation map of the
rotating field sends `p_j(r₀)` to the maximum `p_{j + 1}(r₀ + π)` at the same angle
(`TauCeti.circleCosTwoMax_add_pi`), not to the maximum `p_j(r₀ + π)` tracked from it along the
path, for all large rates and all sufficiently negative `a` and positive `b`. -/
theorem eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + π)) (circleRotatedField X (r₀ + π))) (j : Fin 2)
    (hs : (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM
        (circleCosTwoMaxCrit δ r₀ j) =
      (hX.circleRotatedField_circleCosTwo (r₀ + π)).fundamentalSign 𝔬₁ oM
        (circleCosTwoMaxCrit δ (r₀ + π) (j + 1)))
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
          (hX.circleRotatedField_circleCosTwo (r₀ + π)) 𝔬₀ 𝔬₁
          (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
            (contDiff_const.add (contDiff_const.mul hρ) : ContDiff ℝ ∞ fun t ↦ r₀ + π * ρ t) C) a b)
          (isMorse_circleCosTwo hδ.ne' (r₀ + π)) R (Finsupp.single (circleCosTwoMaxCrit δ r₀ j) 1) =
        Finsupp.single (circleCosTwoMaxCrit δ (r₀ + π) (j + 1)) 1 :=
  hX.eventually_signedContinuationMap_single_add_pi 𝔬₀ hρ h0 h1 hδ oM 𝔬₁
    (by simp [coe_circleCosTwoMaxCrit, circleCosTwoMax_add_pi, add_assoc])
    (hX.sign_circleCosTwoMaxCrit_eq 𝔬₀ hδ oM 𝔬₁ hs) R

/-- **The half-turn sends each minimum to the minimum at the same angle.** For the path
`r = r₀ + π ρ`, with the minima `q_j(r₀)` and `q_{j + 1}(r₀ + π)` oriented alike, the integral
continuation map of the rotating field sends `q_j(r₀)` to the minimum `q_{j + 1}(r₀ + π)` at the
same angle (`TauCeti.circleCosTwoMin_add_pi`), not to the minimum `q_j(r₀ + π)` tracked from it
along the path, for all large rates and all sufficiently negative `a` and positive `b`. -/
theorem eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_pi
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + π)) (circleRotatedField X (r₀ + π))) (j : Fin 2)
    (hs : 𝔬₀.augmentationSign (circleCosTwoMinCrit δ r₀ j) =
      𝔬₁.augmentationSign (circleCosTwoMinCrit δ (r₀ + π) (j + 1)))
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
          (hX.circleRotatedField_circleCosTwo (r₀ + π)) 𝔬₀ 𝔬₁
          (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
            (contDiff_const.add (contDiff_const.mul hρ) : ContDiff ℝ ∞ fun t ↦ r₀ + π * ρ t) C) a b)
          (isMorse_circleCosTwo hδ.ne' (r₀ + π)) R (Finsupp.single (circleCosTwoMinCrit δ r₀ j) 1) =
        Finsupp.single (circleCosTwoMinCrit δ (r₀ + π) (j + 1)) 1 := by
  -- The signs at minima do not involve an orientation of the circle; any one will do.
  have oM : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)) :=
    (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  exact hX.eventually_signedContinuationMap_single_add_pi 𝔬₀ hρ h0 h1 hδ oM 𝔬₁
    (by simp [coe_circleCosTwoMinCrit, circleCosTwoMin_add_pi, add_assoc])
    (hX.sign_circleCosTwoMinCrit_eq 𝔬₀ hδ oM 𝔬₁ hs) R

/-- A third-turn `r₀ + (π / 3) ρ` has residual rotation `π / 3`: it carries each critical point to
the critical point tracked from it along the path. -/
private theorem eventually_signedContinuationMap_single_add_pi_div_three
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + π / 3)) (circleRotatedField X (r₀ + π / 3)))
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r₀)}
    {q : criticalPoints 𝓘(ℝ) (circleCosTwo δ (r₀ + π / 3))}
    (hpq : (q : AddCircle (2 * π)) = p + ((π / 3 : ℝ) : AddCircle (2 * π)))
    (hs : 𝔬₀.augmentationSign p + (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM p =
      𝔬₁.augmentationSign q +
        (hX.circleRotatedField_circleCosTwo (r₀ + π / 3)).fundamentalSign 𝔬₁ oM q)
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
          (hX.circleRotatedField_circleCosTwo (r₀ + π / 3)) 𝔬₀ 𝔬₁
          (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
            (contDiff_const.add (contDiff_const.mul hρ) : ContDiff ℝ ∞ fun t ↦ r₀ + π / 3 * ρ t)
            C) a b)
          (isMorse_circleCosTwo hδ.ne' (r₀ + π / 3)) R (Finsupp.single p 1) =
        Finsupp.single q 1 := by
  have hc : r₀ + π / 3 - r₀ - ((0 : ℤ) : ℝ) * π = π / 3 := by push_cast; ring
  exact hX.eventually_signedContinuationMap_single_of_sign_eq 𝔬₀ hδ oM 𝔬₁
    (contDiff_const.add (contDiff_const.mul hρ) : ContDiff ℝ ∞ fun t ↦ r₀ + π / 3 * ρ t)
    (t₀ := 1 / 3) (t₁ := 2 / 3) (by norm_num) (by norm_num) (add_mul_eq_left h0 (π / 3))
    (add_mul_eq_right h1 (π / 3)) 0
    (by rw [hc, abs_of_pos (by positivity)]; linarith [Real.pi_pos]) (by rw [hc, hpq]) hs R

/-- **A third of a turn agrees with the tracked maxima.** For the path `r = r₀ + (π / 3) ρ`, with
the maxima `p_j(r₀)` and `p_j(r₀ + π / 3)` oriented alike, the integral continuation map of the
rotating field sends `p_j(r₀)` to the maximum `p_j(r₀ + π / 3)` tracked from it, for all large
rates and all sufficiently negative `a` and positive `b`. -/
theorem eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi_div_three
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + π / 3)) (circleRotatedField X (r₀ + π / 3)))
    (j : Fin 2)
    (hs : (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM
        (circleCosTwoMaxCrit δ r₀ j) =
      (hX.circleRotatedField_circleCosTwo (r₀ + π / 3)).fundamentalSign 𝔬₁ oM
        (circleCosTwoMaxCrit δ (r₀ + π / 3) j))
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
          (hX.circleRotatedField_circleCosTwo (r₀ + π / 3)) 𝔬₀ 𝔬₁
          (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
            (contDiff_const.add (contDiff_const.mul hρ) : ContDiff ℝ ∞ fun t ↦ r₀ + π / 3 * ρ t)
            C) a b)
          (isMorse_circleCosTwo hδ.ne' (r₀ + π / 3)) R
          (Finsupp.single (circleCosTwoMaxCrit δ r₀ j) 1) =
        Finsupp.single (circleCosTwoMaxCrit δ (r₀ + π / 3) j) 1 :=
  hX.eventually_signedContinuationMap_single_add_pi_div_three 𝔬₀ hρ h0 h1 hδ oM 𝔬₁
    (by rw [coe_circleCosTwoMaxCrit, coe_circleCosTwoMaxCrit, circleCosTwoMax_add_coe])
    (hX.sign_circleCosTwoMaxCrit_eq 𝔬₀ hδ oM 𝔬₁ hs) R

/-- **A third of a turn agrees with the tracked minima.** For the path `r = r₀ + (π / 3) ρ`, with
the minima `q_j(r₀)` and `q_j(r₀ + π / 3)` oriented alike, the integral continuation map of the
rotating field sends `q_j(r₀)` to the minimum `q_j(r₀ + π / 3)` tracked from it, for all large
rates and all sufficiently negative `a` and positive `b`. -/
theorem eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_pi_div_three
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + π / 3)) (circleRotatedField X (r₀ + π / 3)))
    (j : Fin 2)
    (hs : 𝔬₀.augmentationSign (circleCosTwoMinCrit δ r₀ j) =
      𝔬₁.augmentationSign (circleCosTwoMinCrit δ (r₀ + π / 3) j))
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
          (hX.circleRotatedField_circleCosTwo (r₀ + π / 3)) 𝔬₀ 𝔬₁
          (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
            (contDiff_const.add (contDiff_const.mul hρ) : ContDiff ℝ ∞ fun t ↦ r₀ + π / 3 * ρ t)
            C) a b)
          (isMorse_circleCosTwo hδ.ne' (r₀ + π / 3)) R
          (Finsupp.single (circleCosTwoMinCrit δ r₀ j) 1) =
        Finsupp.single (circleCosTwoMinCrit δ (r₀ + π / 3) j) 1 := by
  -- The signs at minima do not involve an orientation of the circle; any one will do.
  have oM : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)) :=
    (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  exact hX.eventually_signedContinuationMap_single_add_pi_div_three 𝔬₀ hρ h0 h1 hδ oM 𝔬₁
    (by rw [coe_circleCosTwoMinCrit, coe_circleCosTwoMinCrit, circleCosTwoMin_add_coe])
    (hX.sign_circleCosTwoMinCrit_eq 𝔬₀ hδ oM 𝔬₁ hs) R

/-- The concatenation of the third-turns `r₀ + (π / 3) ρ` and `r₀ + π / 3 + (π / 3) ρ`, run at
double speed, is `r₀` for `t ≤ 1/6` and `r₀ + 2 π / 3` for `t ≥ 5/6`; its residual rotation is
`2 π / 3 - π = -π / 3`. -/
private theorem eventually_signedContinuationMap_single_add_two_mul_pi_div_three
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + 2 * π / 3))
      (circleRotatedField X (r₀ + 2 * π / 3)))
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r₀)}
    {q : criticalPoints 𝓘(ℝ) (circleCosTwo δ (r₀ + 2 * π / 3))}
    (hpq : (q : AddCircle (2 * π)) = p + ((2 * π / 3 - π : ℝ) : AddCircle (2 * π)))
    (hs : 𝔬₀.augmentationSign p + (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM p =
      𝔬₁.augmentationSign q +
        (hX.circleRotatedField_circleCosTwo (r₀ + 2 * π / 3)).fundamentalSign 𝔬₁ oM q)
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
          (hX.circleRotatedField_circleCosTwo (r₀ + 2 * π / 3)) 𝔬₀ 𝔬₁
          (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
            (hρ.ite_add_mul_comp_two_mul h0 h1 r₀ (π / 3)) C) a b)
          (isMorse_circleCosTwo hδ.ne' (r₀ + 2 * π / 3)) R (Finsupp.single p 1) =
        Finsupp.single q 1 := by
  have hc : r₀ + 2 * π / 3 - r₀ - ((1 : ℤ) : ℝ) * π = 2 * π / 3 - π := by push_cast; ring
  refine hX.eventually_signedContinuationMap_single_of_sign_eq 𝔬₀ hδ oM 𝔬₁
    (hρ.ite_add_mul_comp_two_mul h0 h1 r₀ (π / 3)) (t₀ := 1 / 6) (t₁ := 5 / 6)
    (by norm_num) (by norm_num) (fun t ht ↦ ?_) (fun t ht ↦ ?_) 1
    (by rw [hc]; exact abs_lt.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    (by rw [hc, hpq]) hs R
  · simp only [show t ≤ 1 / 2 by linarith, ↓reduceIte, h0 _ (by linarith : 2 * t ≤ 1 / 3),
      mul_zero, add_zero]
  · simp only [show ¬t ≤ 1 / 2 by linarith [ht.le], ↓reduceIte,
      h1 _ (by linarith [ht.le] : 2 / 3 ≤ 2 * t - 1)]
    ring

/-- **The concatenation of two third-turns exchanges the tracked maxima.** For the concatenation of
the third-turns `Γ₁ = r₀ + (π / 3) ρ` and `Γ₂ = r₀ + π / 3 + (π / 3) ρ`, run at double speed on
`[0, 1/2]` and `[1/2, 1]`, with the maxima `p_j(r₀)` and `p_{j + 1}(r₀ + 2 π / 3)` oriented alike,
the integral continuation map of the rotating field sends `p_j(r₀)` to the maximum
`p_{j + 1}(r₀ + 2 π / 3)`, not to the maximum `p_j(r₀ + 2 π / 3)` tracked from it, for all large
rates and all sufficiently negative `a` and positive `b`. Each third-turn agrees with the tracked
labels (`eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi_div_three`), but their
concatenation exchanges them. -/
theorem eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_two_mul_pi_div_three
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + 2 * π / 3))
      (circleRotatedField X (r₀ + 2 * π / 3))) (j : Fin 2)
    (hs : (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM
        (circleCosTwoMaxCrit δ r₀ j) =
      (hX.circleRotatedField_circleCosTwo (r₀ + 2 * π / 3)).fundamentalSign 𝔬₁ oM
        (circleCosTwoMaxCrit δ (r₀ + 2 * π / 3) (j + 1)))
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
          (hX.circleRotatedField_circleCosTwo (r₀ + 2 * π / 3)) 𝔬₀ 𝔬₁
          (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
            (hρ.ite_add_mul_comp_two_mul h0 h1 r₀ (π / 3)) C) a b)
          (isMorse_circleCosTwo hδ.ne' (r₀ + 2 * π / 3)) R
          (Finsupp.single (circleCosTwoMaxCrit δ r₀ j) 1) =
        Finsupp.single (circleCosTwoMaxCrit δ (r₀ + 2 * π / 3) (j + 1)) 1 :=
  hX.eventually_signedContinuationMap_single_add_two_mul_pi_div_three 𝔬₀ hρ h0 h1 hδ oM 𝔬₁ (by
    rw [coe_circleCosTwoMaxCrit, coe_circleCosTwoMaxCrit, circleCosTwoMax_add_coe,
      ← circleCosTwoMax_add_pi, circleCosTwoMax_def, circleCosTwoMax_def]
    exact AddCircle.coe_eq_coe_iff_exists_zsmul.2 ⟨1, by rw [one_zsmul]; ring⟩)
    (hX.sign_circleCosTwoMaxCrit_eq 𝔬₀ hδ oM 𝔬₁ hs) R

/-- **The concatenation of two third-turns exchanges the tracked minima.** For the concatenation of
the third-turns `Γ₁ = r₀ + (π / 3) ρ` and `Γ₂ = r₀ + π / 3 + (π / 3) ρ`, run at double speed on
`[0, 1/2]` and `[1/2, 1]`, with the minima `q_j(r₀)` and `q_{j + 1}(r₀ + 2 π / 3)` oriented alike,
the integral continuation map of the rotating field sends `q_j(r₀)` to the minimum
`q_{j + 1}(r₀ + 2 π / 3)`, not to the minimum `q_j(r₀ + 2 π / 3)` tracked from it, for all large
rates and all sufficiently negative `a` and positive `b`. -/
theorem eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_two_mul_pi_div_three
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + 2 * π / 3))
      (circleRotatedField X (r₀ + 2 * π / 3))) (j : Fin 2)
    (hs : 𝔬₀.augmentationSign (circleCosTwoMinCrit δ r₀ j) =
      𝔬₁.augmentationSign (circleCosTwoMinCrit δ (r₀ + 2 * π / 3) (j + 1)))
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
          (hX.circleRotatedField_circleCosTwo (r₀ + 2 * π / 3)) 𝔬₀ 𝔬₁
          (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
            (hρ.ite_add_mul_comp_two_mul h0 h1 r₀ (π / 3)) C) a b)
          (isMorse_circleCosTwo hδ.ne' (r₀ + 2 * π / 3)) R
          (Finsupp.single (circleCosTwoMinCrit δ r₀ j) 1) =
        Finsupp.single (circleCosTwoMinCrit δ (r₀ + 2 * π / 3) (j + 1)) 1 := by
  -- The signs at minima do not involve an orientation of the circle; any one will do.
  have oM : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)) :=
    (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  exact hX.eventually_signedContinuationMap_single_add_two_mul_pi_div_three 𝔬₀ hρ h0 h1 hδ oM 𝔬₁ (by
    rw [coe_circleCosTwoMinCrit, coe_circleCosTwoMinCrit, circleCosTwoMin_add_coe,
      ← circleCosTwoMin_add_pi, circleCosTwoMin_def, circleCosTwoMin_def]
    exact AddCircle.coe_eq_coe_iff_exists_zsmul.2 ⟨1, by rw [one_zsmul]; ring⟩)
    (hX.sign_circleCosTwoMinCrit_eq 𝔬₀ hδ oM 𝔬₁ hs) R

end Examples

end IsAdaptedPseudoGradient

end TauCeti
