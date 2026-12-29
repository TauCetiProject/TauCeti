/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The scalar Łojasiewicz differential inequality

Let `a ≤ b` and let `e` be continuous on `[a, b]` with right derivative `-g²` on `(a, b)`.
Assume `0 ≤ e b` if `a < b` and `c e ^ θ ≤ g` for
`a < t < b` with `e t > 0`, where `c > 0` and `θ < 1`. Then, with `K = c (1 - θ)`,

`∫_a^b g ≤ (e(a) ^ (1 - θ) - e(b) ^ (1 - θ)) / K`,

and any continuous curve on `[a, b]` with right derivative of norm at most `g` on `(a, b)`
moves by at most the same amount. Neither estimate requires endpoint derivatives or bounds
on the endpoint values of `g`.

This is the scalar core of Łojasiewicz's finite-length argument for gradient trajectories: there
`e` is the excess of the function over a critical value and `g` the norm of its gradient. Nothing
here refers to gradients or to the norm in which `g` is measured; the gradient-flow
specialization lives in `TauCeti.Analysis.Calculus.Morse.Lojasiewicz`.

## The argument

The **Łojasiewicz potential** `Φ(t) = -e(t) ^ (1 - θ) / K` has right derivative
`e ^ (-θ) g² / c` on `(a, b)`, which is at least `g` by the chain rule and the inequality
`c e ^ θ ≤ g` where `e > 0`. Once `e` vanishes it stays zero, since `e` is antitone and
nonnegative on a nontrivial interval. Both `Φ` and `g` then vanish at interior times. This covers
`θ = 0` without ever requiring a positive lower bound on `g` at zero energy. A right derivative
dominating `g` bounds the integral of `g` by the increase of `Φ` and likewise bounds the
displacement of a continuous curve with right derivative of norm at most `g` in the interior.
For displacement, compare the curve with `Φ` on `[u, b]` for `a < u < b`, then let `u` tend to
`a` from the right.

## Main results

* `ContinuousOn.antitoneOn_of_hasDerivWithinAt_neg_sq`: a continuous function with right
  derivative `-g²` in the interior is antitone.
* `ContinuousOn.integrableOn_of_hasDerivWithinAt_neg_sq`: if `g` is nonnegative in the interior,
  the energy identity gives integrability of `g` up to both endpoints.
* `AntitoneOn.sq_eq_zero_of_hasDerivWithinAt_neg_sq`: if an antitone function with nonnegative
  terminal value vanishes before the end, its right derivative there vanishes if it exists.
* `TauCeti.integral_le_rpow_sub_rpow_of_lojasiewicz`: the scalar finite-length bound.
* `TauCeti.norm_sub_le_rpow_sub_rpow_of_lojasiewicz`: the scalar displacement bound for a curve
  whose right derivative has norm at most `g` in the interior.
* `TauCeti.sqrt_mul_rpow_le_of_mul_le_sq`: the squared Łojasiewicz inequality `lam e ≤ g²`
  gives the exponent `1 / 2` form `√lam e ^ (1 / 2) ≤ g` taken by these bounds.
* `TauCeti.rpow_mul_rpow_le_of_mul_pow_le`: more generally, `lam e ^ k ≤ g ^ n` gives the
  exponent `k / n` form `lam ^ (1 / n) e ^ (k / n) ≤ g`.

## References

* S. Łojasiewicz, *Une propriété topologique des sous-ensembles analytiques réels*, Les Équations
  aux Dérivées Partielles, CNRS, Paris, 1963, 87–89.
* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. 51 (2005),
  117–127, arXiv:math/0410568, proof of Theorem 1.1.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

variable {e g : ℝ → ℝ} {a b c θ : ℝ}

/-- A continuous function on `[a, b]` with right derivative `-g²` on `(a, b)` is antitone. -/
theorem ContinuousOn.antitoneOn_of_hasDerivWithinAt_neg_sq (hec : ContinuousOn e (Icc a b))
    (he : ∀ t ∈ Ioo a b, HasDerivWithinAt e (-g t ^ 2) (Ici t) t) :
    AntitoneOn e (Icc a b) := by
  intro u hu v hv huv
  have hsub := Ioo_subset_Ioo hu.1 hv.2
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le huv
    (hec.mono (Icc_subset_Icc hu.1 hv.2)) (fun t ht ↦ (he t (hsub ht)).Ioi_of_Ici)
    integrableOn_zero (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _))
  simpa only [intervalIntegral.integral_zero, sub_nonpos] using h

/-- If the continuous energy `e` has right derivative `-g²` on `(a, b)` with `g ≥ 0` there,
then `g` is integrable on `(a, b]`. The negative energy has nonnegative right derivative, so
`g²` is integrable. No endpoint values of `g` are prescribed. -/
theorem ContinuousOn.integrableOn_of_hasDerivWithinAt_neg_sq (hec : ContinuousOn e (Icc a b))
    (he : ∀ t ∈ Ioo a b, HasDerivWithinAt e (-g t ^ 2) (Ici t) t)
    (hg : ∀ t ∈ Ioo a b, 0 ≤ g t) : IntegrableOn g (Ioc a b) := by
  have hsq : IntegrableOn (fun t ↦ g t ^ 2) (Ioc a b) := by
    refine intervalIntegral.integrableOn_deriv_right_of_nonneg hec.neg ?_ (fun _ _ ↦ sq_nonneg _)
    intro t ht
    simpa only [neg_neg] using (he t ht).Ioi_of_Ici.neg
  rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hsq ⊢
  have hm : AEStronglyMeasurable g (volume.restrict (Ioo a b)) :=
    hsq.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ Real.sqrt_sq (hg t ht))
  rw [IntegrableOn]
  exact ((memLp_two_iff_integrable_sq hm).mpr hsq.integrable).integrable (by norm_num)

/-- If an antitone function with nonnegative terminal value vanishes at `t ∈ [a, b)`, it
stays zero to the right. In particular, a right derivative of the form `-v²` there vanishes. -/
theorem AntitoneOn.sq_eq_zero_of_hasDerivWithinAt_neg_sq (hanti : AntitoneOn e (Icc a b))
    (hb : 0 ≤ e b) {t v : ℝ} (ht : t ∈ Ico a b) (hd : HasDerivWithinAt e (-v ^ 2) (Ici t) t)
    (hzero : e t = 0) :
    v ^ 2 = 0 ∧ e =ᶠ[𝓝[≥] t] fun _ ↦ 0 := by
  have heq : e =ᶠ[𝓝[≥] t] fun _ ↦ 0 := by
    filter_upwards [Ico_mem_nhdsGE ht.2] with u hu
    have hu' : u ∈ Icc a b := ⟨ht.1.trans hu.1, hu.2.le⟩
    exact le_antisymm ((hanti (Ico_subset_Icc_self ht) hu' hu.1).trans_eq hzero)
      (hb.trans (hanti hu' (right_mem_Icc.mpr (hu'.1.trans hu'.2)) hu'.2))
  have hd₀ : HasDerivWithinAt e 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_of_eventuallyEq heq hzero
  exact ⟨neg_eq_zero.mp ((uniqueDiffWithinAt_Ici t).eq_deriv _ hd hd₀), heq⟩

namespace TauCeti

/-- The Łojasiewicz potential is continuous on `[a, b]` if the energy is continuous there. -/
private theorem continuousOn_lojasiewiczPotential (hθ : θ < 1)
    (hec : ContinuousOn e (Icc a b)) :
    ContinuousOn (fun u ↦ -e u ^ (1 - θ) / (c * (1 - θ))) (Icc a b) :=
  (hec.rpow_const fun _ _ ↦ Or.inr (sub_pos.mpr hθ).le).neg.div_const _

section Bounds

variable (hab : a ≤ b) (hc : 0 < c) (hθ : θ < 1) (hec : ContinuousOn e (Icc a b))
  (he : ∀ t ∈ Ioo a b, HasDerivWithinAt e (-g t ^ 2) (Ici t) t)
  (hb : a < b → 0 ≤ e b) (hL : ∀ t ∈ Ioo a b, 0 < e t → c * e t ^ θ ≤ g t)
include hc hθ hec he hb hL

/-- In the interior `g` lies between zero and the right derivative of the Łojasiewicz potential. -/
private theorem hasDerivWithinAt_lojasiewiczPotential {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivWithinAt (fun u ↦ -e u ^ (1 - θ) / (c * (1 - θ))) (e t ^ (-θ) * g t ^ 2 / c)
      (Ici t) t ∧ 0 ≤ g t ∧ g t ≤ e t ^ (-θ) * g t ^ 2 / c := by
  have hp := (sub_pos.mpr hθ).ne'
  have hanti := hec.antitoneOn_of_hasDerivWithinAt_neg_sq he
  have hab := ht.1.trans ht.2
  have ht₀ := (hb hab).trans (hanti (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hab.le) ht.2.le)
  rcases ht₀.lt_or_eq with hpos | hzero
  · constructor
    · convert (((he t ht).rpow_const (p := 1 - θ) (Or.inl hpos.ne')).neg.div_const
        (c * (1 - θ))) using 1
      rw [sub_sub_cancel_left]
      field_simp
    · have hpow := Real.rpow_pos_of_pos hpos θ
      have hg := (mul_pos hc hpow).trans_le (hL t ht hpos)
      refine ⟨hg.le, ?_⟩
      rw [Real.rpow_neg hpos.le, le_div_iff₀ hc, inv_mul_eq_div, le_div_iff₀ hpow]
      nlinarith [mul_le_mul_of_nonneg_left (hL t ht hpos) hg.le]
  · obtain ⟨hg, heq⟩ := hanti.sq_eq_zero_of_hasDerivWithinAt_neg_sq (hb hab)
      (Ioo_subset_Ico_self ht) (he t ht) hzero.symm
    rw [hg, mul_zero, zero_div]
    have hg₀ := (pow_eq_zero_iff two_ne_zero).mp hg
    refine ⟨(hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_of_eventuallyEq ?_ ?_,
      hg₀.ge, hg₀.le⟩
    · filter_upwards [heq] with u hu
      simp [hu, Real.zero_rpow hp]
    · simp [← hzero, Real.zero_rpow hp]

include hab

/-- **The scalar Łojasiewicz finite-length bound.** Let `e` be continuous on `[a, b]` with
right derivative `-g²` on `(a, b)`. Assume `0 ≤ e b` if `a < b`, and `c e ^ θ ≤ g` when
`a < t < b` and `e t > 0`, with `c > 0` and `θ < 1`. For `a ≤ b` this gives
`∫_a^b g ≤ (e(a) ^ (1 - θ) - e(b) ^ (1 - θ)) / (c (1 - θ))`.

For a negative gradient trajectory, `e` is the excess of `f` over a reference value and `g` the norm
of the gradient. Integrability of `g` follows from the energy identity and nonnegativity in the
interior. -/
theorem integral_le_rpow_sub_rpow_of_lojasiewicz :
    ∫ t in a..b, g t ≤ (e a ^ (1 - θ) - e b ^ (1 - θ)) / (c * (1 - θ)) := by
  have hd := fun {t} (ht : t ∈ Ioo a b) ↦
    hasDerivWithinAt_lojasiewiczPotential hc hθ hec he hb hL ht
  have hint : IntegrableOn g (Icc a b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hec.integrableOn_of_hasDerivWithinAt_neg_sq he fun _ ht ↦ (hd ht).2.1
  calc ∫ t in a..b, g t
      ≤ -e b ^ (1 - θ) / (c * (1 - θ)) - -e a ^ (1 - θ) / (c * (1 - θ)) :=
        intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
          (continuousOn_lojasiewiczPotential hθ hec)
          (fun _ ht ↦ (hd ht).1.Ioi_of_Ici) hint fun _ ht ↦ (hd ht).2.2
    _ = (e a ^ (1 - θ) - e b ^ (1 - θ)) / (c * (1 - θ)) := by ring

/-- **The scalar Łojasiewicz displacement bound.** Under the energy hypotheses of
`integral_le_rpow_sub_rpow_of_lojasiewicz`, a continuous curve on `[a, b]` with right derivative
of norm at most `g` on `(a, b)` moves by at most
`(e(a) ^ (1 - θ) - e(b) ^ (1 - θ)) / (c (1 - θ))` during `[a, b]`. -/
theorem norm_sub_le_rpow_sub_rpow_of_lojasiewicz {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x x' : ℝ → F} (hxc : ContinuousOn x (Icc a b))
    (hx : ∀ t ∈ Ioo a b, HasDerivWithinAt x (x' t) (Ici t) t)
    (hx' : ∀ t ∈ Ioo a b, ‖x' t‖ ≤ g t) :
    ‖x b - x a‖ ≤ (e a ^ (1 - θ) - e b ^ (1 - θ)) / (c * (1 - θ)) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let Φ : ℝ → ℝ := fun u ↦ -e u ^ (1 - θ) / (c * (1 - θ))
  have hΦ : ContinuousOn Φ (Icc a b) := continuousOn_lojasiewiczPotential hθ hec
  suffices h : ‖x b - x a‖ ≤ Φ b - Φ a by
    refine h.trans_eq ?_
    dsimp [Φ]
    ring
  -- Compare on `[u, b]` for interior `u`, then take the right limit at `a`.
  have ha := left_mem_Icc.mpr hab.le
  have ha' : Icc a b ∈ 𝓝[>] a := mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self
  have hxa := (hxc a ha).mono_of_mem_nhdsWithin ha'
  have hΦa := (hΦ a ha).mono_of_mem_nhdsWithin ha'
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hxa.tendsto).norm
    (tendsto_const_nhds.sub hΦa.tendsto) ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with u hu
  have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc_left hu.1.le
  have hi : Ico u b ⊆ Ioo a b := fun _ ht ↦ ⟨hu.1.trans_le ht.1, ht.2⟩
  have hd := fun {t} (ht : t ∈ Ico u b) ↦
    hasDerivWithinAt_lojasiewiczPotential hc hθ hec he hb hL (hi ht)
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t ↦ x t - x u) (f' := x') (B := fun t ↦ Φ t - Φ u)
    (B' := fun t ↦ e t ^ (-θ) * g t ^ 2 / c)
    ((hxc.mono hsub).sub continuousOn_const) ?_ (by simp)
    ((hΦ.mono hsub).sub continuousOn_const) ?_ ?_ (right_mem_Icc.mpr hu.2.le)
  · exact fun t ht ↦ (hx t (hi ht)).sub_const (x u)
  · exact fun _ ht ↦ (hd ht).1.sub_const (Φ u)
  · exact fun t ht ↦ (hx' t (hi ht)).trans (hd ht).2.2

end Bounds

/-- The squared form `lam * e ≤ g ^ 2` of the Łojasiewicz inequality with exponent `1 / 2` gives
the form `√lam * e ^ (1 / 2) ≤ g` taken by `integral_le_rpow_sub_rpow_of_lojasiewicz`. -/
theorem sqrt_mul_rpow_le_of_mul_le_sq {lam e g : ℝ} (hlam : 0 ≤ lam) (hg : 0 ≤ g)
    (h : lam * e ≤ g ^ 2) : √lam * e ^ (1 / 2 : ℝ) ≤ g := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hlam]
  calc √(lam * e) ≤ √(g ^ 2) := Real.sqrt_le_sqrt h
    _ = g := Real.sqrt_sq hg

/-- The power form `lam * e ^ k ≤ g ^ n` of the Łojasiewicz inequality with exponent `k / n` gives
the form `lam ^ (1 / n) * e ^ (k / n) ≤ g` taken by `integral_le_rpow_sub_rpow_of_lojasiewicz`. -/
theorem rpow_mul_rpow_le_of_mul_pow_le {lam e g : ℝ} {k n : ℕ} (hlam : 0 ≤ lam) (he : 0 ≤ e)
    (hg : 0 ≤ g) (hn : n ≠ 0) (h : lam * e ^ k ≤ g ^ n) :
    lam ^ (1 / n : ℝ) * e ^ (k / n : ℝ) ≤ g := by
  rw [div_eq_mul_one_div (k : ℝ), Real.rpow_mul he, Real.rpow_natCast,
    ← Real.mul_rpow hlam (pow_nonneg he k)]
  calc (lam * e ^ k) ^ (1 / n : ℝ) ≤ (g ^ n) ^ (1 / n : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg hlam (pow_nonneg he k)) h (by positivity)
    _ = g := by rw [one_div, Real.pow_rpow_inv_natCast hg hn]

end TauCeti
