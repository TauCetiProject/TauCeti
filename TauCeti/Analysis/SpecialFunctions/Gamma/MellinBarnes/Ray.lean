/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Horizontal

/-!
# Absolute convergence of horizontal Mellin–Barnes integrals

`List.integrableOn_prod_Gamma_mul_prod_inv_Gamma_mul_cexp` treats lists of affine
arguments `a + b t` with complex shifts and signed real slopes. For a horizontal ray
`s = -t + η i`, absorb the height into the shifts. For instance `Γ(u + β s)` contributes
`(u + β η i, -β)`. Multiplicities are retained and denominator poles are allowed.

For the Fox H integral, substitute `s ↦ −s` in Paris–Kaminski, *Asymptotics and
Mellin–Barnes Integrals*, §2.4, Lemma 2.5 (Rule 2). Their `z^s` becomes `z^(-s)`.
With `w = log z` and positive weights `α_j` and `β_j`, the integrand is
`(N(s) / D(s)) exp(−s w)`, where

* `N(s) = ∏_{j≤m} Γ(b_j + β_j s) ∏_{j≤n} Γ(1 − a_j − α_j s)`,
* `D(s) = ∏_{j>m} Γ(1 − b_j − β_j s) ∏_{j>n} Γ(a_j + α_j s)`.

Set `κ = Σ β_j − Σ α_j` and `ρ = ∏ β_j^{β_j} / ∏ α_j^{α_j}` over all weights in
each family. Thus `ρ` is the reciprocal of Paris–Kaminski's `h`. On the leftward ray
`s = -t + η i`, the numerator slope sum minus the denominator slope sum is `-κ`.
The sum of `b log |b|` over denominator slopes minus the corresponding sum over
numerator slopes is `log ρ`. Hence `hd` holds exactly when `κ > 0` or when
`κ = 0` and `Re w < log ρ`.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set

namespace TauCeti

-- The sign is positive for numerator factors and negative for reciprocal factors.
private noncomputable def gammaRayBound (L : List (ℂ × ℝ)) (r : ℝ) (p : ℂ × ℝ → ℝ)
    (t : ℝ) : ℝ :=
  Real.exp (r * ((L.map Prod.snd).sum * t * Real.log t +
    ((L.map (fun x => x.2 * Real.log x.2)).sum - (L.map Prod.snd).sum) * t +
    (L.map p).sum * Real.log t))

private theorem isBigO_Gamma_ray_list (L : List (ℂ × ℝ)) (r : ℝ)
    (f : ℂ × ℝ → ℝ → ℂ) (p : ℂ × ℝ → ℝ)
    (h : ∀ x ∈ L, f x =O[atTop] fun t =>
      Real.exp (r * (x.2 * t * Real.log t + x.2 * (Real.log x.2 - 1) * t + p x * Real.log t))) :
    (fun t => (L.map (f · t)).prod) =O[atTop] gammaRayBound L r p := by
  unfold gammaRayBound
  refine (IsBigO.listProd h).congr' EventuallyEq.rfl (Eventually.of_forall fun t => ?_)
  clear h
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, ← Real.exp_add]
    congr 1
    ring

-- Collect the two Stirling bounds and the Mellin exponential before testing decay.
private theorem integrableAtFilter_Gamma_ray_bound (N D : List (ℂ × ℝ)) (w : ℂ)
    (p : ℂ × ℝ → ℝ)
    (hd : (N.map Prod.snd).sum < (D.map Prod.snd).sum ∨
      (N.map Prod.snd).sum = (D.map Prod.snd).sum ∧
        w.re + (N.map (fun x => x.2 * Real.log x.2)).sum <
          (D.map (fun x => x.2 * Real.log x.2)).sum) :
    IntegrableAtFilter (fun t : ℝ =>
      gammaRayBound N 1 p t * gammaRayBound D (-1) p t * Real.exp (w.re * t)) atTop volume := by
  unfold gammaRayBound
  let A := (N.map Prod.snd).sum - (D.map Prod.snd).sum
  let B := w.re + (N.map (fun x => x.2 * Real.log x.2)).sum -
    (D.map (fun x => x.2 * Real.log x.2)).sum - A
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in atTop, A * Real.log t + B ≤ -(2 * ε) := by
    rcases hd with h | ⟨h, h'⟩
    · have ha : A < 0 := sub_neg.mpr h
      refine ⟨1, one_pos, ?_⟩
      filter_upwards [Real.tendsto_log_atTop.eventually
        (eventually_ge_atTop ((-(2 * 1) - B) / A))] with t ht
      linarith [(div_le_iff_of_neg ha).mp ht]
    · have ha : A = 0 := sub_eq_zero.mpr h
      have hb : B < 0 := by simpa [B, ha] using sub_neg.mpr h'
      exact ⟨-B / 2, half_pos (neg_pos.mpr hb), Eventually.of_forall fun t => by rw [ha]; linarith⟩
  obtain ⟨ε, hε, hε'⟩ := hex
  refine Asymptotics.IsBigO.integrableAtFilter (g := fun t => Real.exp (-ε * t))
    (.of_bound' ?_) ⟨univ, univ_mem, by fun_prop⟩
    ⟨Ioi 0, Ioi_mem_atTop _, integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) _⟩
  filter_upwards [hε', ((Real.isLittleO_log_id_atTop.const_mul_left
    ((N.map p).sum - (D.map p).sum)).bound hε), eventually_ge_atTop 0] with t ht hl ht0
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg ht0] at hl
  simp only [← Real.exp_add, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  dsimp [B, A] at ht
  linarith only [mul_le_mul_of_nonneg_right ht ht0, (le_abs_self _).trans hl]

/-- Absolute integrability on `[c, ∞)` of an exponential times a ratio of Gamma products.
It suffices that the sum of numerator slopes be smaller than the sum of denominator slopes, or
equal with strictly negative net linear growth. Only numerator arguments have to
avoid nonpositive integers. -/
theorem _root_.List.integrableOn_prod_Gamma_mul_prod_inv_Gamma_mul_cexp
    (N D : List (ℂ × ℝ)) (w : ℂ) (c : ℝ)
    (hp : ∀ x ∈ N, ∀ t ∈ Ici c, ∀ n : ℕ, x.1 + x.2 * (t : ℂ) ≠ -n)
    (hd : (N.map Prod.snd).sum < (D.map Prod.snd).sum ∨
      (N.map Prod.snd).sum = (D.map Prod.snd).sum ∧
        w.re + (N.map (fun x => x.2 * Real.log x.2)).sum <
          (D.map (fun x => x.2 * Real.log x.2)).sum) :
    IntegrableOn (fun t : ℝ =>
      (N.map (fun x => Gamma (x.1 + x.2 * (t : ℂ)))).prod *
      (D.map (fun x => (Gamma (x.1 + x.2 * (t : ℂ)))⁻¹)).prod * cexp (w * t)) (Ici c) := by
  let p := fun x : ℂ × ℝ => if x.2 = 0 then (0 : ℝ) else x.1.re - 1 / 2
  have hn := isBigO_Gamma_ray_list N 1 (fun x t => Gamma (x.1 + x.2 * (t : ℂ))) p (by
    intro x hx
    by_cases h : x.2 = 0
    · simp [p, h, isBoundedUnder_const]
    simpa only [one_mul, p, ite_eq_right h] using
      (isTheta_Gamma_add_mul_ofReal h (fun h' =>
        im_ne_zero_of_forall_add_mul_ofReal_ne_neg_natCast h' (hp x hx))).1)
  have he := isBigO_Gamma_ray_list D (-1) (fun x t => (Gamma (x.1 + x.2 * (t : ℂ)))⁻¹) p (by
    intro x _
    by_cases h : x.2 = 0
    · simp [p, h, isBoundedUnder_const]
    simpa only [neg_one_mul, p, ite_eq_right h] using isBigO_inv_Gamma_add_mul_ofReal x.1 h)
  have hw : (fun t : ℝ => cexp (w * t)) =O[atTop] fun t => Real.exp (w.re * t) :=
    isBigO_of_le _ fun t => by simp [norm_exp, mul_re]
  have hc : ContinuousOn (fun t : ℝ =>
      (N.map (fun x => Gamma (x.1 + x.2 * (t : ℂ)))).prod *
      (D.map (fun x => (Gamma (x.1 + x.2 * (t : ℂ)))⁻¹)).prod * cexp (w * t)) (Ici c) := by
    refine ContinuousOn.mul (ContinuousOn.mul (continuousOn_list_prod N ?_)
      (continuousOn_list_prod D ?_)) (by fun_prop)
    · intro x hx t ht
      exact ((continuousAt_Gamma _ (hp x hx t ht)).comp
        (f := fun t : ℝ => x.1 + x.2 * (t : ℂ)) (by fun_prop)).continuousWithinAt
    · intro x _
      exact (differentiable_one_div_Gamma.continuous.comp
        (f := fun t : ℝ => x.1 + x.2 * (t : ℂ)) (by fun_prop)).continuousOn
  apply (hc.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
    ((hn.mul he).mul hw)
  exact integrableAtFilter_Gamma_ray_bound N D w p hd

end TauCeti
