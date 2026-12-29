/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.FoxH.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Ray

/-!
# The Fox `H` integrand on horizontal rays

The integrand `K(s) e^{-s w}` of a Fox `H`-function decays along the horizontal rays
`s = x + η i`, `x → -∞`, when `κ > 0`, or when `κ = 0` and `Re w < log ρ`, and along the rays
`x → +∞` when `κ < 0`, or when `κ = 0` and `Re w > log ρ`. Here `κ` is
`TauCeti.FoxHParams.kappa` and `ρ` is `TauCeti.FoxHParams.radius`. The decay is fast enough for
absolute integrability on every such ray that meets no pole. This is what allows a contour of the
`H`-function to be bent into a loop around the left or the right poles, and the integral to be
expanded into the corresponding series of residues. With `z = e^w`, the condition on `w` for
`κ = 0` reads `|z| < ρ`, respectively `|z| > ρ`.

Only poles on the ray itself are excluded: other poles of the same height, beyond the end point of
the ray, are allowed.

## Main results

* `TauCeti.FoxHParams.log_radius`: `log ρ = ∑ β_j log β_j - ∑ α_j log α_j`.
* `TauCeti.FoxHParams.integrableOn_foxHIntegrand_ray`: integrability on rays to `-∞`.
* `TauCeti.FoxHParams.integrableOn_foxHIntegrand_ray_Ici`: integrability on rays to `+∞`.

## References

* R. B. Paris, D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University Press,
  2001, §2.4, (2.4.5), p. 65, Lemma 2.5 (Rule 2), p. 66, and p. 67 for the direction of the loops.
* A. P. Prudnikov, Yu. A. Brychkov, O. I. Marichev, *Integrals and Series*, vol. 3, Gordon and
  Breach, 1990, 8.2.1.1, p. 617, for the Meijer `G`-function.
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

namespace FoxHParams

variable (P : FoxHParams)

/-- The logarithm of the radius `ρ = ∏ β_j^{β_j} / ∏ α_j^{α_j}`. -/
theorem log_radius :
    Real.log P.radius = ((P.bTop ++ P.bBot).map fun x => x.2 * Real.log x.2).sum -
      ((P.aTop ++ P.aBot).map fun x => x.2 * Real.log x.2).sum := by
  have h (l : List (ℂ × ℝ)) (hl : ∀ x ∈ l, 0 < x.2) :
      (l.map fun x => x.2 ^ x.2).prod ≠ 0 ∧
        Real.log (l.map fun x => x.2 ^ x.2).prod = (l.map fun x => x.2 * Real.log x.2).sum := by
    have h0 : ∀ r ∈ l.map fun x => x.2 ^ x.2, r ≠ 0 := by
      simpa using fun a b hx => (Real.rpow_pos_of_pos (hl (a, b) hx) b).ne'
    refine ⟨List.prod_ne_zero fun h => h0 0 h rfl, ?_⟩
    rw [Real.log_list_prod h0, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x hx => Real.log_rpow (hl x hx) _)
  have hb := h (P.bTop ++ P.bBot) fun x hx => P.pos x (by simp at hx ⊢; tauto)
  have ha := h (P.aTop ++ P.aBot) fun x hx => P.pos x (by simp at hx ⊢; tauto)
  rw [radius_def, Real.log_div hb.1 ha.1, hb.2, ha.2]

/-- The sum `∑ x log x` over the weights of a list, multiplied by a common factor. -/
private theorem sum_map_mul_log_mul (l : List (ℂ × ℝ)) (δ : ℝ) :
    (l.map fun x => δ * x.2 * Real.log (δ * x.2)).sum =
      δ * ((l.map fun x => x.2 * Real.log x.2).sum + Real.log δ * (l.map Prod.snd).sum) := by
  rw [← List.sum_map_mul_left, ← List.sum_map_add, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  rcases eq_or_ne x.2 0 with hx | hx
  · simp [hx]
  rw [Real.log_mul hδ hx]
  ring

/-- Integrability on the ray `s = ε t + η i`, `t ≥ c`. It is used for `ε = ±1`. -/
private theorem integrableOn_foxHIntegrand_mul_add {ε : ℝ} {w : ℂ}
    (hw : ε * P.kappa < 0 ∨ P.kappa = 0 ∧ ε * (Real.log P.radius - w.re) < 0) {η c : ℝ}
    (hη : ∀ t : ℝ, c ≤ t → ((ε * t : ℝ) + η * I : ℂ) ∉ P.leftPoles ∪ P.rightPoles) :
    IntegrableOn (fun t : ℝ => P.foxHIntegrand w ((ε * t : ℝ) + η * I)) (Ici c) := by
  -- The heights go into the shifts of the numerator list `N` and the denominator list `D`.
  let N := P.bTop.map (fun x => (x.1 + x.2 * (η * I), ε * x.2)) ++
    P.aTop.map (fun x => (1 - x.1 - x.2 * (η * I), -ε * x.2))
  let D := P.bBot.map (fun x => (1 - x.1 - x.2 * (η * I), -ε * x.2)) ++
    P.aBot.map (fun x => (x.1 + x.2 * (η * I), ε * x.2))
  have hslope : (N.map Prod.snd).sum - (D.map Prod.snd).sum = ε * P.kappa := by
    simp only [N, D, kappa_def, List.map_append, List.map_map, List.sum_append, Function.comp_def,
      List.sum_map_mul_left]
    ring
  have hrate : (N.map fun x => x.2 * Real.log x.2).sum - (D.map fun x => x.2 * Real.log x.2).sum =
      ε * (Real.log P.radius + Real.log ε * P.kappa) := by
    simp only [N, D, log_radius, kappa_def, List.map_append, List.map_map, List.sum_append,
      Function.comp_def, sum_map_mul_log_mul, Real.log_neg_eq_log]
    ring
  have key := List.integrableOn_prod_Gamma_mul_prod_inv_Gamma_mul_cexp N D (-(ε * w)) c
    (fun x hx t ht k hk => hη t ht ?_) ?_
  · refine (key.const_mul (cexp (-(η * I * w)))).congr (.of_forall fun t => ?_)
    simp only [N, D, foxHIntegrand_def, foxHKernel_def, List.map_append, List.map_map,
      List.prod_append, Function.comp_def]
    have h1 (x : ℂ × ℝ) : x.1 + x.2 * (η * I) + ((ε * x.2 : ℝ) : ℂ) * t =
        x.1 + x.2 * ((ε * t : ℝ) + η * I) := by push_cast; ring
    have h2 (x : ℂ × ℝ) : 1 - x.1 - x.2 * (η * I) + ((-ε * x.2 : ℝ) : ℂ) * t =
        1 - x.1 - x.2 * ((ε * t : ℝ) + η * I) := by push_cast; ring
    have h3 : cexp (-(((ε * t : ℝ) + η * I) * w)) =
        cexp (-(η * I * w)) * cexp (-(ε * w) * t) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    simp only [h1, h2, h3]
    ring
  · rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    · refine .inl (mem_leftPoles_iff_exists_eq_neg_natCast.2 ⟨y, hy, k, ?_⟩)
      rw [← hk]; push_cast; ring
    · refine .inr (mem_rightPoles_iff_exists_eq_neg_natCast.2 ⟨y, hy, k, ?_⟩)
      rw [← hk]; push_cast; ring
  · rw [neg_re, re_ofReal_mul]
    refine hw.imp (fun h => ?_) fun ⟨h0, h⟩ => ⟨?_, ?_⟩
    · linarith
    · rw [h0, mul_zero] at hslope
      linarith
    · rw [h0, mul_zero, add_zero] at hrate
      linarith

variable {P}

/-- **Integrability on rays to the left.** If `κ > 0`, or `κ = 0` and `Re w < log ρ`, then the
integrand `K(s) e^{-s w}` is integrable on the ray `s = x + η i`, `x ≤ σ`, provided that the ray
meets no pole. -/
theorem integrableOn_foxHIntegrand_ray {w : ℂ}
    (hw : 0 < P.kappa ∨ P.kappa = 0 ∧ w.re < Real.log P.radius) {η σ : ℝ}
    (hη : ∀ p ∈ P.leftPoles ∪ P.rightPoles, p.re ≤ σ → p.im ≠ η) :
    IntegrableOn (fun x : ℝ => P.foxHIntegrand w (x + η * I)) (Iic σ) := by
  have h := P.integrableOn_foxHIntegrand_mul_add (ε := -1) (w := w) (η := η)
    (c := -σ) (hw.imp (by intro h; linarith) (And.imp_right (by intro h; linarith)))
    fun t ht hp => hη _ hp (by simp; linarith) (by simp)
  simpa using h.comp_neg_Iic

/-- **Integrability on rays to the right.** If `κ < 0`, or `κ = 0` and `Re w > log ρ`, then the
integrand `K(s) e^{-s w}` is integrable on the ray `s = x + η i`, `x ≥ σ`, provided that the ray
meets no pole. -/
theorem integrableOn_foxHIntegrand_ray_Ici {w : ℂ}
    (hw : P.kappa < 0 ∨ P.kappa = 0 ∧ Real.log P.radius < w.re) {η σ : ℝ}
    (hη : ∀ p ∈ P.leftPoles ∪ P.rightPoles, σ ≤ p.re → p.im ≠ η) :
    IntegrableOn (fun x : ℝ => P.foxHIntegrand w (x + η * I)) (Ici σ) := by
  simpa using P.integrableOn_foxHIntegrand_mul_add (ε := 1) (w := w) (η := η)
    (c := σ) (hw.imp (by intro h; linarith) (And.imp_right (by intro h; linarith)))
    fun t ht hp => hη _ hp (by simpa using ht) (by simp)

end FoxHParams

end TauCeti
