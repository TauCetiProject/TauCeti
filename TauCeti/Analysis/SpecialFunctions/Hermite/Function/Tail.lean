/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Dilation
public import TauCeti.MeasureTheory.Function.L2Space.HalfLineTranslate
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# Ladder sums of Hermite functions on a half-line

The Hermite functions `φₖ` dilated by `c > 0` satisfy the ladder relation
`φₖ' = rₖ φₖ₋₁ - rₖ₊₁ φₖ₊₁` with `rₖ = c √(k / 2)`. Their translates `t ↦ φₖ(· + t)` in `L²(0, ∞)`
and their primitives satisfy the same relation. For two sequences of curves `aₖ`, `bₖ` with this
ladder relation and a continuous bilinear map `B`, the derivative of `∑_{k < n} B(aₖ, bₖ)`
telescopes to `-rₙ (B(aₙ₋₁, bₙ) + B(aₙ, bₙ₋₁))`, so that if the sum vanishes at `∞` then

`∑_{k < n} B(aₖ(s), bₖ(s)) = rₙ ∫ₛ^∞ (B(aₙ₋₁(t), bₙ(t)) + B(aₙ(t), bₙ₋₁(t))) dt`.

For `aₖ = bₖ` the translates and `B` the rank-one operators this is the Christoffel–Darboux formula
for the projection onto the first `n` Hermite functions, restricted to a half-line.

## Main results

* `TauCeti.superexponentialDecay_dilatedHermiteFunction`: the Hermite functions decay
  superexponentially.
* `TauCeti.sum_apply_eq_smul_integral_Ioi_of_ladder`: the ladder sum of two sequences of curves.
* `TauCeti.hasDerivAt_tailTranslate_dilatedHermiteFunction`,
  `TauCeti.hasDerivAt_integral_Ioi_dilatedHermiteFunction`: the ladder relation of the translates
  and of the tail integrals of the Hermite functions.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-! ### Ladder sums -/

section Ladder

variable {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℕ → ℝ → V} {b : ℕ → ℝ → W}
  {r : ℕ → ℝ}

/-- The derivative of a ladder sum telescopes. -/
theorem hasDerivAt_sum_apply_of_ladder (B : V →L[ℝ] W →L[ℝ] F) (hr : r 0 = 0)
    (ha : ∀ k t, HasDerivAt (a k) (r k • a (k - 1) t - r (k + 1) • a (k + 1) t) t)
    (hb : ∀ k t, HasDerivAt (b k) (r k • b (k - 1) t - r (k + 1) • b (k + 1) t) t) (n : ℕ)
    (t : ℝ) :
    HasDerivAt (fun t ↦ ∑ k ∈ Finset.range n, B (a k t) (b k t))
      (-(r n • (B (a (n - 1) t) (b n t) + B (a n t) (b (n - 1) t)))) t := by
  induction n with
  | zero => simpa [hr] using hasDerivAt_const t (0 : F)
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    refine (ih.fun_add ((B.hasFDerivAt.comp_hasDerivAt t (ha n t)).clm_apply (hb n t))).congr_deriv
      ?_
    simp only [Nat.add_sub_cancel, map_sub, map_smul, Function.comp_apply, sub_apply, smul_apply,
      smul_add]
    abel

/-- **Ladder sums.** If two sequences of curves satisfy the ladder relation
`aₖ' = rₖ aₖ₋₁ - rₖ₊₁ aₖ₊₁` with `r₀ = 0`, and `∑_{k < n} B(aₖ, bₖ)` tends to `0` at `∞`, then its
value at `s` is `rₙ ∫ₛ^∞ (B(aₙ₋₁, bₙ) + B(aₙ, bₙ₋₁))`. -/
theorem sum_apply_eq_smul_integral_Ioi_of_ladder [CompleteSpace F] (B : V →L[ℝ] W →L[ℝ] F)
    (hr : r 0 = 0)
    (ha : ∀ k t, HasDerivAt (a k) (r k • a (k - 1) t - r (k + 1) • a (k + 1) t) t)
    (hb : ∀ k t, HasDerivAt (b k) (r k • b (k - 1) t - r (k + 1) • b (k + 1) t) t) {n : ℕ} {s : ℝ}
    (hi : IntegrableOn (fun t ↦ B (a (n - 1) t) (b n t) + B (a n t) (b (n - 1) t)) (Ioi s))
    (h0 : ∀ k, Tendsto (fun t ↦ B (a k t) (b k t)) atTop (𝓝 0)) :
    ∑ k ∈ Finset.range n, B (a k s) (b k s) =
      r n • ∫ t in Ioi s, (B (a (n - 1) t) (b n t) + B (a n t) (b (n - 1) t)) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s)
    (fun t _ ↦ hasDerivAt_sum_apply_of_ladder B hr ha hb n t) (hi.smul (r n)).neg
    (by simpa using tendsto_finsetSum (Finset.range n) fun k _ ↦ h0 k)
  rw [integral_neg, integral_smul, zero_sub, neg_inj] at h
  exact h.symm

end Ladder

/-! ### Decay of the Hermite functions -/

/-- The Hermite functions decay superexponentially. -/
theorem superexponentialDecay_hermiteFunction (n : ℕ) :
    SuperexponentialDecay (hermiteFunction n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · have h : SuperexponentialDecay fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) := by
        refine .intro (by fun_prop) fun k ↦ .of_bound (Real.exp (k ^ 2 / 2)) (.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x - k)])
      refine h.of_isBigO (continuous_hermiteFunction 0) ?_
      have h0 : hermiteFunction 0 = fun x ↦ (√(√Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
        funext x
        rw [hermiteFunction_zero, div_eq_inv_mul]
      rw [h0]
      exact isBigO_const_mul_self _ _ _
    · have hn : √(((n : ℝ) + 1) / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have h : hermiteFunction (n + 1) = fun x ↦ (√(((n : ℝ) + 1) / 2))⁻¹ •
          (x • hermiteFunction n x - √((n : ℝ) / 2) • hermiteFunction (n - 1) x) := by
        funext x
        simp only [smul_eq_mul]
        rw [mul_hermiteFunction, eq_inv_mul_iff_mul_eq₀ hn]
        ring
      rw [h]
      exact ((ih n (by omega)).id_smul.sub ((ih (n - 1) (by omega)).const_smul _)).const_smul _

variable {c : ℝ}

/-- The dilated Hermite functions decay superexponentially. -/
theorem superexponentialDecay_dilatedHermiteFunction (hc : 0 < c) (k : ℕ) :
    SuperexponentialDecay (dilatedHermiteFunction c k) := by
  rw [funext (dilatedHermiteFunction_def c k)]
  exact ((superexponentialDecay_hermiteFunction k).comp_const_mul hc).const_smul √c

/-! ### Curves with the ladder relation of the Hermite functions -/

/-- The ladder relation of the translates `t ↦ φₖ(· + t)` in `L²(0, ∞)`. -/
theorem hasDerivAt_tailTranslate_dilatedHermiteFunction (hc : 0 < c) (k : ℕ) (t : ℝ) :
    HasDerivAt (tailTranslate (dilatedHermiteFunction c k))
      ((c * √((k : ℝ) / 2)) • tailTranslate (dilatedHermiteFunction c (k - 1)) t -
        (c * √(((k + 1 : ℕ) : ℝ) / 2)) • tailTranslate (dilatedHermiteFunction c (k + 1)) t) t := by
  have h (j : ℕ) := superexponentialDecay_dilatedHermiteFunction hc j
  have h' (a : ℝ) (j : ℕ) : SuperexponentialDecay fun x ↦ a * dilatedHermiteFunction c j x :=
    (h j).const_smul a
  refine ((h k).hasDerivAt_tailTranslate ((h' (c * √((k : ℝ) / 2)) (k - 1)).sub
    (h' (c * √(((k + 1 : ℕ) : ℝ) / 2)) (k + 1))) (fun x ↦ ?_) t).congr_deriv ?_
  · simpa using hasDerivAt_dilatedHermiteFunction c k x
  · rw [(h' _ _).tailTranslate_sub (h' _ _), (h _).tailTranslate_const_mul,
      (h _).tailTranslate_const_mul]

/-- The ladder relation of the tail integrals `t ↦ ∫ₜ^∞ φₖ`. -/
theorem hasDerivAt_integral_Ioi_dilatedHermiteFunction (hc : 0 < c) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in Ioi t, dilatedHermiteFunction c k x)
      ((c * √((k : ℝ) / 2)) • (∫ x in Ioi t, dilatedHermiteFunction c (k - 1) x) -
        (c * √(((k + 1 : ℕ) : ℝ) / 2)) • ∫ x in Ioi t, dilatedHermiteFunction c (k + 1) x) t := by
  have hi (j : ℕ) := (integrable_dilatedHermiteFunction c j)
  refine ((superexponentialDecay_dilatedHermiteFunction hc k).hasDerivAt_integral_Ioi
    t).congr_deriv ?_
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t)
    (fun x _ ↦ hasDerivAt_dilatedHermiteFunction c k x)
    (((hi _).const_mul _).sub ((hi _).const_mul _)).integrableOn
    (superexponentialDecay_dilatedHermiteFunction hc k).tendsto_zero
  rw [integral_sub ((hi _).const_mul _).integrableOn ((hi _).const_mul _).integrableOn,
    integral_const_mul, integral_const_mul, zero_sub] at h
  simpa using h.symm

/-- The integrals `∫ φₖ` over the line satisfy the ladder relation of a constant curve. -/
theorem mul_integral_dilatedHermiteFunction_pred (c : ℝ) (k : ℕ) :
    c * √((k : ℝ) / 2) * ∫ x, dilatedHermiteFunction c (k - 1) x =
      c * √(((k + 1 : ℕ) : ℝ) / 2) * ∫ x, dilatedHermiteFunction c (k + 1) x := by
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (hasDerivAt_dilatedHermiteFunction c k)
    (((integrable_dilatedHermiteFunction c (k - 1)).const_mul (c * √((k : ℝ) / 2))).sub
      ((integrable_dilatedHermiteFunction c (k + 1)).const_mul (c * √(((k : ℝ) + 1) / 2))))
    (integrable_dilatedHermiteFunction c k)
  rw [integral_sub ((integrable_dilatedHermiteFunction c _).const_mul _)
    ((integrable_dilatedHermiteFunction c _).const_mul _), integral_const_mul,
    integral_const_mul, sub_eq_zero] at h
  exact_mod_cast h

end TauCeti
