/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.SpecialFunctions.Airy.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Convolution
import TauCeti.Analysis.ODE.Gronwall.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Airy.Mellin
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The square of `Ai` as an integral of `Ai`, and its Mellin transform

For every real `x`,
`Ai(x) ^ 2 = 2 ^ (2 / 3) / π * ∫₀^∞ Ai(2 ^ (2 / 3) (x + t ^ 2)) dt`,
and for `Re α > 0` (DLMF 9.11.15)
`∫₀^∞ t ^ (α - 1) Ai(t) ^ 2 dt = 2 Γ(α) / (√π 12 ^ ((2 α + 5) / 6) Γ(α / 3 + 5 / 6))`.

## Main results

* `TauCeti.integrable_airyAi_mul_add_sq`: the integral in the first formula converges absolutely.
* `TauCeti.airyAi_sq_eq_integral`: the first formula.
* `TauCeti.hasMellin_airyAi_sq`, `TauCeti.airyAi_sq_mellin`: the second formula, with absolute
  convergence of the integral.

## Implementation notes

Let `c = 2 ^ (2 / 3)`, so that `c ^ 3 = 4`, and let `F(x)` be the integral in the first formula.
Differentiation under the integral sign and one integration by parts in `t` show that `F` solves
`w''' = 4 x w' + 2 w`, as `Ai ^ 2` does. The difference `w = c F - π Ai ^ 2` tends to zero at `+∞`
with its derivatives, so its first integral `2 w w'' - w' ^ 2 - 4 x w ^ 2` vanishes. If also
`w(0) = 0`, then `w w'` is nondecreasing on `[0, ∞)` with value and limit zero, hence `w = 0`
there, and everywhere by uniqueness for the linear equation. The value `F(0)` is a Mellin transform
of `Ai`, and `w(0) = 0` follows from the duplication and reflection formulas for `Γ`.

For the second formula, the substitution `t ^ 2 = x (u - 1)` turns the first one into a Mellin
convolution of `(u - 1) ^ (-1 / 2)` on `(1, ∞)` with `Ai(c x)`. The two factors are Euler's Beta
integral and the Mellin transform of `Ai`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §9.11, <https://dlmf.nist.gov/9.11>.

The statements of the two formulas are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/Airy/SquareTools.lean` and
`DLMF/Airy/Products.lean`. The differentiation under the integral sign follows the first of these;
the identification with `Ai ^ 2` and the proof of the second formula are different.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Real Topology

namespace TauCeti

/-! ### Averages of rapidly decreasing functions over a parabola -/

/-- The continuous functions on `ℝ` that are `O(exp (-u / 2))` on every half-line `[a, ∞)`. -/
private structure HalfExpDecay (h : ℝ → ℝ) : Prop where
  continuous : Continuous h
  bound (a : ℝ) : ∃ K, 0 ≤ K ∧ ∀ u, a ≤ u → |h u| ≤ K * Real.exp (-u / 2)

private theorem HalfExpDecay.add {g h : ℝ → ℝ} (hg : HalfExpDecay g) (hh : HalfExpDecay h) :
    HalfExpDecay fun u ↦ g u + h u := by
  refine ⟨hg.continuous.add hh.continuous, fun a ↦ ?_⟩
  obtain ⟨K, hK, hgK⟩ := hg.bound a
  obtain ⟨L, hL, hhL⟩ := hh.bound a
  refine ⟨K + L, by positivity, fun u hu ↦ ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hgK u hu) (hhL u hu))

private theorem HalfExpDecay.tendsto {h : ℝ → ℝ} (hh : HalfExpDecay h) :
    Tendsto h atTop (𝓝 0) := by
  obtain ⟨K, -, hK⟩ := hh.bound 0
  have hlim : Tendsto (fun u : ℝ ↦ K * Real.exp (-u / 2)) atTop (𝓝 0) := by
    simpa [neg_div] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const two_pos)).const_mul K
  exact squeeze_zero_norm' ((eventually_ge_atTop 0).mono hK) hlim

/-- A function bounded by a multiple of `exp (-u)` on half-lines, and its product with `u`. -/
private theorem halfExpDecay_of_exp_neg {h : ℝ → ℝ} (hc : Continuous h)
    (hb : ∀ a, ∃ C, ∀ u, a ≤ u → |h u| ≤ C * Real.exp (-u)) :
    HalfExpDecay h ∧ HalfExpDecay fun u ↦ u * h u := by
  have key (a : ℝ) : ∃ K, 0 ≤ K ∧ ∀ u, a ≤ u → (1 + |u|) * |h u| ≤ K * Real.exp (-u / 2) := by
    obtain ⟨C, hC⟩ := hb a
    have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (hC a le_rfl)) (Real.exp_pos _)
    refine ⟨C * (2 * Real.exp |a|), by positivity, fun u hu ↦ ?_⟩
    have h1 : 1 + |u| ≤ 2 * Real.exp |a| * Real.exp (u / 2) := by
      have h2 : |u| / 2 ≤ |a| + u / 2 := by
        rcases abs_cases u with h | h <;> linarith [neg_abs_le a, abs_nonneg a]
      calc 1 + |u| ≤ 2 * Real.exp (|u| / 2) := by linarith [Real.add_one_le_exp (|u| / 2)]
        _ ≤ 2 * Real.exp (|a| + u / 2) := by gcongr
        _ = _ := by rw [Real.exp_add, mul_assoc]
    calc (1 + |u|) * |h u|
        ≤ 2 * Real.exp |a| * Real.exp (u / 2) * (C * Real.exp (-u)) := by gcongr; exact hC u hu
      _ = C * (2 * Real.exp |a|) * (Real.exp (u / 2) * Real.exp (-u)) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  refine ⟨⟨hc, fun a ↦ ?_⟩, ⟨continuous_id.mul hc, fun a ↦ ?_⟩⟩ <;>
    obtain ⟨K, hK, h⟩ := key a <;> refine ⟨K, hK, fun u hu ↦ le_trans ?_ (h u hu)⟩
  · exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [abs_nonneg u])
  · rw [abs_mul]
    gcongr
    linarith

section Average

variable {h h' : ℝ → ℝ} {c : ℝ}

/-- The Gaussian bound for `h (c * (x + t ^ 2))`, uniform in `x ≥ b`. -/
private theorem HalfExpDecay.exists_abs_comp_le (hh : HalfExpDecay h) (hc : 0 < c) (b : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ x, b ≤ x → ∀ t : ℝ, |h (c * (x + t ^ 2))| ≤
      K * Real.exp (-(c / 2) * x) * Real.exp (-(c / 2) * t ^ 2) := by
  obtain ⟨K, hK, hb⟩ := hh.bound (c * b)
  refine ⟨K, hK, fun x hx t ↦ (hb _ (by gcongr; nlinarith [sq_nonneg t])).trans_eq ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

private theorem HalfExpDecay.integrable (hh : HalfExpDecay h) (hc : 0 < c) (x : ℝ) :
    Integrable fun t : ℝ ↦ h (c * (x + t ^ 2)) := by
  obtain ⟨K, -, hK⟩ := hh.exists_abs_comp_le hc x
  have := hh.continuous
  exact ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul _).mono' (by fun_prop)
    (.of_forall fun t ↦ by simpa using hK x le_rfl t)

/-- Differentiation under the integral sign for `x ↦ ∫ t in Ioi 0, h (c * (x + t ^ 2))`. -/
private theorem HalfExpDecay.hasDerivAt_integral (hh : HalfExpDecay h) (hh' : HalfExpDecay h')
    (hd : ∀ u, HasDerivAt h (h' u) u) (hc : 0 < c) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ t in Ioi 0, h (c * (x + t ^ 2)))
      (c * ∫ t in Ioi 0, h' (c * (x₀ + t ^ 2))) x₀ := by
  obtain ⟨K, hK, hb⟩ := hh'.exists_abs_comp_le hc (x₀ - 1)
  have hcont := hh.continuous
  have hcont' := hh'.continuous
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F' := fun x t ↦ c * h' (c * (x + t ^ 2)))
    (bound := fun t ↦ c * (K * Real.exp (-(c / 2) * (x₀ - 1)) * Real.exp (-(c / 2) * t ^ 2)))
    (Ioi_mem_nhds (sub_one_lt x₀)) (.of_forall fun x ↦ ?_) (hh.integrable hc x₀).restrict
    ?_ (.of_forall fun t x (hx : x₀ - 1 < x) ↦ ?_)
    (((integrable_exp_neg_mul_sq (half_pos hc)).const_mul _).const_mul c).restrict
    (.of_forall fun t x _ ↦ ?_)).2
  · exact (by fun_prop : Continuous fun t : ℝ ↦ h (c * (x + t ^ 2))).aestronglyMeasurable
  · exact (by fun_prop : Continuous fun t : ℝ ↦ c * h' (c * (x₀ + t ^ 2))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc]
    refine mul_le_mul_of_nonneg_left ((hb x hx.le t).trans ?_) hc.le
    have : -(c / 2) * x ≤ -(c / 2) * (x₀ - 1) := by nlinarith
    gcongr
  · exact ((hd (c * (x + t ^ 2))).comp x
      (((hasDerivAt_id x).add_const (t ^ 2)).const_mul c)).congr_deriv (by ring)

/-- The averages `∫ t in Ioi 0, h (c * (x + t ^ 2))` decrease faster than any power of `x`. -/
private theorem HalfExpDecay.tendsto_pow_mul_integral (hh : HalfExpDecay h) (hc : 0 < c) (n : ℕ) :
    Tendsto (fun x ↦ x ^ n * ∫ t in Ioi 0, h (c * (x + t ^ 2))) atTop (𝓝 0) := by
  obtain ⟨K, -, hb⟩ := hh.exists_abs_comp_le hc 0
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n (c / 2) (half_pos hc)).mul_const
    (K * ∫ t in Ioi (0 : ℝ), Real.exp (-(c / 2) * t ^ 2))
  rw [zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with x hx
  have hI : ‖∫ t in Ioi 0, h (c * (x + t ^ 2))‖ ≤
      K * Real.exp (-(c / 2) * x) * ∫ t in Ioi (0 : ℝ), Real.exp (-(c / 2) * t ^ 2) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le
      ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul _).integrableOn
      (.of_forall fun t ↦ hb x hx t)
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hx, Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (by ring)

end Average

/-! ### Solutions of the product equation that decrease at infinity -/

/-- The quadratic first integral of `w''' = 4 x w' + 2 w` is zero for a solution `w` that
decreases at `+∞`, together with its derivatives. -/
private theorem first_integral_eq_zero {w w₁ w₂ : ℝ → ℝ} (h₀ : ∀ x, HasDerivAt w (w₁ x) x)
    (h₁ : ∀ x, HasDerivAt w₁ (w₂ x) x) (h₂ : ∀ x, HasDerivAt w₂ (4 * x * w₁ x + 2 * w x) x)
    (l₀ : Tendsto w atTop (𝓝 0)) (lx : Tendsto (fun x ↦ x * w x) atTop (𝓝 0))
    (l₁ : Tendsto w₁ atTop (𝓝 0)) (l₂ : Tendsto w₂ atTop (𝓝 0)) (x : ℝ) :
    2 * w x * w₂ x - w₁ x ^ 2 - 4 * (x * w x) * w x = 0 := by
  have hd (y : ℝ) : HasDerivAt
      (fun x ↦ 2 * w x * w₂ x - w₁ x ^ 2 - 4 * (x * w x) * w x) 0 y := by
    refine ((((h₀ y).const_mul 2).fun_mul (h₂ y)).fun_sub ((h₁ y).fun_pow 2)).fun_sub
      ((((hasDerivAt_id y).fun_mul (h₀ y)).const_mul 4).fun_mul (h₀ y)) |>.congr_deriv ?_
    simp only [id]
    ring
  have hlim : Tendsto (fun x ↦ 2 * w x * w₂ x - w₁ x ^ 2 - 4 * (x * w x) * w x) atTop (𝓝 0) := by
    simpa using (((l₀.const_mul 2).mul l₂).sub (l₁.pow 2)).sub ((lx.const_mul 4).mul l₀)
  have hconst := is_const_of_deriv_eq_zero (fun y ↦ (hd y).differentiableAt) fun y ↦ (hd y).deriv
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun y ↦ hconst x y) hlim

/-- A solution `w` of `w''' = 4 x w' + 2 w` on `ℝ` with `w 0 = 0` that decreases at `+∞`, together
with its derivatives, is zero. -/
private theorem eq_zero_of_product_equation {w w₁ w₂ : ℝ → ℝ} (h₀ : ∀ x, HasDerivAt w (w₁ x) x)
    (h₁ : ∀ x, HasDerivAt w₁ (w₂ x) x)
    (h₂ : ∀ x, HasDerivAt w₂ (4 * x * w₁ x + 2 * w x) x) (hw : w 0 = 0)
    (l₀ : Tendsto w atTop (𝓝 0)) (lx : Tendsto (fun x ↦ x * w x) atTop (𝓝 0))
    (l₁ : Tendsto w₁ atTop (𝓝 0)) (l₂ : Tendsto w₂ atTop (𝓝 0)) : w = 0 := by
  have hE := first_integral_eq_zero h₀ h₁ h₂ l₀ lx l₁ l₂
  -- Hence `w * w'` is monotone on `[0, ∞)`; it is zero at `0` and tends to zero.
  have hd (x : ℝ) : HasDerivAt (fun x ↦ w x * w₁ x) (w₁ x * w₁ x + w x * w₂ x) x :=
    (h₀ x).fun_mul (h₁ x)
  have hmono : MonotoneOn (fun x ↦ w x * w₁ x) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hd x).hasDerivWithinAt)
      fun x hx ↦ by
        rw [interior_Ici] at hx
        nlinarith [hE x, mul_nonneg (mem_Ioi.1 hx).le (sq_nonneg (w x)), sq_nonneg (w₁ x)]
  have hzero : ∀ x ∈ Ici (0 : ℝ), w x * w₁ x = 0 := fun x hx ↦ by
    refine le_antisymm ?_ (by simpa [hw] using hmono self_mem_Ici hx hx)
    refine ge_of_tendsto (by simpa using l₀.mul l₁) ?_
    filter_upwards [eventually_ge_atTop x] with y hy using hmono hx (mem_Ici.2 (hx.trans hy)) hy
  -- Hence `w ^ 2` is constant on `[0, ∞)`, with value `0`.
  have hw0 : ∀ x ∈ Ici (0 : ℝ), w x = 0 := fun x hx ↦ by
    have h := isPreconnected_Ici.eq_of_hasDerivWithinAt_zero (f := fun x ↦ w x ^ 2)
      (fun y hy ↦ (((h₀ y).fun_pow 2).congr_deriv (by
        simpa [mul_assoc] using hzero y hy)).hasDerivWithinAt) hx self_mem_Ici
    simpa [hw] using h
  -- The initial data at `1` are zero, and the linear equation has unique solutions.
  have e₀ : ∀ x ∈ Ioi (0 : ℝ), w₁ x = 0 := fun x hx ↦
    (h₀ x).unique ((hasDerivAt_const x 0).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ hw0 y (mem_Ioi.1 hy).le))
  have e₁ : ∀ x ∈ Ioi (0 : ℝ), w₂ x = 0 := fun x hx ↦
    (h₁ x).unique ((hasDerivAt_const x 0).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hx) e₀))
  have huniq := isOpen_univ.eqOn_of_hasDerivAt_mulVec isPreconnected_univ
    (M := fun x : ℝ ↦ !![0, 1, 0; 0, 0, 1; 2, 4 * x, 0]) (v := fun x ↦ ![w x, w₁ x, w₂ x]) (w := 0)
    (fun i j ↦ Continuous.continuousOn (by
      fin_cases i <;> fin_cases j <;>
        first | exact continuous_const | exact continuous_const_mul 4))
    (fun x _ ↦ hasDerivAt_pi.2 fun i ↦ by
      fin_cases i
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h₀ x
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h₁ x
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_comm] using h₂ x)
    (fun x _ ↦ by simp) (mem_univ 1)
    (by ext i; fin_cases i <;> simp [hw0 1 zero_le_one, e₀ 1 one_pos, e₁ 1 one_pos])
  exact funext fun x ↦ congrFun (huniq (mem_univ x)) 0

/-! ### The integral of `Ai` -/

/-- `Ai`, `Ai'` and their products with `u` decrease exponentially on half-lines. -/
private theorem halfExpDecay_airyAi :
    (HalfExpDecay Real.airyAi ∧ HalfExpDecay fun u ↦ u * Real.airyAi u) ∧
      HalfExpDecay (deriv Real.airyAi) ∧ HalfExpDecay fun u ↦ u * deriv Real.airyAi u := by
  refine ⟨halfExpDecay_of_exp_neg Real.differentiable_airyAi.continuous fun a ↦ ?_,
    halfExpDecay_of_exp_neg Real.differentiable_deriv_airyAi.continuous fun a ↦ ?_⟩ <;>
    obtain ⟨C, hC⟩ := Real.exists_abs_airyAi_le_mul_exp_neg a
  · exact ⟨C, fun u hu ↦ (hC u hu).1⟩
  · exact ⟨C, fun u hu ↦ (hC u hu).2⟩

/-- For `0 < c` and real `x`, the function `t ↦ Ai(c (x + t ^ 2))` is integrable on `ℝ`. -/
theorem integrable_airyAi_mul_add_sq {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Integrable fun t : ℝ ↦ Real.airyAi (c * (x + t ^ 2)) :=
  halfExpDecay_airyAi.1.1.integrable hc x

/-- Integration by parts in `t`: the integral over `(0, ∞)` of the derivative of
`t ↦ t * Ai(c * (x + t ^ 2))` is zero. -/
private theorem integral_airyAi_add_mul_deriv {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (∫ t in Ioi 0, Real.airyAi (c * (x + t ^ 2))) +
      2 * ∫ t in Ioi 0, c * (x + t ^ 2) * deriv Real.airyAi (c * (x + t ^ 2)) =
        2 * (c * x) * ∫ t in Ioi 0, deriv Real.airyAi (c * (x + t ^ 2)) := by
  obtain ⟨⟨hA, hmA⟩, hD, hmD⟩ := halfExpDecay_airyAi
  have iA := (hA.integrable hc x).integrableOn (s := Ioi 0)
  have iD := ((hD.integrable hc x).integrableOn (s := Ioi 0)).const_mul (2 * (c * x))
  have imD := ((hmD.integrable hc x).integrableOn (s := Ioi 0)).const_mul 2
  have hd (t : ℝ) : HasDerivAt (fun t ↦ t * Real.airyAi (c * (x + t ^ 2)))
      (Real.airyAi (c * (x + t ^ 2)) + 2 * (c * (x + t ^ 2) * deriv Real.airyAi (c * (x + t ^ 2))) -
        2 * (c * x) * deriv Real.airyAi (c * (x + t ^ 2))) t := by
    refine ((hasDerivAt_id t).fun_mul ((Real.differentiable_airyAi _).hasDerivAt.comp t
      (((hasDerivAt_pow 2 t).const_add x).const_mul c))).congr_deriv ?_
    simp only [id, Function.comp_apply]
    push_cast
    ring
  have hu : Tendsto (fun t : ℝ ↦ c * (x + t ^ 2)) atTop atTop :=
    (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)).const_mul_atTop hc
  -- The boundary term: `t ≤ 1 + t ^ 2 = 1 - x + u / c` with `u = c * (x + t ^ 2)`.
  have hlim : Tendsto (fun t ↦ t * Real.airyAi (c * (x + t ^ 2))) atTop (𝓝 0) := by
    have h := ((hA.tendsto.comp hu).const_mul (1 - x)).add ((hmA.tendsto.comp hu).const_mul c⁻¹)
    refine squeeze_zero_norm (fun t ↦ ?_) (by simpa using h.norm)
    have ht : (1 - x) * Real.airyAi (c * (x + t ^ 2)) +
        c⁻¹ * (c * (x + t ^ 2) * Real.airyAi (c * (x + t ^ 2))) =
          (1 + t ^ 2) * Real.airyAi (c * (x + t ^ 2)) := by
      field_simp
      ring
    simp only [ht, norm_mul, abs_mul, ← Real.norm_eq_abs]
    gcongr
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (t + 1)], by nlinarith [sq_nonneg (t - 1)]⟩
  have hiA : Integrable (fun t ↦ Real.airyAi (c * (x + t ^ 2)) +
      2 * (c * (x + t ^ 2) * deriv Real.airyAi (c * (x + t ^ 2)))) (volume.restrict (Ioi 0)) :=
    iA.add imD
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t) (hiA.sub iD) hlim
  rw [integral_sub hiA iD, integral_add iA imD, integral_const_mul, integral_const_mul] at h
  linarith

/-- The value at `x = 0`, from the Mellin transform of `Ai` at `1 / 2`. -/
private theorem two_rpow_mul_integral_airyAi_sq :
    2 ^ (2 / 3 : ℝ) * ∫ t in Ioi 0, Real.airyAi (2 ^ (2 / 3 : ℝ) * (0 + t ^ 2)) =
      π * Real.airyAi 0 ^ 2 := by
  have hcc : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 ^ (2 / 3 : ℝ)) ^ (-(1 / 2) : ℝ) = 2 ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    norm_num
  set c : ℝ := 2 ^ (2 / 3 : ℝ)
  have hc : 0 < c := by positivity
  -- The Mellin transform of `Ai`, after the substitution `t ↦ t ^ 2 * c`.
  have hM := (((hasMellin_airyAi (α := 1 / 2) (by norm_num)).comp_mul_right hc).comp_sq (s := 1)).2
  have hV : Complex.Gamma (1 / 2) /
      (3 ^ ((1 / 2 + 2) / 3 : ℂ) * Complex.Gamma (1 / 2 / 3 + 2 / 3)) =
      ((√π / (3 ^ (5 / 6 : ℝ) * Real.Gamma (5 / 6)) : ℝ) : ℂ) := by
    rw [← Real.Gamma_one_half_eq]
    push_cast [Complex.ofReal_cpow zero_le_three, ← Complex.Gamma_ofReal]
    norm_num
  have hI : ∫ t in Ioi 0, Real.airyAi (c * (0 + t ^ 2)) =
      2⁻¹ * (c ^ (-(1 / 2) : ℝ) * (√π / (3 ^ (5 / 6 : ℝ) * Real.Gamma (5 / 6)))) := by
    apply Complex.ofReal_injective
    rw [hV, mellin] at hM
    rw [← integral_complex_ofReal]
    push_cast [Complex.ofReal_cpow hc.le] at hM ⊢
    simpa [mul_comm _ (c : ℂ)] using hM
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 3)
  norm_num at hdup
  have hrefl := Real.Gamma_one_third_mul_Gamma_two_thirds
  have h3 : ((3 : ℝ) ^ (-2 / 3 : ℝ)) ^ 2 * (3 ^ (5 / 6 : ℝ) * √3) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add three_pos, ← Real.rpow_mul_natCast zero_le_three,
      ← Real.rpow_add three_pos]
    norm_num
  have hG₂ := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  have hG₅ := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 6)).ne'
  have e₁ : (2 : ℝ) ^ (1 / 3 : ℝ) * √π =
      Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (2 / 3) := by
    rw [eq_div_iff hG₂, hdup]
    ring
  have e₂ : Real.Gamma (1 / 3) = 2 * π / √3 / Real.Gamma (2 / 3) := by rw [eq_div_iff hG₂, hrefl]
  rw [hI, realAiryAi_zero, div_pow, eq_one_div_of_mul_eq_one_left h3]
  calc _ = c * c ^ (-(1 / 2) : ℝ) * √π / (2 * 3 ^ (5 / 6 : ℝ) * Real.Gamma (5 / 6)) := by ring
    _ = _ := by
      rw [hcc, e₁, e₂]
      field_simp

/-- For every real `x`, `Ai(x) ^ 2 = 2 ^ (2 / 3) / π * ∫ t in (0, ∞), Ai(2 ^ (2 / 3) (x + t ^ 2))`.
The integral converges absolutely, by `TauCeti.integrable_airyAi_mul_add_sq`. -/
theorem airyAi_sq_eq_integral (x : ℝ) :
    Real.airyAi x ^ 2 = 2 ^ (2 / 3 : ℝ) / π *
      ∫ t in Ioi (0 : ℝ), Real.airyAi (2 ^ (2 / 3 : ℝ) * (x + t ^ 2)) := by
  have h0 := two_rpow_mul_integral_airyAi_sq
  have hc3 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 := by
    rw [← Real.rpow_mul_natCast zero_le_two]
    norm_num
  set c : ℝ := 2 ^ (2 / 3 : ℝ)
  have hc : 0 < c := by positivity
  obtain ⟨⟨hA, hmA⟩, hD, hmD⟩ := halfExpDecay_airyAi
  have hA' (u : ℝ) : HasDerivAt Real.airyAi (deriv Real.airyAi u) u :=
    (Real.differentiable_airyAi u).hasDerivAt
  have hD' := Real.hasDerivAt_deriv_airyAi
  have hmA' (u : ℝ) : HasDerivAt (fun u ↦ u * Real.airyAi u)
      (Real.airyAi u + u * deriv Real.airyAi u) u := by
    simpa using (hasDerivAt_id u).fun_mul (hA' u)
  have lA := Real.tendsto_airyAi_atTop
  have lD := Real.tendsto_deriv_airyAi_atTop
  have key := eq_zero_of_product_equation
    (w := fun x ↦ c * (∫ t in Ioi 0, Real.airyAi (c * (x + t ^ 2))) - π * Real.airyAi x ^ 2)
    (w₁ := fun x ↦ c ^ 2 * (∫ t in Ioi 0, deriv Real.airyAi (c * (x + t ^ 2))) -
      π * (2 * Real.airyAi x * deriv Real.airyAi x))
    (w₂ := fun x ↦ c ^ 3 * (∫ t in Ioi 0, c * (x + t ^ 2) * Real.airyAi (c * (x + t ^ 2))) -
      π * (2 * deriv Real.airyAi x ^ 2 + 2 * (x * Real.airyAi x) * Real.airyAi x))
    (fun x ↦ (((hA.hasDerivAt_integral hD hA' hc x).const_mul c).fun_sub
      (((hA' x).fun_pow 2).const_mul π)).congr_deriv (by push_cast; ring))
    (fun x ↦ (((hD.hasDerivAt_integral hmA hD' hc x).const_mul (c ^ 2)).fun_sub
      ((((hA' x).const_mul 2).fun_mul (hD' x)).const_mul π)).congr_deriv (by ring))
    (fun x ↦ (((hmA.hasDerivAt_integral (hA.add hmD) hmA' hc x).const_mul (c ^ 3)).fun_sub
      (((((hD' x).fun_pow 2).const_mul 2).fun_add
        (((hmA' x).const_mul 2).fun_mul (hA' x))).const_mul π)).congr_deriv (by
      rw [integral_add (hA.integrable hc x).integrableOn (hmD.integrable hc x).integrableOn]
      push_cast
      linear_combination 2 * c * integral_airyAi_add_mul_deriv hc x +
        c * ((∫ t in Ioi 0, Real.airyAi (c * (x + t ^ 2))) +
          ∫ t in Ioi 0, c * (x + t ^ 2) * deriv Real.airyAi (c * (x + t ^ 2))) * hc3))
    (by linarith)
    (by simpa using ((hA.tendsto_pow_mul_integral hc 0).const_mul c).sub ((lA.pow 2).const_mul π))
    (by simpa [mul_sub, mul_assoc, mul_left_comm _ c, mul_left_comm _ π, ← sq] using
      ((hA.tendsto_pow_mul_integral hc 1).const_mul c).sub ((hmA.tendsto.mul lA).const_mul π))
    (by simpa using ((hD.tendsto_pow_mul_integral hc 0).const_mul (c ^ 2)).sub
          (((lA.const_mul 2).mul lD).const_mul π))
    (by simpa using ((hmA.tendsto_pow_mul_integral hc 0).const_mul (c ^ 3)).sub
          ((((lD.pow 2).const_mul 2).add ((hmA.tendsto.const_mul 2).mul lA)).const_mul π))
  have hx := congrFun key x
  simp only [Pi.zero_apply] at hx
  field_simp
  linarith

/-! ### The Mellin transform of `Ai²` -/

/-- The kernel `(u - 1) ^ (-1 / 2)` on `(1, ∞)`, extended by zero. -/
private noncomputable def weylHalfKernel : ℝ → ℂ :=
  (Ioi 1).indicator fun u : ℝ ↦ ((u - 1 : ℝ) : ℂ) ^ (1 / 2 - 1 : ℂ)

/-- Integration against `weylHalfKernel` is a Mellin transform at `1 / 2`, after `u = t + 1`. -/
private theorem integral_weylHalfKernel_mul (g : ℝ → ℂ) :
    ∫ u in Ioi 0, weylHalfKernel u * g u = mellin (fun t ↦ g (t + 1)) (1 / 2) := by
  simp_rw [weylHalfKernel, ← indicator_mul_left]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi zero_le_one),
    mellin]
  simpa using (integral_comp_add_right_Ioi
    (fun u : ℝ ↦ ((u - 1 : ℝ) : ℂ) ^ (1 / 2 - 1 : ℂ) * g u) 0 1).symm

/-- Euler's Beta integral as a Mellin transform of `weylHalfKernel`. -/
private theorem hasMellin_weylHalfKernel {α : ℂ} (hα : 0 < α.re) :
    HasMellin weylHalfKernel (1 - (α + 1 / 2))
      (√π * Complex.Gamma α / Complex.Gamma (α + 1 / 2)) := by
  have h := Complex.hasMellin_one_add_cpow_neg (s := 1 / 2) (a := α + 1 / 2) (by norm_num)
    (by simpa using hα)
  have hΓ : Complex.Gamma (1 / 2) = √π := by
    rw [← Real.Gamma_one_half_eq, ← Complex.Gamma_ofReal]
    norm_num
  rw [add_sub_cancel_right, hΓ] at h
  have hexp : 1 - (α + 1 / 2) - 1 = -(α + 1 / 2) := by ring
  have hfun (t : ℝ) :
      ((t + 1 : ℝ) : ℂ) ^ (-(α + 1 / 2)) • ((t + 1 - 1 : ℝ) : ℂ) ^ (1 / 2 - 1 : ℂ) =
      (t : ℂ) ^ (1 / 2 - 1 : ℂ) • (1 + (t : ℂ)) ^ (-(α + 1 / 2)) := by
    rw [add_sub_cancel_right, smul_eq_mul, smul_eq_mul, mul_comm, add_comm t]
    push_cast
    rfl
  constructor
  · rw [weylHalfKernel, mellinConvergent_indicator_Ioi_iff zero_le_one, hexp, ← zero_add (1 : ℝ),
      ← integrableOn_Ioi_comp_add_right_iff]
    simpa only [zero_add, hfun, MellinConvergent] using h.1
  · rw [weylHalfKernel, mellin_indicator_Ioi _ zero_le_one, hexp, ← zero_add (1 : ℝ),
      ← integral_comp_add_right_Ioi]
    simpa only [zero_add, hfun, mellin] using h.2

/-- The integral formula for `Ai ^ 2` as a Mellin convolution, by `t ^ 2 = x * (u - 1)`. -/
private theorem smul_integral_weylHalfKernel_mul_airyAi {x : ℝ} (hx : 0 < x) :
    ((2 ^ (2 / 3 : ℝ) / (2 * π) : ℝ) : ℂ) • (x : ℂ) ^ (1 / 2 : ℂ) •
      ∫ u in Ioi 0, weylHalfKernel u * airyAi ↑(x * u * 2 ^ (2 / 3 : ℝ)) = airyAi x ^ 2 := by
  have hF : (∫ t in Ioi 0, airyAi ↑(2 ^ (2 / 3 : ℝ) * (x + t ^ 2) : ℝ)) =
      2⁻¹ * mellin (fun t ↦ airyAi ↑(2 ^ (2 / 3 : ℝ) * (x + t) : ℝ)) (1 / 2) := by
    have h := mellin_comp_rpow (fun t ↦ airyAi ↑(2 ^ (2 / 3 : ℝ) * (x + t) : ℝ)) 1 2
    simpa [mellin] using h
  have hG := mellin_comp_mul_right (fun t ↦ airyAi ↑(2 ^ (2 / 3 : ℝ) * (x + t) : ℝ)) (1 / 2) hx
  have hfun (t : ℝ) : x * (t + 1) * 2 ^ (2 / 3 : ℝ) = 2 ^ (2 / 3 : ℝ) * (x + t * x) := by ring
  have hx' : (x : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hx.ne']
  rw [integral_weylHalfKernel_mul fun u ↦ airyAi ↑(x * u * 2 ^ (2 / 3 : ℝ) : ℝ)]
  simp only [hfun]
  rw [hG, Complex.cpow_neg, smul_inv_smul₀ hx', ← Real.ofReal_real_airyAi, ← Complex.ofReal_pow,
    airyAi_sq_eq_integral, Complex.ofReal_mul, ← integral_complex_ofReal]
  simp only [Real.ofReal_real_airyAi, hF, smul_eq_mul]
  push_cast
  ring

/-- The powers of `2` and `3` that arise in the Mellin transform of `Ai²`. -/
private theorem two_rpow_mul_cpow_mul_twelve_cpow (α : ℂ) :
    ((2 ^ (2 / 3 : ℝ) : ℝ) : ℂ) * ((2 ^ (2 / 3 : ℝ) : ℝ) : ℂ) ^ (-(α + 1 / 2)) *
      12 ^ ((2 * α + 5) / 6) = 4 * 3 ^ ((2 * α + 5) / 6) := by
  have h12 : (12 : ℂ) ^ ((2 * α + 5) / 6) = 2 ^ ((2 * α + 5) / 3) * 3 ^ ((2 * α + 5) / 6) := by
    rw [show (12 : ℂ) = ((2 ^ 2 : ℝ) : ℂ) * 3 by norm_num,
      Complex.ofReal_mul_cpow (by positivity), Complex.ofReal_pow, Complex.ofReal_ofNat,
      ← Complex.cpow_nat_mul' (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
    congr 2
    push_cast
    ring
  have hc (s : ℂ) : ((2 ^ (2 / 3 : ℝ) : ℝ) : ℂ) ^ s = 2 ^ (2 / 3 * s) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_cast; positivity),
      Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.ofReal_log (by positivity),
      Real.log_rpow two_pos, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_log zero_le_two]
    congr 1
    push_cast
    ring
  have h4 : (4 : ℂ) = 2 ^ (2 : ℂ) := by norm_num
  have h1 := hc 1
  rw [Complex.cpow_one] at h1
  rw [hc, h1, h12, h4, ← mul_assoc, ← Complex.cpow_add _ _ two_ne_zero,
    ← Complex.cpow_add _ _ two_ne_zero]
  congr 2
  ring

/-- **The Mellin transform of `Ai²`** (DLMF 9.11.15), with its absolute convergence: for
`Re α > 0` it is `2 Γ(α) / (√π 12 ^ ((2 α + 5) / 6) Γ(α / 3 + 5 / 6))`. -/
theorem hasMellin_airyAi_sq {α : ℂ} (hα : 0 < α.re) :
    HasMellin (fun t : ℝ ↦ airyAi t ^ 2) α
      (2 * Complex.Gamma α /
        (√π * 12 ^ ((2 * α + 5) / 6) * Complex.Gamma (α / 3 + 5 / 6))) := by
  have hc0 : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
  have hα' : 0 < (α + 1 / 2).re := by
    simpa using add_pos hα (by norm_num : (0 : ℝ) < 2⁻¹)
  -- The Mellin convolution of the kernel with `Ai(c x)`, weighted by `x ^ (1 / 2)`.
  have h := hasMellin_integral_mul_comp_mul (z := α + 1 / 2) (hasMellin_weylHalfKernel hα).1
    ((hasMellin_airyAi hα').comp_mul_right hc0).1
  rw [(hasMellin_weylHalfKernel hα).2, ((hasMellin_airyAi hα').comp_mul_right hc0).2] at h
  have h' := hasMellin_const_smul h.cpow_smul.1 ((2 ^ (2 / 3 : ℝ) / (2 * π) : ℝ) : ℂ)
  rw [h.cpow_smul.2] at h'
  have hval : ((2 ^ (2 / 3 : ℝ) / (2 * π) : ℝ) : ℂ) • (√π * Complex.Gamma α /
      Complex.Gamma (α + 1 / 2) * (((2 ^ (2 / 3 : ℝ) : ℝ) : ℂ) ^ (-(α + 1 / 2)) •
        (Complex.Gamma (α + 1 / 2) / (3 ^ ((α + 1 / 2 + 2) / 3) *
          Complex.Gamma ((α + 1 / 2) / 3 + 2 / 3))))) =
      2 * Complex.Gamma α / (√π * 12 ^ ((2 * α + 5) / 6) * Complex.Gamma (α / 3 + 5 / 6)) := by
    have hpi : (√π : ℂ) ^ 2 = π := mod_cast Real.sq_sqrt Real.pi_pos.le
    have hpi0 : (√π : ℂ) ≠ 0 := mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hΓ := Complex.Gamma_ne_zero_of_re_pos hα'
    have hp := two_rpow_mul_cpow_mul_twelve_cpow α
    have h3 : (3 : ℂ) ^ ((2 * α + 5) / 6) ≠ 0 := by simp [Complex.cpow_eq_zero_iff]
    have h12 : (12 : ℂ) ^ ((2 * α + 5) / 6) ≠ 0 := by simp [Complex.cpow_eq_zero_iff]
    have hΓ' : Complex.Gamma (α / 3 + 5 / 6) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by
        simpa using add_pos (div_pos hα three_pos) (by norm_num : (0 : ℝ) < 5 / 6))
    rw [show (α + 1 / 2 + 2) / 3 = (2 * α + 5) / 6 by ring,
      show (α + 1 / 2) / 3 + 2 / 3 = α / 3 + 5 / 6 by ring, smul_eq_mul, smul_eq_mul]
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, ← hpi]
    generalize Complex.Gamma (α + 1 / 2) = G, Complex.Gamma (α / 3 + 5 / 6) = G',
      (3 : ℂ) ^ ((2 * α + 5) / 6) = p, (12 : ℂ) ^ ((2 * α + 5) / 6) = q,
      ((2 ^ (2 / 3 : ℝ) : ℝ) : ℂ) ^ (-(α + 1 / 2)) = r at *
    field_simp
    linear_combination Complex.Gamma α * hp
  rw [← hval]
  exact (hasMellin_congr fun _ hx ↦ smul_integral_weylHalfKernel_mul_airyAi hx).1 h'

/-- **The Mellin transform of `Ai²`** (DLMF 9.11.15): for `Re α > 0`,
`∫₀^∞ t ^ (α - 1) Ai(t) ^ 2 dt = 2 Γ(α) / (√π 12 ^ ((2 α + 5) / 6) Γ(α / 3 + 5 / 6))`. -/
theorem airyAi_sq_mellin {α : ℂ} (hα : 0 < α.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * airyAi t ^ 2 =
      2 * Complex.Gamma α / (√π * 12 ^ ((2 * α + 5) / 6) * Complex.Gamma (α / 3 + 5 / 6)) := by
  simpa only [mellin, smul_eq_mul] using (hasMellin_airyAi_sq hα).2

end TauCeti
