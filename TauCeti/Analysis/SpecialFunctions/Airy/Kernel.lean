/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.SpecialFunctions.Airy.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# The Airy kernel

The Airy kernel is `K_Ai(x, y) = ∫₀^∞ Ai(x + t) Ai(y + t) dt` for real `x` and `y`, an absolutely
convergent integral. The bilinear expression `Ai(x + t) Ai′(y + t) - Ai′(x + t) Ai(y + t)` has
`t`-derivative `(y - x) Ai(x + t) Ai(y + t)` by Airy's equation and tends to `0` as `t → ∞`, which
gives the closed form

`K_Ai(x, y) = (Ai(x) Ai′(y) - Ai′(x) Ai(y)) / (x - y)` for `x ≠ y`;

on the diagonal `K_Ai(x, x) = Ai′(x)² - x Ai(x)²`, which is positive and, with derivative
`-Ai(x)²`, decreasing. Since `Ai` is
`O(e^{-x})` on every half-line `[s, ∞)`, the kernel is `O(e^{-x-y})` for `x, y ≥ s`.

## Main definitions

* `TauCeti.airyKernel`: the Airy kernel.

## Main results

* `TauCeti.abs_airyAi_add_mul_airyAi_add_le`: the exponential decay of the integrand.
* `TauCeti.integrableOn_airyAi_add_mul_airyAi_add`: the defining integral converges absolutely.
* `TauCeti.airyKernel_comm`: the kernel is symmetric.
* `TauCeti.sub_mul_airyKernel`, `TauCeti.airyKernel_eq_of_ne`: the closed form off the diagonal.
* `TauCeti.airyKernel_self`, `TauCeti.airyKernel_self_pos`, `TauCeti.antitone_airyKernel_self`:
  the value on the diagonal, its positivity and its monotonicity.
* `TauCeti.abs_airyKernel_le`, `TauCeti.exists_abs_airyKernel_le`: exponential bounds on
  `[s, ∞) × [s, ∞)`.
* `TauCeti.posSemidef_airyKernel`: the kernel is positive semidefinite.
* `TauCeti.continuous_airyKernel`: the kernel is jointly continuous.
* `TauCeti.integrableOn_airyKernel_self_Ioi`: the diagonal is integrable on every half-line
  `(s, ∞)`, so the Airy kernel has finite trace there.

## References

* C. A. Tracy and H. Widom, *Level-spacing distributions and the Airy kernel*, Comm. Math. Phys.
  **159** (1994), 151–174.
* NIST *Digital Library of Mathematical Functions*, §9.11(iv), <https://dlmf.nist.gov/9.11.iv>,
  equation 9.11.5, for the antiderivative of `Ai²`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- The Airy kernel `K_Ai(x, y) = ∫₀^∞ Ai(x + t) Ai(y + t) dt`. -/
def airyKernel (x y : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), Real.airyAi (x + t) * Real.airyAi (y + t)

/-- The defining integral of the Airy kernel. -/
theorem airyKernel_def (x y : ℝ) :
    airyKernel x y = ∫ t in Ioi (0 : ℝ), Real.airyAi (x + t) * Real.airyAi (y + t) := (rfl)

/-- The Airy kernel is symmetric. -/
theorem airyKernel_comm (x y : ℝ) : airyKernel x y = airyKernel y x := by
  simp only [airyKernel_def, mul_comm]

/-- The integrand of the Airy kernel decays like `e^{-2t}`: if `|Ai(u)| ≤ C e^{-u}` on `[s, ∞)`,
then `|Ai(x + t) Ai(y + t)| ≤ C² e^{-x-y} e^{-2t}` for `x, y ≥ s` and `t ≥ 0`. Such a constant
exists by `Real.exists_abs_airyAi_le_mul_exp_neg`. -/
theorem abs_airyAi_add_mul_airyAi_add_le {s C x y t : ℝ}
    (hC : ∀ u, s ≤ u → |Real.airyAi u| ≤ C * Real.exp (-u)) (hx : s ≤ x) (hy : s ≤ y)
    (ht : 0 ≤ t) :
    |Real.airyAi (x + t) * Real.airyAi (y + t)| ≤
      C ^ 2 * Real.exp (-x - y) * Real.exp (-2 * t) := by
  have h₁ := hC (x + t) (by linarith)
  have h₂ := hC (y + t) (by linarith)
  calc |Real.airyAi (x + t) * Real.airyAi (y + t)|
      ≤ C * Real.exp (-(x + t)) * (C * Real.exp (-(y + t))) := by
        rw [abs_mul]
        exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
    _ = C ^ 2 * Real.exp (-x - y) * Real.exp (-2 * t) := by
        rw [mul_assoc (C ^ 2), ← Real.exp_add, show -x - y + -2 * t = -(x + t) + -(y + t) by ring,
          Real.exp_add]
        ring

/-- The integrable majorant `C² e^{-x-y} e^{-2t}` of the integrand of the Airy kernel. -/
private theorem integrableOn_airyKernel_majorant (C x y : ℝ) :
    IntegrableOn (fun t ↦ C ^ 2 * Real.exp (-x - y) * Real.exp (-2 * t)) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _

/-- For `x, y ≥ s` the integrand of the Airy kernel is dominated on `(0, ∞)` by the majorant
`C² e^{-x-y} e^{-2t}`. -/
private theorem ae_norm_airyAi_add_mul_airyAi_add_le {s C x y : ℝ}
    (hC : ∀ u, s ≤ u → |Real.airyAi u| ≤ C * Real.exp (-u)) (hx : s ≤ x) (hy : s ≤ y) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖Real.airyAi (x + t) * Real.airyAi (y + t)‖ ≤
      C ^ 2 * Real.exp (-x - y) * Real.exp (-2 * t) :=
  ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
    rw [Real.norm_eq_abs]
    exact abs_airyAi_add_mul_airyAi_add_le hC hx hy ht.le

/-- The integral defining the Airy kernel converges absolutely. -/
theorem integrableOn_airyAi_add_mul_airyAi_add (x y : ℝ) :
    IntegrableOn (fun t ↦ Real.airyAi (x + t) * Real.airyAi (y + t)) (Ioi 0) := by
  obtain ⟨C, hC⟩ := Real.exists_abs_airyAi_le_mul_exp_neg (min x y)
  have hcont : Continuous fun t ↦ Real.airyAi (x + t) * Real.airyAi (y + t) := by
    have := Real.differentiable_airyAi.continuous
    fun_prop
  exact (integrableOn_airyKernel_majorant C x y).mono' hcont.aestronglyMeasurable
    (ae_norm_airyAi_add_mul_airyAi_add_le (fun u hu ↦ (hC u hu).1) (min_le_left _ _)
      (min_le_right _ _))

/-- `Ai(x + t)` and `Ai′(x + t)` tend to `0` as `t → ∞`. -/
private theorem tendsto_comp_add (x : ℝ) :
    Tendsto (fun t ↦ Real.airyAi (x + t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ deriv Real.airyAi (x + t)) atTop (𝓝 0) :=
  ⟨Real.tendsto_airyAi_atTop.comp (tendsto_atTop_add_const_left _ x tendsto_id),
    Real.tendsto_deriv_airyAi_atTop.comp (tendsto_atTop_add_const_left _ x tendsto_id)⟩

/-- **The closed form of the Airy kernel**, valid also on the diagonal, where both sides vanish:
`(x - y) K_Ai(x, y) = Ai(x) Ai′(y) - Ai′(x) Ai(y)`. -/
theorem sub_mul_airyKernel (x y : ℝ) :
    (x - y) * airyKernel x y =
      Real.airyAi x * deriv Real.airyAi y - deriv Real.airyAi x * Real.airyAi y := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ Real.airyAi (x + t) * deriv Real.airyAi (y + t) -
      deriv Real.airyAi (x + t) * Real.airyAi (y + t))
      ((y - x) * (Real.airyAi (x + t) * Real.airyAi (y + t))) t := by
    have hx := (Real.differentiable_airyAi (x + t)).hasDerivAt.comp_const_add x t
    have hy := (Real.differentiable_airyAi (y + t)).hasDerivAt.comp_const_add y t
    have hx' := (Real.hasDerivAt_deriv_airyAi (x + t)).comp_const_add x t
    have hy' := (Real.hasDerivAt_deriv_airyAi (y + t)).comp_const_add y t
    exact ((hx.mul hy').sub (hx'.mul hy)).congr_deriv (by ring)
  have hlim := ((tendsto_comp_add x).1.mul (tendsto_comp_add y).2).sub
    ((tendsto_comp_add x).2.mul (tendsto_comp_add y).1)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ ↦ hd t)
    ((integrableOn_airyAi_add_mul_airyAi_add x y).const_mul _) hlim
  rw [integral_const_mul, ← airyKernel_def] at h
  simp only [add_zero, mul_zero, sub_zero] at h
  linarith

/-- **The closed form of the Airy kernel** off the diagonal:
`K_Ai(x, y) = (Ai(x) Ai′(y) - Ai′(x) Ai(y)) / (x - y)` for `x ≠ y`. -/
theorem airyKernel_eq_of_ne {x y : ℝ} (hxy : x ≠ y) :
    airyKernel x y = (Real.airyAi x * deriv Real.airyAi y - deriv Real.airyAi x *
      Real.airyAi y) / (x - y) := by
  rw [← sub_mul_airyKernel, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hxy)]

/-- `x Ai(x)² < Ai′(x)²` for every real `x`: for `x ≥ 0` this is the square of the tail bound
`√x Ai(x) < -Ai′(x)`, and for `x < 0` it holds because `Ai` and `Ai′` have no common zero. -/
private theorem mul_airyAi_sq_lt (x : ℝ) :
    x * Real.airyAi x ^ 2 < deriv Real.airyAi x ^ 2 := by
  rcases le_or_gt 0 x with hx | hx
  · have h := mul_self_lt_mul_self (mul_nonneg (Real.sqrt_nonneg x) (Real.airyAi_pos hx).le)
      (Real.sqrt_mul_airyAi_lt_neg_deriv_airyAi hx)
    have hsq : √x * Real.airyAi x * (√x * Real.airyAi x) = x * Real.airyAi x ^ 2 := by
      linear_combination Real.airyAi x ^ 2 * Real.sq_sqrt hx
    linarith
  rcases eq_or_ne (Real.airyAi x) 0 with h | h
  · have hW := Real.wronskian_airyAi_airyBi x
    have hd : deriv Real.airyAi x ≠ 0 := by
      intro hd
      rw [h, hd, zero_mul, zero_mul, sub_zero] at hW
      exact (by positivity : (0 : ℝ) ≠ Real.pi⁻¹) hW
    rw [h, zero_pow two_ne_zero, mul_zero]
    positivity
  · exact (mul_neg_of_neg_of_pos hx (by positivity)).trans_le (sq_nonneg _)

/-- `u Ai(u)² - Ai′(u)²` is an antiderivative of `Ai(u)²`. -/
private theorem hasDerivAt_mul_airyAi_sq_sub_deriv_airyAi_sq (u : ℝ) :
    HasDerivAt (fun u ↦ u * Real.airyAi u ^ 2 - deriv Real.airyAi u ^ 2)
      (Real.airyAi u * Real.airyAi u) u :=
  (((hasDerivAt_id u).mul ((Real.differentiable_airyAi u).hasDerivAt.pow 2)).sub
    ((Real.hasDerivAt_deriv_airyAi u).pow 2)).congr_deriv (by
      simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring)

/-- **The Airy kernel on the diagonal**: `K_Ai(x, x) = Ai′(x)² - x Ai(x)²`. -/
theorem airyKernel_self (x : ℝ) :
    airyKernel x x = deriv Real.airyAi x ^ 2 - x * Real.airyAi x ^ 2 := by
  -- `u Ai(u)² - Ai′(u)²` is an antiderivative of `Ai(u)²` and tends to `0` at `∞`.
  have hd := hasDerivAt_mul_airyAi_sq_sub_deriv_airyAi_sq
  have hsq : Tendsto (fun u ↦ deriv Real.airyAi u ^ 2) atTop (𝓝 0) := by
    simpa using Real.tendsto_deriv_airyAi_atTop.pow 2
  have hmul : Tendsto (fun u ↦ u * Real.airyAi u ^ 2) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_ge_atTop 0).mono fun u hu ↦ by positivity)
      (.of_forall fun u ↦ (mul_airyAi_sq_lt u).le) hsq
  have hlim := (hmul.sub hsq).comp (tendsto_atTop_add_const_left _ x tendsto_id)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun t _ ↦ (hd (x + t)).comp_const_add x t) (integrableOn_airyAi_add_mul_airyAi_add x x) hlim
  rw [airyKernel_def, h]
  simp only [add_zero]
  ring

/-- The Airy kernel is positive on the diagonal. -/
theorem airyKernel_self_pos (x : ℝ) : 0 < airyKernel x x := by
  rw [airyKernel_self, sub_pos]
  exact mul_airyAi_sq_lt x

/-- **The Airy kernel decreases along the diagonal**: `x ↦ K_Ai(x, x)` is antitone, since its
derivative is `-Ai(x)²`. -/
theorem antitone_airyKernel_self : Antitone fun x ↦ airyKernel x x := by
  have h : (fun x ↦ airyKernel x x) =
      fun x ↦ -(x * Real.airyAi x ^ 2 - deriv Real.airyAi x ^ 2) :=
    funext fun x ↦ by rw [airyKernel_self, neg_sub]
  rw [h]
  exact antitone_of_hasDerivAt_nonpos
    (fun x ↦ (hasDerivAt_mul_airyAi_sq_sub_deriv_airyAi_sq x).neg)
    fun x ↦ neg_nonpos.2 (mul_self_nonneg _)

/-- If `|Ai(u)| ≤ C e^{-u}` for `u ≥ s`, then `|K_Ai(x, y)| ≤ (C² / 2) e^{-x-y}` for
`x, y ≥ s`. -/
theorem abs_airyKernel_le {s C x y : ℝ}
    (hC : ∀ u, s ≤ u → |Real.airyAi u| ≤ C * Real.exp (-u)) (hx : s ≤ x) (hy : s ≤ y) :
    |airyKernel x y| ≤ C ^ 2 / 2 * Real.exp (-x - y) := by
  have h := norm_integral_le_of_norm_le (integrableOn_airyKernel_majorant C x y)
    (ae_norm_airyAi_add_mul_airyAi_add_le hC hx hy)
  rw [← airyKernel_def, Real.norm_eq_abs, integral_const_mul,
    integral_exp_mul_Ioi (by norm_num), mul_zero, Real.exp_zero] at h
  linarith

/-- **Exponential decay of the Airy kernel**: on every quadrant `x, y ≥ s`, `|K_Ai(x, y)|` is at
most `C e^{-x-y}` for a constant `C` depending on `s`. -/
theorem exists_abs_airyKernel_le (s : ℝ) :
    ∃ C, ∀ x y, s ≤ x → s ≤ y → |airyKernel x y| ≤ C * Real.exp (-x - y) := by
  obtain ⟨C, hC⟩ := Real.exists_abs_airyAi_le_mul_exp_neg s
  exact ⟨C ^ 2 / 2, fun x y hx hy ↦ abs_airyKernel_le (fun u hu ↦ (hC u hu).1) hx hy⟩

/-- **The Airy kernel is positive semidefinite**: it is the Gram kernel of the functions
`t ↦ Ai(x + t)` in `L²(0, ∞)`. -/
theorem posSemidef_airyKernel : (Matrix.of airyKernel).PosSemidef := by
  have hL2 (x : ℝ) : MemLp (fun t ↦ Real.airyAi (x + t)) 2 (volume.restrict (Ioi 0)) := by
    have := Real.differentiable_airyAi.continuous
    rw [memLp_two_iff_integrable_sq (by fun_prop : Continuous _).aestronglyMeasurable]
    simpa only [sq, IntegrableOn] using integrableOn_airyAi_add_mul_airyAi_add x x
  convert posSemidef_integral_mul_star hL2 using 1
  ext x y
  simp only [Matrix.of_apply, airyKernel_def, star_trivial]

/-- **Continuity of the Airy kernel**: `K_Ai` is jointly continuous on `ℝ × ℝ`. -/
theorem continuous_airyKernel : Continuous (Function.uncurry airyKernel) := by
  have hK : Function.uncurry airyKernel =
      fun p : ℝ × ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.airyAi (p.1 + t) * Real.airyAi (p.2 + t) :=
    funext fun p ↦ airyKernel_def p.1 p.2
  have hAi := Real.differentiable_airyAi.continuous
  rw [hK, continuous_iff_continuousAt]
  intro p₀
  -- Near `p₀` both coordinates are at least `s`, and the integrand is dominated by the
  -- majorant at `x = y = s`.
  set s := min p₀.1 p₀.2 - 1
  obtain ⟨C, hC⟩ := Real.exists_abs_airyAi_le_mul_exp_neg s
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, s ≤ p.1 ∧ s ≤ p.2 :=
    ((continuous_fst.tendsto p₀).eventually
      (eventually_ge_nhds (by linarith [min_le_left p₀.1 p₀.2]))).and
    ((continuous_snd.tendsto p₀).eventually
      (eventually_ge_nhds (by linarith [min_le_right p₀.1 p₀.2])))
  refine MeasureTheory.continuousAt_of_dominated
    (.of_forall fun p ↦ (by fun_prop : Continuous fun t ↦
      Real.airyAi (p.1 + t) * Real.airyAi (p.2 + t)).aestronglyMeasurable)
    (hnear.mono fun p hp ↦ ?_) (integrableOn_airyKernel_majorant C s s)
    (.of_forall fun t ↦ by fun_prop)
  filter_upwards [ae_norm_airyAi_add_mul_airyAi_add_le (fun u hu ↦ (hC u hu).1) hp.1 hp.2]
    with t ht
  refine ht.trans ?_
  gcongr
  exacts [hp.1, hp.2]

/-- **The Airy kernel has finite trace on every half-line**: its diagonal `K_Ai(x, x)` is
integrable on `(s, ∞)`. -/
theorem integrableOn_airyKernel_self_Ioi (s : ℝ) :
    IntegrableOn (fun x ↦ airyKernel x x) (Ioi s) := by
  obtain ⟨C, hC⟩ := exists_abs_airyKernel_le s
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi s two_pos).const_mul C)
    (continuous_airyKernel.comp (continuous_id.prodMk continuous_id)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, show -2 * x = -x - x by ring]
  exact hC x x (le_of_lt hx) (le_of_lt hx)

end TauCeti
