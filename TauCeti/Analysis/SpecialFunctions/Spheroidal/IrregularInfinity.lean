/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.ExponentialAsymptotics

/-!
# The irregular singularity at infinity of the spheroidal equation

The spheroidal differential equation (DLMF 30.2.1) is
`(1 - z²) w'' - 2z w' + (λ + γ²(1 - z²) - μ²/(1 - z²)) w = 0`. For `γ ≠ 0` its point at infinity
is an irregular singularity of rank one, with formal solutions `e^{±iγz} z⁻¹ (1 + O(z⁻¹))`. This
file proves that there are actual solutions with this leading behaviour on the real ray: for
`s = ±1` there is a solution `w`, `C²` on a ray `(b, ∞)`, with `x e^{-isγx} w(x) → 1` as
`x → ∞`.

## Main results

* `TauCeti.exists_spheroidal_solution_tendsto_atTop`: the two normalized solutions at `+∞`.

## Implementation notes

On `(1, ∞)` the substitution `w = v / √(x² - 1)` removes the first derivative and turns 30.2.1
into `v'' = (-γ² + q) v` with `q(x) = λ / (x² - 1) + (μ² - 1) / (x² - 1)²`, which is `O(x⁻²)` and
hence integrable at `∞`. With `k = -isγ`, so that `k² = -γ²`,
`TauCeti.exists_solution_tendsto_exp_mul` gives a solution `v` with `exp (k x) v(x) → 1`, and
`x / √(x² - 1) → 1`.

## References

* *NIST Digital Library of Mathematical Functions*, equation 30.2.1 and the paragraph after it.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, §8.6.2, p. 160.
* The reduction to normal form is adapted from B. Braams, `lean-DLMF`
  (<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Spheroidal/IrregularInfinity.lean`
  (`exists_isSpheroidalSolutionOn_exterior_asymptotic`), restricted here to the real ray and
  stated without the source's solution predicate.
-/

public section

open Complex Set Filter MeasureTheory
open scoped Topology

namespace TauCeti

/-- The potential `λ / (x² - 1) + (μ² - 1) / (x² - 1)²` of the normal form. -/
private noncomputable def spheroidalPotential (lam μ : ℂ) (x : ℝ) : ℂ :=
  lam / ((x : ℂ) ^ 2 - 1) + (μ ^ 2 - 1) / ((x : ℂ) ^ 2 - 1) ^ 2

/-- The denominator `x² - 1` is nonzero for `x² ≠ 1`. -/
private lemma ofReal_sq_sub_one_ne_zero {x : ℝ} (hx : x ^ 2 ≠ 1) : (x : ℂ) ^ 2 - 1 ≠ 0 := by
  exact_mod_cast sub_ne_zero.2 hx

/-- `x² ≠ 1` for `x > 1`. -/
private lemma sq_ne_one_of_one_lt {x : ℝ} (hx : 1 < x) : x ^ 2 ≠ 1 := by
  nlinarith

/-- The potential is continuous on `(1, ∞)`. -/
private lemma continuousOn_spheroidalPotential (lam μ : ℂ) :
    ContinuousOn (spheroidalPotential lam μ) (Ioi 1) := by
  have h (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) := ofReal_sq_sub_one_ne_zero (sq_ne_one_of_one_lt hx)
  have hq : Continuous (fun x : ℝ ↦ (x : ℂ) ^ 2 - 1) := by fun_prop
  exact (continuousOn_const.div hq.continuousOn h).add
    (continuousOn_const.div (hq.pow 2).continuousOn fun x hx ↦ pow_ne_zero 2 (h x hx))

/-- The potential is `O(x⁻²)` where `x² ≥ 2`. -/
private lemma norm_spheroidalPotential_le (lam μ : ℂ) {x : ℝ} (hx : 2 ≤ x ^ 2) :
    ‖spheroidalPotential lam μ x‖ ≤ (2 * (‖lam‖ + ‖μ ^ 2 - 1‖)) * (x ^ 2)⁻¹ := by
  have hq' : x ^ 2 / 2 ≤ x ^ 2 - 1 := by linarith
  have hcast : ‖(x : ℂ) ^ 2 - 1‖ = x ^ 2 - 1 := by
    rw [show (x : ℂ) ^ 2 - 1 = ((x ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hl (c : ℝ) (hc : 0 ≤ c) : c / (x ^ 2 - 1) ≤ c / (x ^ 2 / 2) :=
    div_le_div_of_nonneg_left hc (by positivity) hq'
  have hr (c : ℝ) (hc : 0 ≤ c) : c / (x ^ 2 - 1) ^ 2 ≤ c / (x ^ 2 - 1) :=
    div_le_div_of_nonneg_left hc (by linarith) (by nlinarith)
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_pow, hcast]
  calc
    _ ≤ ‖lam‖ / (x ^ 2 / 2) + ‖μ ^ 2 - 1‖ / (x ^ 2 / 2) :=
      add_le_add (hl _ (norm_nonneg _)) ((hr _ (norm_nonneg _)).trans (hl _ (norm_nonneg _)))
    _ = _ := by ring

/-- The potential is integrable on every ray `(c, ∞)` with `c > 1`. -/
private lemma integrableOn_spheroidalPotential (lam μ : ℂ) {c : ℝ} (hc : 1 < c) :
    IntegrableOn (spheroidalPotential lam μ) (Ioi c) := by
  -- Integrable on `(2, ∞)` by the bound `O(x⁻²)`, and on the compact `[c, 2]` by continuity.
  have h2 : IntegrableOn (spheroidalPotential lam μ) (Ioi 2) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (by norm_num) two_pos)
      |>.const_mul (2 * (‖lam‖ + ‖μ ^ 2 - 1‖))).mono' ?_ ?_
    · exact ((continuousOn_spheroidalPotential lam μ).mono
        (Ioi_subset_Ioi one_le_two)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 2 < t)
      rw [Real.rpow_neg (by linarith), Real.rpow_two]
      exact norm_spheroidalPotential_le lam μ (by nlinarith)
  have hK : IntegrableOn (spheroidalPotential lam μ) (Icc c 2) :=
    ((continuousOn_spheroidalPotential lam μ).mono fun t (ht : t ∈ Icc c 2) ↦
      hc.trans_le ht.1).integrableOn_Icc
  refine (hK.union h2).mono_set fun t (ht : c < t) ↦ ?_
  rcases le_or_gt t 2 with h | h
  · exact Or.inl ⟨ht.le, h⟩
  · exact Or.inr h

/-- The factor `(x² - 1)^{-1/2}` of the substitution that removes the first derivative. -/
private noncomputable def spheroidalWeight (x : ℝ) : ℂ := (↑(√(x ^ 2 - 1)) : ℂ)⁻¹

/-- The weight has logarithmic derivative `-x / (x² - 1)` where `x² > 1`. -/
private lemma hasDerivAt_spheroidalWeight {x : ℝ} (hx : 1 < x ^ 2) :
    HasDerivAt spheroidalWeight (-(x : ℂ) / ((x : ℂ) ^ 2 - 1) * spheroidalWeight x) x := by
  have hq : 0 < x ^ 2 - 1 := by linarith
  have hs : (↑(√(x ^ 2 - 1)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  have hsq : (↑(√(x ^ 2 - 1)) : ℂ) ^ 2 = (x : ℂ) ^ 2 - 1 := by
    exact_mod_cast Real.sq_sqrt hq.le
  have h := (Real.hasDerivAt_sqrt hq.ne').comp x ((hasDerivAt_pow 2 x).sub_const 1)
  refine (h.ofReal_comp.inv hs).congr_deriv ?_
  simp only [spheroidalWeight, Function.comp_apply]
  push_cast
  rw [← hsq]
  field_simp

/-- The weight is `C²` on `(1, ∞)`. -/
private lemma contDiffOn_spheroidalWeight : ContDiffOn ℝ 2 spheroidalWeight (Ioi 1) := by
  have hq : ∀ x ∈ Ioi (1 : ℝ), x ^ 2 - 1 ≠ 0 := fun x (hx : 1 < x) ↦ by nlinarith
  have hs : ContDiffOn ℝ 2 (fun x : ℝ ↦ √(x ^ 2 - 1)) (Ioi 1) :=
    (contDiffOn_id.pow 2 |>.sub contDiffOn_const).sqrt hq
  exact (ofRealCLM.contDiff.comp_contDiffOn hs).inv fun x hx ↦ by
    simpa using (Real.sqrt_pos.2 (lt_of_le_of_ne (by nlinarith [mem_Ioi.1 hx])
      (hq x hx).symm)).ne'

private lemma inv_sqrt_eq_mul_spheroidalWeight {x : ℝ} (hx : 2 < x) :
    (↑(√(1 - x ^ (-(2 : ℝ)))) : ℂ)⁻¹ = (x : ℂ) * spheroidalWeight x := by
  have hx0 : 0 < x := by linarith
  have h : x ^ 2 - 1 = x ^ 2 * (1 - (x ^ 2)⁻¹) := by field_simp
  have hs : √(x ^ 2 - 1) = x * √(1 - x ^ (-(2 : ℝ))) := by
    simp only [h, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx0.le,
      Real.rpow_neg hx0.le, Real.rpow_two]
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  simp only [spheroidalWeight, hs, ofReal_mul, mul_inv]
  rw [← mul_assoc, mul_inv_cancel₀ hxC, one_mul]

/-- `x / √(x² - 1) → 1` as `x → ∞`. -/
private lemma tendsto_mul_spheroidalWeight_atTop :
    Tendsto (fun x : ℝ ↦ (x : ℂ) * spheroidalWeight x) atTop (𝓝 1) := by
  have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).const_sub 1
  have hs : Tendsto (fun x : ℝ ↦ √(1 - x ^ (-(2 : ℝ)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hi : Tendsto (fun x : ℝ ↦ ((√(1 - x ^ (-(2 : ℝ))))⁻¹ : ℂ)) atTop (𝓝 1) := by
    simpa using tendsto_ofReal_iff.2 (hs.inv₀ one_ne_zero)
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
  exact inv_sqrt_eq_mul_spheroidalWeight hx

/-- **Back from the normal form.** If `k² = -γ²` and `v` is `C²` on `(b, ∞)`, `b ≥ 1`, with
`v'' = (k² + q) v` for the potential `q` of the normal form, then `w = v / √(x² - 1)` solves the
spheroidal equation 30.2.1 on `(b, ∞)`. -/
private lemma spheroidal_mul_spheroidalWeight {lam μ γ k : ℂ} (hksq : k ^ 2 = -γ ^ 2) {b : ℝ}
    (hb1 : 1 ≤ b) {v : ℝ → ℂ} (hvc : ContDiffOn ℝ 2 v (Ioi b))
    (hv2 : ∀ x ∈ Ioi b, iteratedDeriv 2 v x = (k ^ 2 + spheroidalPotential lam μ x) * v x)
    {x : ℝ} (hx : x ∈ Ioi b) :
    let w : ℝ → ℂ := fun t ↦ spheroidalWeight t * v t
    (1 - (x : ℂ) ^ 2) * iteratedDeriv 2 w x - 2 * x * deriv w x +
      (lam + γ ^ 2 * (1 - (x : ℂ) ^ 2) - μ ^ 2 / (1 - (x : ℂ) ^ 2)) * w x = 0 := by
  intro w
  have hx1 : 1 < x := hb1.trans_lt hx
  have hv1 (t : ℝ) (ht : t ∈ Ioi b) : HasDerivAt v (deriv v t) t :=
    ((hvc.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hv2' : HasDerivAt (deriv v) ((k ^ 2 + spheroidalPotential lam μ x) * v x) x := by
    rw [← hv2 x hx, iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hvc.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  -- `w' = L w + W v'` with `L = -x / (x² - 1)` the logarithmic derivative of `W`.
  have hw1 (t : ℝ) (ht : t ∈ Ioi b) : HasDerivAt w
      (-(t : ℂ) / ((t : ℂ) ^ 2 - 1) * w t + spheroidalWeight t * deriv v t) t :=
    ((hasDerivAt_spheroidalWeight (by nlinarith [hb1.trans_lt (mem_Ioi.1 ht)])).mul
      (hv1 t ht)).congr_deriv (by ring)
  have hL : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) / ((t : ℂ) ^ 2 - 1))
      (((x : ℂ) ^ 2 + 1) / ((x : ℂ) ^ 2 - 1) ^ 2) x := by
    have h : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := ofRealCLM.hasDerivAt
    have hn : HasDerivAt (fun t : ℝ ↦ -(t : ℂ)) (-1) x := h.neg
    have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 - 1) (2 * (x : ℂ)) x := by
      simpa using (h.pow 2).sub_const 1
    refine (hn.div hd (ofReal_sq_sub_one_ne_zero (sq_ne_one_of_one_lt hx1))).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) / ((t : ℂ) ^ 2 - 1) * w t +
      spheroidalWeight t * deriv v t) _ x :=
    (hL.mul (hw1 x hx)).add ((hasDerivAt_spheroidalWeight (by nlinarith)).mul hv2')
  have hdw : deriv w =ᶠ[𝓝 x] fun t ↦
      -(t : ℂ) / ((t : ℂ) ^ 2 - 1) * w t + spheroidalWeight t * deriv v t :=
    eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ (hw1 t ht).deriv
  have hq := ofReal_sq_sub_one_ne_zero (sq_ne_one_of_one_lt hx1)
  have hq' : 1 - (x : ℂ) ^ 2 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hq
  rw [iteratedDeriv_succ, iteratedDeriv_one, hdw.deriv_eq, h2.deriv, (hw1 x hx).deriv]
  simp only [w, spheroidalPotential, hksq]
  field_simp
  ring

/-- **The normalized solutions at the irregular singularity `∞`.** Let `λ, μ, γ` be complex with
`γ ≠ 0`, and let `s = ±1`. Then the spheroidal equation (DLMF 30.2.1)
`(1 - x²) w'' - 2x w' + (λ + γ²(1 - x²) - μ²/(1 - x²)) w = 0` has a solution `w`, `C²` on a ray
`(b, ∞)` with `b ≥ 1`, such that `x e^{-isγx} w(x) → 1` as `x → ∞`. -/
theorem exists_spheroidal_solution_tendsto_atTop (lam μ : ℂ) {γ : ℂ} (hγ : γ ≠ 0) {s : ℂ}
    (hs : s ^ 2 = 1) :
    ∃ b ≥ 1, ∃ w : ℝ → ℂ, ContDiffOn ℝ 2 w (Ioi b) ∧
      (∀ x ∈ Ioi b, (1 - (x : ℂ) ^ 2) * iteratedDeriv 2 w x - 2 * x * deriv w x +
        (lam + γ ^ 2 * (1 - (x : ℂ) ^ 2) - μ ^ 2 / (1 - (x : ℂ) ^ 2)) * w x = 0) ∧
      Tendsto (fun x : ℝ ↦ (x : ℂ) * Complex.exp (-(s * I * γ * x)) * w x) atTop (𝓝 1) := by
  set k : ℂ := -(s * I * γ)
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hk : k ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hs0 I_ne_zero) hγ)
  have hksq : k ^ 2 = -γ ^ 2 := by
    rw [show k ^ 2 = s ^ 2 * I ^ 2 * γ ^ 2 by ring, hs, I_sq]
    ring
  obtain ⟨b, hb1, -, v, hvc, hv2, hvlim⟩ := exists_solution_tendsto_exp_mul (a := 1) hk
    (continuousOn_spheroidalPotential lam μ) fun x hx ↦ integrableOn_spheroidalPotential lam μ hx
  set w : ℝ → ℂ := fun t ↦ spheroidalWeight t * v t
  refine ⟨b, hb1, w, (contDiffOn_spheroidalWeight.mono (Ioi_subset_Ioi hb1)).mul hvc,
    fun x hx ↦ spheroidal_mul_spheroidalWeight hksq hb1 hvc hv2 hx, ?_⟩
  have hlim := tendsto_mul_spheroidalWeight_atTop.mul hvlim
  rw [one_mul] at hlim
  refine hlim.congr fun x ↦ ?_
  rw [show k * (x : ℂ) = -(s * I * γ * x) by ring]
  ring

end TauCeti
