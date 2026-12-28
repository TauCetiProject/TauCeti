/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.Analysis.BoundedVariation.IntervalIntegral
import TauCeti.Analysis.BoundedVariation.RiemannSum
import TauCeti.Analysis.MellinTransform.Analytic
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Continued
import TauCeti.Analysis.MellinTransform.Series
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum

/-!
# Müntz's formula

Let `𝓜f(s) = ∫₀^∞ x^{s-1} f(x) dx`. For `Re s > 1`, summing over the dilates of `f` by the positive
integers multiplies the Mellin transform by the Riemann zeta function:
`𝓜(∑_{n ≥ 1} f(n x))(s) = ζ(s) 𝓜f(s)`. **Müntz's formula** continues this identity to the critical
strip: for `0 < Re s < 1`,

`ζ(s) 𝓜f(s) = ∫₀^∞ x^{s-1} (∑_{n ≥ 1} f(n x) - (1/x) ∫₀^∞ f) dx`.

It is proved here for `f` of bounded variation on `(0, ∞)` with `f(x) = O(x^{-b})` as `x → ∞` for
some `b > 1`; no continuity or differentiability is needed. Bounded variation bounds the bracket
near `0`, since `x ∑ f(n x)` is a Riemann sum for `∫₀^∞ f`. The two sides are then the same analytic
function on `0 < Re s < b`, once the pole at `s = 1` is removed.

Applied to `f(x) = e^{-x}`, this gives the Mellin transform `Γ(s) ζ(s)` of `1/(e^x - 1) - 1/x` on
`0 < Re s < 1`.

## Main results

* `HasMellin.tsum_comp_nat_add_one_mul`: `𝓜(∑_{n ≥ 1} f(n x))(s) = ζ(s) 𝓜f(s)` for `Re s > 1`.
* `BoundedVariationOn.mellinConvergent`: a function of bounded variation on `(0, ∞)` that is
  `O(x^{-b})` at infinity has a convergent Mellin transform on `0 < Re s < b`.
* `BoundedVariationOn.hasMellin_tsum_comp_nat_add_one_mul_sub`: Müntz's formula, for functions with
  values in a complex Banach space.
* `TauCeti.riemannZeta_mul_mellin_eq_integral`: Müntz's formula for complex-valued functions, as an
  equality of integrals.
* `TauCeti.hasMellin_one_div_exp_sub_one_sub_inv`: the Mellin transform of `1/(e^x - 1) - 1/x`.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, §4.1.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §2.11.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set TauCeti
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}

/-- If `f(x) = O(x^{-b})` as `x → ∞` with `b > 1`, then so is `∑_{n ≥ 1} f(n x)`. -/
private theorem isBigO_tsum_comp_nat_add_one_mul {b : ℝ} (hb : 1 < b)
    (hf : f =O[atTop] fun x : ℝ ↦ x ^ (-b)) :
    (fun x : ℝ ↦ ∑' n : ℕ, f ((n + 1) * x)) =O[atTop] fun x : ℝ ↦ x ^ (-b) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp hC
  have hsum : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-b) := by
    simpa using Real.summable_nat_add_rpow_iff (a := 1).mpr (neg_lt_neg hb)
  refine .of_bound (C * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-b)) ?_
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 0] with x hx hx₀
  rw [Real.norm_of_nonneg (by positivity), mul_right_comm]
  refine tsum_of_norm_bounded (hsum.hasSum.mul_left (C * x ^ (-b))) fun n ↦ ?_
  have hle : x ≤ (n + 1) * x := le_mul_of_one_le_left hx₀.le (by simp)
  have := hT _ (hx.trans hle)
  rwa [Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) hx₀.le,
    mul_comm (_ ^ _), ← mul_assoc] at this

variable [NormedSpace ℂ E] {s : ℂ}

/-- For `Re s > 1`, the Mellin transform of `∑_{n ≥ 1} f(n x)` is `ζ(s)` times that of `f`. -/
theorem HasMellin.tsum_comp_nat_add_one_mul [CompleteSpace E] {m : E} (h : HasMellin f s m)
    (hs : 1 < s.re) :
    HasMellin (fun x : ℝ ↦ ∑' n : ℕ, f ((n + 1) * x)) s (riemannZeta s • m) := by
  have hsum : Summable fun n : ℕ ↦ ‖(1 : ℂ)‖ * ((n : ℝ) + 1) ^ (-s.re) := by
    simpa using Real.summable_nat_add_rpow_iff (a := 1).mpr (neg_lt_neg hs)
  have hz : riemannZeta s = ∑' n : ℕ, (1 : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) := by
    simp [zeta_eq_tsum_one_div_nat_add_one_cpow hs, cpow_neg]
  rw [hz]
  simpa only [one_smul, mul_comm] using
    h.tsum_smul_comp_mul_right (fun n : ℕ ↦ n.cast_add_one_pos) hsum

/-- Let `S` be locally integrable on `(0, ∞)` and `O(x^{-b})` at infinity, and let `S(x) - x⁻¹ F(1)`
be bounded near `0`. If `𝓜S = ζ F` on `1 < Re z < b`, with `F` holomorphic on `0 < Re z < b`, then
`ζ F` is the continuation of `𝓜S` to `0 < Re z < b`, away from the pole at `1`. -/
private theorem mellinContAtZero_eq_riemannZeta_smul [CompleteSpace E] {S : ℝ → E} {F : ℂ → E}
    {b : ℝ} (hb : 1 < b) (hS : LocallyIntegrableOn S (Ioi 0))
    (hS₀ : (fun x : ℝ ↦ S x - ∑ k ∈ Finset.range 1, (x : ℂ) ^ ((k : ℂ) - 1) • F 1)
      =O[𝓝[>] 0] fun x : ℝ ↦ (x : ℂ) ^ (((1 : ℕ) : ℂ) - 1))
    (hSb : S =O[atTop] fun x : ℝ ↦ x ^ (-b))
    (hF : DifferentiableOn ℂ F {z | 0 < z.re ∧ z.re < b})
    (hSF : ∀ z : ℂ, 1 < z.re → z.re < b → HasMellin S z (riemannZeta z • F z))
    (hs₀ : 0 < s.re) (hsb : s.re < b) (hs : s ≠ 1) :
    mellinContAtZero S (fun _ ↦ F 1) (fun k ↦ (k : ℂ) - 1) 1 s = riemannZeta s • F s := by
  set G := mellinContAtZero S (fun _ ↦ F 1) (fun k ↦ (k : ℂ) - 1) 1 with hG
  set U : Set ℂ := {z | 0 < z.re ∧ z.re < b} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  have hUc : IsPreconnected U := ((convex_halfSpace_re_gt 0).inter
    (convex_halfSpace_re_lt b)).isPreconnected
  -- Multiplied by `z - 1`, both sides become holomorphic on the whole strip.
  let Φ : ℂ → E := fun z ↦ (z - 1) • (G z - (z - 1)⁻¹ • F 1) + F 1
  let Ψ : ℂ → E := fun z ↦ riemannZeta₁ z • F z
  have hΦ : DifferentiableOn ℂ Φ U := by
    have h := differentiableOn_mellinContAtZero_sub_sum (n := 1) hS hS₀ hSb
    refine ((differentiableOn_id.sub_const 1).smul (h.congr fun z _ ↦ ?_)
      |>.mono fun z hz ↦ ?_).add_const (F 1)
    · simp [hG, sub_eq_add_neg]
    · simpa [hU] using hz
  have hΨ : DifferentiableOn ℂ Ψ U := differentiable_riemannZeta₁.differentiableOn.smul hF
  have hΦG {z : ℂ} (hz : z ≠ 1) : Φ z = (z - 1) • G z := by
    simp [Φ, smul_sub, smul_inv_smul₀ (sub_ne_zero.mpr hz)]
  have hΨF {z : ℂ} (hz : z ≠ 1) : Ψ z = (z - 1) • riemannZeta z • F z := by
    rw [riemannZeta_eq_inv_sub_mul hz, mul_smul, smul_inv_smul₀ (sub_ne_zero.mpr hz)]
  -- To the right of `1` both sides are the Mellin transform of `S`.
  have hright {z : ℂ} (h₀ : 1 < z.re) (h₁ : z.re < b) : G z = riemannZeta z • F z := by
    obtain ⟨hconv, heq⟩ := hSF z h₀ h₁
    rw [← heq, ← mellinContAtZero_zero_eq_mellin hconv]
    exact mellinContAtZero_succ (by simpa using hconv.mono_set Ioc_subset_Ioi_self)
      (.inr (by simpa using h₀))
  obtain ⟨σ, hσ₁, hσb⟩ := exists_between hb
  have hnear : Φ =ᶠ[𝓝 (σ : ℂ)] Ψ := by
    filter_upwards [((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).mem_nhds
      (show (σ : ℂ) ∈ {z : ℂ | 1 < z.re} ∩ {z : ℂ | z.re < b} from ⟨by simpa, by simpa⟩)]
      with z ⟨h₀, h₁⟩
    have hz : z ≠ 1 := by rintro rfl; simp at h₀
    rw [hΦG hz, hΨF hz, hright h₀ h₁]
  have h := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hΦ.analyticOnNhd hUo)
    (hΨ.analyticOnNhd hUo) hUc
    (show (σ : ℂ) ∈ U from ⟨by simpa using one_pos.trans hσ₁, by simpa⟩) hnear ⟨hs₀, hsb⟩
  rw [hΦG hs, hΨF hs] at h
  exact smul_right_injective E (sub_ne_zero.mpr hs) h

namespace BoundedVariationOn

/-- If `f` has bounded variation on `(0, ∞)` and `f(x) = O(x^{-b})` as `x → ∞`, its Mellin transform
converges absolutely on the strip `0 < Re s < b`. -/
theorem mellinConvergent (hf : BoundedVariationOn f (Ioi 0)) {b : ℝ}
    (hfb : f =O[atTop] fun x : ℝ ↦ x ^ (-b)) (hs₀ : 0 < s.re) (hsb : s.re < b) :
    MellinConvergent f s := by
  have h₀ : f =O[𝓝[>] 0] fun x : ℝ ↦ x ^ (-(0 : ℝ)) := by
    refine .of_bound (‖f 1‖ + (eVariationOn f (Ioi 0)).toReal) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h := hf.dist_le hx (mem_Ioi.mpr one_pos)
    rw [dist_eq_norm] at h
    simpa using (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right h ‖f 1‖)
  exact mellinConvergent_of_isBigO_rpow
    (hf.locallyBoundedVariationOn.locallyIntegrableOn isOpen_Ioi) hfb hsb h₀ hs₀

/-- **Riemann sums near `0`.** The difference `∑_{n ≥ 1} f(n x) - (1/x) ∫₀^∞ f` is bounded by the
variation of `f`. -/
private theorem norm_tsum_comp_sub_le [CompleteSpace E] (hf : BoundedVariationOn f (Ioi 0))
    (hf₁ : MellinConvergent f 1) {x : ℝ} (hx : 0 < x) :
    ‖∑' n : ℕ, f ((n + 1) * x) - (x : ℂ)⁻¹ • mellin f 1‖ ≤ (eVariationOn f (Ioi 0)).toReal := by
  have hi : IntegrableOn f (Ioi 0) := by simpa [MellinConvergent] using hf₁
  have h := hf.norm_smul_tsum_sub_integral_Ioi_le hi hx
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have heq : x • ∑' n : ℕ, f (0 + (n + 1) * x) - ∫ t in Ioi 0, f t =
      (x : ℂ) • (∑' n : ℕ, f ((n + 1) * x) - (x : ℂ)⁻¹ • mellin f 1) := by
    simp [mellin, smul_sub, smul_inv_smul₀ hx']
  rw [heq, norm_smul, norm_real, Real.norm_of_nonneg hx.le] at h
  exact le_of_mul_le_mul_left h hx

/-- **Müntz's formula.** Let `f` be of bounded variation on `(0, ∞)`, with `f(x) = O(x^{-b})` as
`x → ∞` for some `b > 1`. On the strip `0 < Re s < 1` the Mellin transform of
`∑_{n ≥ 1} f(n x) - (1/x) ∫₀^∞ f` converges absolutely and equals `ζ(s) 𝓜f(s)`. Here `∫₀^∞ f` is
written as `mellin f 1`. -/
theorem hasMellin_tsum_comp_nat_add_one_mul_sub [CompleteSpace E]
    (hf : BoundedVariationOn f (Ioi 0)) {b : ℝ} (hb : 1 < b)
    (hfb : f =O[atTop] fun x : ℝ ↦ x ^ (-b)) (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    HasMellin (fun x : ℝ ↦ ∑' n : ℕ, f ((n + 1) * x) - (x : ℂ)⁻¹ • mellin f 1) s
      (riemannZeta s • mellin f s) := by
  have hF (z : ℂ) (h₀ : 0 < z.re) (h₁ : z.re < b) : MellinConvergent f z :=
    hf.mellinConvergent hfb h₀ h₁
  let S : ℝ → E := fun x ↦ ∑' n : ℕ, f ((n + 1) * x)
  have hSF (z : ℂ) (h₀ : 1 < z.re) (h₁ : z.re < b) :
      HasMellin S z (riemannZeta z • mellin f z) :=
    HasMellin.tsum_comp_nat_add_one_mul ⟨hF z (one_pos.trans h₀) h₁, rfl⟩ h₀
  obtain ⟨σ, hσ₁, hσb⟩ := exists_between hb
  have hS : LocallyIntegrableOn S (Ioi 0) :=
    MellinConvergent.locallyIntegrableOn (hSF σ (by simpa) (by simpa)).1
  have hSb : S =O[atTop] fun x : ℝ ↦ x ^ (-b) := isBigO_tsum_comp_nat_add_one_mul hb hfb
  have hrem (x : ℝ) : S x - ∑ k ∈ Finset.range 1, (x : ℂ) ^ ((k : ℂ) - 1) • mellin f 1 =
      S x - (x : ℂ)⁻¹ • mellin f 1 := by
    simp [cpow_neg_one]
  have hS₀ : (fun x : ℝ ↦ S x - ∑ k ∈ Finset.range 1, (x : ℂ) ^ ((k : ℂ) - 1) • mellin f 1)
      =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
    refine .of_bound (eVariationOn f (Ioi 0)).toReal ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hrem]
    simpa using hf.norm_tsum_comp_sub_le (hF 1 (by simp) (by simpa)) hx
  have hdiff : DifferentiableOn ℂ (mellin f) {z | 0 < z.re ∧ z.re < b} :=
    differentiableOn_mellin fun σ hσ ↦ hF σ (by simpa using hσ.1) (by simpa using hσ.2)
  have hsb : s.re < b := hs₁.trans hb
  have hcont := mellinContAtZero_eq_riemannZeta_smul hb hS (by simpa using hS₀.norm_right) hSb
    hdiff hSF hs₀ hsb (by rintro rfl; simp at hs₁)
  rw [← hcont]
  refine (hasMellin_congr fun x _ ↦ hrem x).mp (hasMellin_sub_sum_mellinContAtZero
    (integrableOn_Ioc_cpow_smul_of_isBigO (hS.sub (locallyIntegrableOn_sum_cpow_smul _ _ 1))
      (by simpa using hS₀) hs₀) (integrableOn_Ioi_cpow_smul_of_isBigO hS hSb hsb) ?_)
  simpa using hs₁

end BoundedVariationOn

namespace TauCeti

/-- **Müntz's formula** for complex-valued functions. Let `f` be of bounded variation on `(0, ∞)`,
with `f(x) = O(x^{-b})` as `x → ∞` for some `b > 1`. For `0 < Re s < 1` the integral on the right
converges absolutely, and `ζ(s) 𝓜f(s) = ∫₀^∞ x^{s-1} (∑_{n ≥ 1} f(n x) - (1/x) ∫₀^∞ f) dx`. Here
`∫₀^∞ f` is written as `mellin f 1`. -/
theorem riemannZeta_mul_mellin_eq_integral {f : ℝ → ℂ} {b : ℝ} (hb : 1 < b)
    (hf : BoundedVariationOn f (Ioi 0)) (hfb : f =O[atTop] fun x : ℝ ↦ x ^ (-b))
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) *
        (∑' n : ℕ, f (((n : ℝ) + 1) * x) - mellin f 1 / x)) (Ioi 0) ∧
      riemannZeta s * mellin f s = ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (s - 1) *
        (∑' n : ℕ, f (((n : ℝ) + 1) * x) - mellin f 1 / x) := by
  have h := hf.hasMellin_tsum_comp_nat_add_one_mul_sub hb hfb hs₀ hs₁
  simp only [HasMellin, MellinConvergent, mellin, smul_eq_mul, inv_mul_eq_div] at h ⊢
  exact ⟨h.1, h.2.symm⟩

/-- For `0 < Re s < 1`, the Mellin transform of `1/(e^x - 1) - 1/x` is `Γ(s) ζ(s)`. This continues
to the critical strip the transform `Γ(s) ζ(s)` of `1/(e^x - 1)` on `Re s > 1`. -/
theorem hasMellin_one_div_exp_sub_one_sub_inv (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    HasMellin (fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) - 1) - 1 / (x : ℂ)) s
      (Gamma s * riemannZeta s) := by
  have hbv : BoundedVariationOn (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) (Ioi 0) := by
    have hmono : MonotoneOn (fun x : ℝ ↦ -Real.exp (-x)) (Ioi 0) := fun x _ y _ hxy ↦ by
      dsimp only; gcongr
    have h := (-ofRealCLM).lipschitzWith.comp_boundedVariationOn
      (hmono.boundedVariationOn (C := 1) fun x (hx : 0 < x) ↦ by
        simpa [abs_of_pos (Real.exp_pos _)] using hx.le)
    simpa [Function.comp_def] using h
  have hO : (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) =O[atTop] fun x : ℝ ↦ x ^ (-2 : ℝ) := by
    have h := (isLittleO_exp_neg_mul_rpow_atTop one_pos (-2)).isBigO
    simpa using (isBigO_ofReal_left.mpr h)
  have hsum : EqOn (fun x : ℝ ↦ ∑' n : ℕ, (Real.exp (-((n + 1) * x)) : ℂ) -
      (x : ℂ)⁻¹ • mellin (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) 1)
      (fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) - 1) - 1 / (x : ℂ)) (Ioi 0) := fun x (hx : 0 < x) ↦ by
    have hgeom := (hasSum_exp_neg_natCast_add_one_mul (z := x) (by simpa using hx)).tsum_eq
    have hone := (hasMellin_exp_neg (z := 1) (by simp)).2
    simp_all
  have h := hbv.hasMellin_tsum_comp_nat_add_one_mul_sub one_lt_two hO hs₀ hs₁
  rw [(hasMellin_exp_neg hs₀).2, smul_eq_mul, mul_comm] at h
  exact (hasMellin_congr hsum).mp h

end TauCeti
