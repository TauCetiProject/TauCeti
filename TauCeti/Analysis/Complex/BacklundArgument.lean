/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.Analysis.Meromorphic.Counting.Jensen
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ContinuousAngle

/-!
# Backlund's horizontal argument bound

A continuous angle can vary by at most π between consecutive zeros of its cosine. Applying
Jensen's inequality to the analytic reflection of the real part bounds the variation along a
horizontal segment.

## References

* R. J. Backlund, *Über die Nullstellen der Riemannschen Zetafunktion*, Acta Math. 41 (1918).
* Axiom Math, `ZetaZerosV2`,
  [`ArgumentVariation.lean`](https://github.com/AxiomMath/ZetaZerosV2/blob/1d7edeb4e67096f9da1b37cd4b763e8b73886655/ZetaZeros/ZeroCount/ArgumentVariation.lean#L148-L224)
  and [`Backlund.lean`](https://github.com/AxiomMath/ZetaZerosV2/blob/1d7edeb4e67096f9da1b37cd4b763e8b73886655/ZetaZeros/ZeroCount/Backlund.lean#L168-L304)
  (prior formalization of the sign-change count and its zeta application).
-/

public section

open Complex Metric Set
open scoped ComplexConjugate

namespace TauCeti

private noncomputable def reflectedRealPart (T : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (f (z + T * I) + conj (f (conj z + T * I))) / 2

private theorem reflectedRealPart_ofReal (T : ℝ) (f : ℂ → ℂ) (x : ℝ) :
    reflectedRealPart T f x = ((f (x + T * I)).re : ℂ) := by
  simp only [reflectedRealPart, conj_ofReal]
  apply Complex.ext <;> simp

private theorem analyticOnNhd_reflectedRealPart {a T R : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall ((a : ℂ) + T * I) R)) :
    AnalyticOnNhd ℂ (reflectedRealPart T f) (closedBall (a : ℂ) R) := by
  have hshift : AnalyticOnNhd ℂ (fun z ↦ f (z + T * I)) (closedBall (a : ℂ) R) := by
    intro z hz
    have hs : AnalyticAt ℂ (fun w : ℂ ↦ w + T * I) z := analyticAt_id.add analyticAt_const
    exact (hf (z + T * I) (by rwa [mem_closedBall, dist_add_right])).comp_of_eq hs rfl
  intro z hz
  have hconj : conj z ∈ closedBall (a : ℂ) R := by
    simpa only [mem_closedBall, dist_conj_comm, conj_ofReal] using hz
  exact ((hshift z hz).add (analyticAt_conj_conj_iff.mpr (hshift _ hconj))).div_const

private theorem norm_reflectedRealPart_le {a T R M : ℝ} {f : ℂ → ℂ}
    (hM : ∀ z ∈ sphere ((a : ℂ) + T * I) R, ‖f z‖ ≤ M) {z : ℂ}
    (hz : z ∈ sphere (a : ℂ) R) : ‖reflectedRealPart T f z‖ ≤ M := by
  have hconj : conj z ∈ sphere (a : ℂ) R := by
    simpa only [mem_sphere, dist_conj_comm, conj_ofReal] using hz
  have h₁ := hM (z + T * I) (by rwa [mem_sphere, dist_add_right])
  have h₂ := hM (conj z + T * I) (by rwa [mem_sphere, dist_add_right])
  rw [reflectedRealPart, norm_div, Complex.norm_two, div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj]
  linarith

private theorem pos_of_norm_le_on_sphere {g : ℂ → ℂ} {a : ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall a R)) (hga : g a ≠ 0)
    (hbound : ∀ z ∈ sphere a R, ‖g z‖ ≤ M) : 0 < M := by
  have hgcl : DiffContOnCl ℂ g (ball a R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball a hR.ne']
    exact hg.differentiableOn
  exact (norm_pos_iff.mpr hga).trans_le
    (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hgcl
      (by simpa only [frontier_ball a hR.ne'] using hbound)
      (mem_of_mem_of_subset (mem_ball_self hR) subset_closure))

/-- Backlund's argument bound on a horizontal segment. The input `θ` is any continuous
argument on the segment. `M` is any upper bound for the boundary modulus. -/
theorem abs_sub_continuousArgument_le_backlund {a b T R M : ℝ}
    {f : ℂ → ℂ} {θ : ℝ → ℝ}
    (hab : b < a) (hR : a - b < R)
    (hf : AnalyticOnNhd ℂ f (closedBall ((a : ℂ) + T * I) R))
    (hne : (f ((a : ℂ) + T * I)).re ≠ 0)
    (hM : ∀ z ∈ sphere ((a : ℂ) + T * I) R, ‖f z‖ ≤ M)
    (hθ : ContinuousOn θ (Icc b a))
    (harg : ∀ x ∈ Icc b a, (‖f ((x : ℂ) + T * I)‖ : ℂ) *
      Complex.exp ((θ x : ℂ) * I) = f ((x : ℂ) + T * I)) :
    |θ a - θ b| ≤ (1 + Real.log (M / |(f ((a : ℂ) + T * I)).re|) /
      Real.log (R / (a - b))) * Real.pi := by
  let g := reflectedRealPart T f
  have hpos : 0 < a - b := sub_pos.mpr hab
  have hg := analyticOnNhd_reflectedRealPart (a := a) (T := T) hf
  have hga : g a ≠ 0 := by simpa [g, reflectedRealPart_ofReal] using hne
  have hgbound := fun z hz ↦ norm_reflectedRealPart_le (T := T) hM (z := z) hz
  have hRpos := hpos.trans hR
  have hMpos := pos_of_norm_le_on_sphere hRpos hg hga hgbound
  let G (z : ℂ) := g z / (M : ℂ)
  have hG : AnalyticOnNhd ℂ G (closedBall (a : ℂ) R) := fun z hz ↦ (hg z hz).div_const
  have hGa : G a ≠ 0 := div_ne_zero hga (by exact_mod_cast hMpos.ne')
  have hGn : ∀ z ∈ sphere (a : ℂ) R, ‖G z‖ ≤ 1 := by
    intro z hz
    dsimp only [G]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos, div_le_one hMpos]
    exact hgbound z hz
  obtain ⟨hfin, hcount⟩ := hG.ncard_zeros_le_zeroCount (convex_closedBall _ _).isPreconnected
    ⟨a, mem_closedBall_self hRpos.le, hGa⟩ (isCompact_closedBall (a : ℂ) (a - b))
    (closedBall_subset_closedBall hR.le)
  let Z := {x : ℝ | x ∈ Ioo b a ∧ Real.cos (θ x) = 0}
  let K := {z : ℂ | z ∈ closedBall (a : ℂ) (a - b) ∧ G z = 0}
  have hmap : Complex.ofReal '' Z ⊆ K := by
    rintro z ⟨x, ⟨hx, hzero⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hx.2)]
      linarith [hx.1]
    · have hreal := congrArg Complex.re (harg x ⟨hx.1.le, hx.2.le⟩)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, hzero, mul_zero] at hreal
      simp [G, g, reflectedRealPart_ofReal, ← hreal]
  have hZ := (hfin.subset hmap).of_finite_image Complex.ofReal_injective.injOn
  have hn := Set.ncard_le_ncard hmap hfin
  rw [Set.ncard_image_of_injective _ Complex.ofReal_injective] at hn
  have hJ := hG.zeroCount_le hpos hR le_rfl hGa hGn (closedBall (a : ℂ) R)
    (S := closedBall (a : ℂ) (a - b)) subset_rfl
  have hnorm : ‖G a‖ = |(f ((a : ℂ) + T * I)).re| / M := by
    simp [G, g, reflectedRealPart_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
  rw [hnorm, one_div_div] at hJ
  have hcount' : (Z.ncard : ℝ) ≤ _ := calc
    (Z.ncard : ℝ) ≤ (zeroCount G (closedBall (a : ℂ) R) (closedBall (a : ℂ) (a - b)) : ℝ) := by
      exact_mod_cast hn.trans hcount
    _ ≤ _ := hJ
  refine (abs_sub_le_ncard_add_one_mul_pi hab.le hθ hZ).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [hcount']) Real.pi_pos.le

end TauCeti
