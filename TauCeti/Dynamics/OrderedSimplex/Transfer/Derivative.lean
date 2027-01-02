/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.OrderedSimplex.Contraction
public import TauCeti.Dynamics.OrderedSimplex.Transfer.Basic

import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Topology.Algebra.InfiniteSum.PiProd

/-!
# The Ionescu-Tulcea–Marinescu inequality for the simplex transfer operator

For `Re s > 1`, the iterates of the transfer operator `L_s` preserve continuously differentiable
functions on the ordered simplex `Δ`. For such a function `f` and `w ∈ Δ`, they satisfy the
two-norm inequality
`‖D (L_s^m f) w‖ ≤ C ‖s‖ L_{Re s}^m ‖f‖ w + D ρ^m L_{Re s}^m ‖Df‖ w`,
with `C ≥ 0`, `D ≥ 1` and `0 < ρ < 1` depending only on the dimension. This inequality is the input
for the spectral analysis of the transfer operators on `C¹(Δ; ℂ)`.

## Main results

* `TauCeti.contDiffOn_transferOp_iterate`: for `Re s > 1`, every iterate of the transfer operator
  preserves continuously differentiable functions on the ordered simplex.
* `TauCeti.hasFDerivWithinAt_transferOp_iterate`, `TauCeti.fderivWithin_transferOp_iterate`:
  for `Re s > 1` and `f` of class `C¹` on the simplex, the derivative of an iterate is the
  sum of the within-derivatives of its word terms.
* `TauCeti.contDiffOn_exp_wordDelay_mul`: a weighted word term preserves the input's order of
  continuous differentiability on the simplex.
* `TauCeti.hasFDerivWithinAt_exp_wordDelay_mul`, `TauCeti.fderivWithin_exp_wordDelay_mul`, and
  `TauCeti.norm_fderivWithin_exp_wordDelay_mul_le`:
  the formula and bound for a single word-term derivative when `f` is differentiable within
  the simplex at the word image.
* `TauCeti.summable_bound_norm_fderivWithin_exp_wordDelay_mul`: for `Re s > 1` and `f`
  differentiable on the simplex with bounds on its values and within-derivatives, an explicit
  uniform summable majorant for the norms of the word-term within-derivatives.
* `TauCeti.summable_norm_fderivWithin_exp_wordDelay_mul`: for `Re s > 1` and `f` of class
  `C¹` on the simplex, pointwise summability of these norms.
* `TauCeti.norm_fderivWithin_transferOp_iterate_le`: for `Re s > 1` and `f` of class `C¹`
  on the simplex, the within-derivative of `L_s^m f` satisfies the two-norm inequality
  with explicit constants at every evaluation point.
* `TauCeti.exists_norm_fderivWithin_transferOp_iterate_le`: for `Re s > 1`, the iterates preserve
  `C¹` functions and satisfy the Ionescu-Tulcea–Marinescu inequality.

## References

* A. Gamburd, M. Magee, R. Ronan, *An asymptotic formula for integer points on Markoff–Hurwitz
  varieties*, Ann. of Math. 190 (2019), Lemma 46.
-/

public section

open Set Filter
open scoped ComplexOrder Topology

namespace TauCeti

variable {d : ℕ}

/-- If `f` is `Cⁿ` on the ordered simplex, the exponential word weight times
`f` composed with the word map is also `Cⁿ` there. -/
theorem contDiffOn_exp_wordDelay_mul (u : List (ℕ × Fin d)) (s : ℂ) {n : WithTop ℕ∞}
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ n f (orderedSimplex d)) :
    ContDiffOn ℝ n (fun y => Complex.exp (-s * wordDelay u y) * f (wordMap u y))
      (orderedSimplex d) := by
  have he := ((Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_wordDelay u n)).const_smul (-s)).cexp
  exact he.mul (hf.comp (contDiffOn_wordMap u n) (mapsTo_wordMap u))

/-- If `f` is differentiable within the ordered simplex at `wordMap u x`, the weighted word
term has a within-derivative at `x` given by the weighted derivative of `f ∘ wordMap u` plus
its value times the derivative of the exponential weight. -/
theorem hasFDerivWithinAt_exp_wordDelay_mul (u : List (ℕ × Fin d)) (s : ℂ)
    {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hf : DifferentiableWithinAt ℝ f (orderedSimplex d) (wordMap u x)) :
    HasFDerivWithinAt (fun y => Complex.exp (-s * wordDelay u y) * f (wordMap u y))
      (Complex.exp (-s * wordDelay u x) •
          ((fderivWithin ℝ f (orderedSimplex d) (wordMap u x)).comp
            (fderivWithin ℝ (wordMap u) (orderedSimplex d) x)) +
        f (wordMap u x) •
          (Complex.exp (-s * wordDelay u x) •
            ((-s) • Complex.ofRealCLM.comp
              (fderivWithin ℝ (wordDelay u) (orderedSimplex d) x))))
      (orderedSimplex d) x := by
  by_cases hx : x ∈ orderedSimplex d
  · have hT := ((contDiffOn_wordDelay u 1).differentiableOn one_ne_zero x hx).hasFDerivWithinAt
    have hF := ((contDiffOn_wordMap u 1).differentiableOn one_ne_zero x hx).hasFDerivWithinAt
    have hc : HasFDerivWithinAt (fun y => (wordDelay u y : ℂ))
        (Complex.ofRealCLM.comp (fderivWithin ℝ (wordDelay u) (orderedSimplex d) x))
        (orderedSimplex d) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt x hT).congr'
        (fun y _ => (Complex.ofRealCLM_apply (wordDelay u y)).symm) hx
    exact (hc.const_mul (-s)).cexp.mul
      (hf.hasFDerivWithinAt.comp x hF (mapsTo_wordMap u))
  · exact .of_notMem_closure (by simpa only [(isClosed_orderedSimplex d).closure_eq] using hx)

/-- If `f` is differentiable within the ordered simplex at `wordMap u x`, the within-derivative
at `x` is the weighted derivative of `f ∘ wordMap u` plus its value times the derivative of
the exponential weight. The within-derivative is zero off the simplex. -/
theorem fderivWithin_exp_wordDelay_mul (u : List (ℕ × Fin d)) (s : ℂ)
    {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hf : DifferentiableWithinAt ℝ f (orderedSimplex d) (wordMap u x)) :
    fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay u y) * f (wordMap u y))
        (orderedSimplex d) x =
      Complex.exp (-s * wordDelay u x) •
          ((fderivWithin ℝ f (orderedSimplex d) (wordMap u x)).comp
            (fderivWithin ℝ (wordMap u) (orderedSimplex d) x)) +
        f (wordMap u x) •
          (Complex.exp (-s * wordDelay u x) •
            ((-s) • Complex.ofRealCLM.comp
              (fderivWithin ℝ (wordDelay u) (orderedSimplex d) x))) := by
  by_cases hx : x ∈ orderedSimplex d
  · exact (hasFDerivWithinAt_exp_wordDelay_mul u s hf).fderivWithin
      (uniqueDiffOn_orderedSimplex d x hx)
  · have hnot : x ∉ closure (orderedSimplex d) := by
      simpa only [(isClosed_orderedSimplex d).closure_eq] using hx
    ext1 v
    simp [fderivWithin_zero_of_notMem_closure hnot]

/-- If `f` is differentiable within the ordered simplex at `wordMap u x`, the norm of the
within-derivative of the word term `exp (-s T_u) f ∘ F_u` at `x` is bounded using the
word-delay derivative bound and the contraction bound for the word map. -/
theorem norm_fderivWithin_exp_wordDelay_mul_le (u : List (ℕ × Fin d)) (s : ℂ)
    {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hf : DifferentiableWithinAt ℝ f (orderedSimplex d) (wordMap u x)) :
    ‖fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay u y) * f (wordMap u y))
        (orderedSimplex d) x‖ ≤
      Real.exp (-s.re * wordDelay u x) *
        (wordDelayDerivBound d * ‖s‖ * ‖f (wordMap u x)‖ +
          (8 * ((d : ℝ) + 1) ^ 2) * contractionRatio d ^ u.length *
            ‖fderivWithin ℝ f (orderedSimplex d) (wordMap u x)‖) := by
  rw [fderivWithin_exp_wordDelay_mul u s hf]
  set C : ℝ := wordDelayDerivBound d
  have h₁ :
      ‖(fderivWithin ℝ f (orderedSimplex d) (wordMap u x)).comp
        (fderivWithin ℝ (wordMap u) (orderedSimplex d) x)‖ ≤
      ‖fderivWithin ℝ f (orderedSimplex d) (wordMap u x)‖ *
        ((8 * ((d : ℝ) + 1) ^ 2) * contractionRatio d ^ u.length) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hw := norm_fderivWithin_wordMap_le (x := x) u
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  have h₂ :
      ‖Complex.ofRealCLM.comp (fderivWithin ℝ (wordDelay u) (orderedSimplex d) x)‖ ≤ C := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
    exact norm_fderivWithin_wordDelay_le (x := x) u
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, norm_neg, Complex.norm_exp_mul_ofReal, Complex.neg_re]
  calc
    _ ≤ Real.exp (-s.re * wordDelay u x) *
          (‖fderivWithin ℝ f (orderedSimplex d) (wordMap u x)‖ *
            ((8 * ((d : ℝ) + 1) ^ 2) * contractionRatio d ^ u.length)) +
        ‖f (wordMap u x)‖ * (Real.exp (-s.re * wordDelay u x) * (‖s‖ * C)) := by
      gcongr
    _ = _ := by ring

/-- For `Re s > 1` and `f` differentiable on the ordered simplex, bounds `K₀` on its norm
and `K₁` on its within-derivative norm there give an explicit summable product majorant
for the within-derivatives of the length-`m` word terms, uniform over the simplex. -/
theorem summable_bound_norm_fderivWithin_exp_wordDelay_mul {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : DifferentiableOn ℝ f (orderedSimplex d)) {K₀ K₁ : ℝ}
    (hK₀ : ∀ y ∈ orderedSimplex d, ‖f y‖ ≤ K₀)
    (hK₁ : ∀ y ∈ orderedSimplex d, ‖fderivWithin ℝ f (orderedSimplex d) y‖ ≤ K₁)
    (m : ℕ) :
    let U : (Fin m → ℕ × Fin d) → ℝ := fun u =>
      (∏ i : Fin m, ((((u i).1 : ℝ) + 3) / 2) ^ (-s.re)) *
        (wordDelayDerivBound d * ‖s‖ * K₀ +
          (8 * ((d : ℝ) + 1) ^ 2) * contractionRatio d ^ m * K₁)
    Summable U ∧ ∀ u, ∀ w ∈ orderedSimplex d,
      ‖fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay (List.ofFn u) y) *
          f (wordMap (List.ofFn u) y)) (orderedSimplex d) w‖ ≤ U u := by
  set C : ℝ := wordDelayDerivBound d
  have hC : 0 ≤ C := wordDelayDerivBound_nonneg d
  set B : (Fin m → ℕ × Fin d) → ℝ := fun u =>
    ∏ i : Fin m, ((((u i).1 : ℝ) + 3) / 2) ^ (-s.re)
  set M : ℝ := C * ‖s‖ * K₀ +
    (8 * ((d : ℝ) + 1) ^ 2) * contractionRatio d ^ m * K₁
  have hU : Summable fun u => B u * M :=
    (Summable.prod_pi_of_nonneg (ι := Fin m) (κ := fun _ => ℕ × Fin d)
      (fun _ => summable_add_three_div_two_rpow (d := d) hs)
      (fun _ _ => by positivity)).mul_right M
  have hbound : ∀ u, ∀ x ∈ orderedSimplex d,
      ‖fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay (List.ofFn u) y) *
          f (wordMap (List.ofFn u) y)) (orderedSimplex d) x‖ ≤ B u * M := by
    intro u x hx
    have hux := wordMap_mem_orderedSimplex (List.ofFn u) hx
    have he : Real.exp (-s.re * wordDelay (List.ofFn u) x) ≤ B u := by
      simpa [B, List.map_ofFn, List.prod_ofFn, Function.comp_def] using
        exp_neg_mul_wordDelay_le_prod (σ := s.re) (by linarith) (List.ofFn u) hx
    refine (norm_fderivWithin_exp_wordDelay_mul_le (List.ofFn u) s (hf _ hux)).trans ?_
    rw [List.length_ofFn]
    refine mul_le_mul he ?_ ?_ (Finset.prod_nonneg fun _ _ => by positivity)
    · exact add_le_add
        (mul_le_mul_of_nonneg_left (hK₀ _ hux) (by positivity))
        (mul_le_mul_of_nonneg_left (hK₁ _ hux)
          (by have := (contractionRatio_pos d).le; positivity))
    · exact add_nonneg (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _))
        (mul_nonneg (by have := (contractionRatio_pos d).le; positivity) (norm_nonneg _))
  exact ⟨hU, hbound⟩

/-- For `Re s > 1` and `f` continuously differentiable on the ordered simplex, the norms
of the within-derivatives of the length-`m` word terms are summable at every evaluation
point. Outside the simplex these within-derivatives vanish. -/
theorem summable_norm_fderivWithin_exp_wordDelay_mul {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ)
    (w : Fin d → ℝ) :
    Summable fun u : Fin m → ℕ × Fin d =>
      ‖fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay (List.ofFn u) y) *
          f (wordMap (List.ofFn u) y)) (orderedSimplex d) w‖ := by
  by_cases hw : w ∈ orderedSimplex d
  · obtain ⟨_, hK₀⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn hf.continuousOn
    obtain ⟨_, hK₁⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn
      (hf.continuousOn_fderivWithin (uniqueDiffOn_orderedSimplex d) le_rfl)
    obtain ⟨hU, hbound⟩ := summable_bound_norm_fderivWithin_exp_wordDelay_mul hs
      (hf.differentiableOn one_ne_zero) hK₀ hK₁ m
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => hbound u w hw) hU
  · have hnot : w ∉ closure (orderedSimplex d) := by
      simpa only [(isClosed_orderedSimplex d).closure_eq] using hw
    simp only [fderivWithin_zero_of_notMem_closure hnot, norm_zero, summable_zero]

private theorem hasFDerivWithinAt_tsum_exp_wordDelay_mul {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ) :
    (∀ w ∈ orderedSimplex d,
      HasFDerivWithinAt
        (fun y => ∑' u : Fin m → ℕ × Fin d,
          Complex.exp (-s * wordDelay (List.ofFn u) y) * f (wordMap (List.ofFn u) y))
        (∑' u : Fin m → ℕ × Fin d,
        fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay (List.ofFn u) y) *
          f (wordMap (List.ofFn u) y)) (orderedSimplex d) w)
        (orderedSimplex d) w) ∧
      ContinuousOn (fun w => ∑' u : Fin m → ℕ × Fin d,
        fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay (List.ofFn u) y) *
          f (wordMap (List.ofFn u) y)) (orderedSimplex d) w)
        (orderedSimplex d) := by
  obtain ⟨K₀, hK₀⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨_, hK₁⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn
    (hf.continuousOn_fderivWithin (uniqueDiffOn_orderedSimplex d) le_rfl)
  have hDiff (u : Fin m → ℕ × Fin d) := contDiffOn_exp_wordDelay_mul (List.ofFn u) s hf
  obtain ⟨hU, hbound⟩ := summable_bound_norm_fderivWithin_exp_wordDelay_mul hs
    (hf.differentiableOn one_ne_zero) hK₀ hK₁ m
  refine ⟨fun w hw => ?_, continuousOn_tsum
    (fun u => (hDiff u).continuousOn_fderivWithin (uniqueDiffOn_orderedSimplex d) le_rfl)
    hU hbound⟩
  refine (convex_orderedSimplex d).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
    (l := (atTop : Filter (Finset (Fin m → ℕ × Fin d))))
    (f := fun t y => ∑ u ∈ t,
      Complex.exp (-s * wordDelay (List.ofFn u) y) * f (wordMap (List.ofFn u) y))
    (f' := fun t w => ∑ u ∈ t,
      fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay (List.ofFn u) y) *
          f (wordMap (List.ofFn u) y)) (orderedSimplex d) w)
    (tendstoUniformlyOn_tsum hU hbound).tendstoLocallyUniformlyOn ?_ ?_ hw
  · intro t y hy
    exact HasFDerivWithinAt.fun_sum fun u _ =>
      ((hDiff u).differentiableOn one_ne_zero y hy).hasFDerivWithinAt
  · intro y hy
    exact (summable_norm_exp_wordDelay_mul hs hK₀ m hy).of_norm.hasSum

/-- For `Re s > 1` and `f` continuously differentiable on the ordered simplex, the sum of the
within-derivatives of the word terms is a derivative within the simplex of an iterate of the
transfer operator. Outside the simplex this holds because the simplex is closed. -/
theorem hasFDerivWithinAt_transferOp_iterate {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ)
    (w : Fin d → ℝ) :
    HasFDerivWithinAt ((transferOp d s)^[m] f)
      (∑' u : Fin m → ℕ × Fin d,
        fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay (List.ofFn u) y) *
          f (wordMap (List.ofFn u) y)) (orderedSimplex d) w)
      (orderedSimplex d) w := by
  by_cases hw : w ∈ orderedSimplex d
  · obtain ⟨K₀, hK₀⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn hf.continuousOn
    exact ((hasFDerivWithinAt_tsum_exp_wordDelay_mul hs hf m).1 w hw).congr'
      (fun y hy => transferOp_iterate_apply hs hK₀ m hy) hw
  · exact .of_notMem_closure (by simpa only [(isClosed_orderedSimplex d).closure_eq]
      using hw)

/-- For `Re s > 1` and `f` continuously differentiable on the ordered simplex, the derivative
within the simplex of an iterate of the transfer operator is the sum of the within-derivatives
of its word terms. Outside the simplex all these derivatives are zero. -/
theorem fderivWithin_transferOp_iterate {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ)
    (w : Fin d → ℝ) :
    fderivWithin ℝ ((transferOp d s)^[m] f) (orderedSimplex d) w =
      ∑' u : Fin m → ℕ × Fin d,
        fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay (List.ofFn u) y) *
          f (wordMap (List.ofFn u) y)) (orderedSimplex d) w := by
  by_cases hw : w ∈ orderedSimplex d
  · exact (hasFDerivWithinAt_transferOp_iterate hs hf m w).fderivWithin
      (uniqueDiffOn_orderedSimplex d w hw)
  · have hnot : w ∉ closure (orderedSimplex d) := by
      simpa only [(isClosed_orderedSimplex d).closure_eq] using hw
    simp only [fderivWithin_zero_of_notMem_closure hnot, tsum_zero]

/-- For `1 < Re s`, every iterate of the transfer operator preserves continuously differentiable
functions on the ordered simplex. -/
theorem contDiffOn_transferOp_iterate {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ) :
    ContDiffOn ℝ 1 ((transferOp d s)^[m] f) (orderedSimplex d) := by
  have hcont := (hasFDerivWithinAt_tsum_exp_wordDelay_mul hs hf m).2
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_orderedSimplex d)]
  refine ⟨fun w _ => (hasFDerivWithinAt_transferOp_iterate hs hf m w).differentiableWithinAt,
    fun h => ?_, ?_⟩
  · exact absurd h (by simp)
  · rw [contDiffOn_zero]
    exact hcont.congr fun w _ => fderivWithin_transferOp_iterate hs hf m w

/-- For `Re s > 1` and `f` continuously differentiable on the ordered simplex, the
within-derivative of an iterate satisfies the two-norm inequality with explicit constants
at every evaluation point. It is zero off the simplex. -/
theorem norm_fderivWithin_transferOp_iterate_le {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ)
    (w : Fin d → ℝ) :
    ‖fderivWithin ℝ ((transferOp d s)^[m] f) (orderedSimplex d) w‖ ≤
      wordDelayDerivBound d * ‖s‖ *
          ((transferOp d (s.re : ℂ))^[m] (fun y => (‖f y‖ : ℂ)) w).re +
        (8 * ((d : ℝ) + 1) ^ 2) * contractionRatio d ^ m *
          ((transferOp d (s.re : ℂ))^[m]
            (fun y => (‖fderivWithin ℝ f (orderedSimplex d) y‖ : ℂ)) w).re := by
  by_cases hw : w ∈ orderedSimplex d
  · set D : ℝ := (8 * ((d : ℝ) + 1) ^ 2)
    set ρ : ℝ := contractionRatio d
    set C : ℝ := wordDelayDerivBound d
    obtain ⟨K₀, hK₀⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn hf.continuousOn
    obtain ⟨K₁, hK₁⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn
      (hf.continuousOn_fderivWithin (uniqueDiffOn_orderedSimplex d) le_rfl)
    set e : (Fin m → ℕ × Fin d) → ℝ := fun u =>
      Real.exp (-s.re * wordDelay (List.ofFn u) w)
    have hs₀ := summable_exp_neg_mul_wordDelay_mul_norm hs hK₀ m hw
    have hs₁ := summable_exp_neg_mul_wordDelay_mul_norm hs hK₁ m hw
    have hr₀ := transferOp_iterate_ofReal (h := fun y => ‖f y‖) hs
      (fun y hy => by simpa using hK₀ y hy) m hw
    have hr₁ := transferOp_iterate_ofReal (h := fun y =>
      ‖fderivWithin ℝ f (orderedSimplex d) y‖) hs
      (fun y hy => by simpa using hK₁ y hy) m hw
    rw [hr₀, hr₁, Complex.ofReal_re, Complex.ofReal_re]
    have hle : ∀ u : Fin m → ℕ × Fin d,
        ‖fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay (List.ofFn u) y) *
            f (wordMap (List.ofFn u) y)) (orderedSimplex d) w‖ ≤
          C * ‖s‖ * (e u * ‖f (wordMap (List.ofFn u) w)‖) +
            D * ρ ^ m *
              (e u * ‖fderivWithin ℝ f (orderedSimplex d) (wordMap (List.ofFn u) w)‖) := by
      intro u
      have h := norm_fderivWithin_exp_wordDelay_mul_le (List.ofFn u) s
        (hf.differentiableOn one_ne_zero _ (wordMap_mem_orderedSimplex (List.ofFn u) hw))
      rw [List.length_ofFn] at h
      refine h.trans_eq ?_
      dsimp [e, C, D, ρ]
      ring
    rw [fderivWithin_transferOp_iterate hs hf m w]
    exact tsum_of_norm_bounded
      ((hs₀.hasSum.mul_left (C * ‖s‖)).add (hs₁.hasSum.mul_left (D * ρ ^ m))) hle
  · have hnot : w ∉ closure (orderedSimplex d) := by
      simpa only [(isClosed_orderedSimplex d).closure_eq] using hw
    have nonneg (g : (Fin d → ℝ) → ℝ) (hg : ∀ y, 0 ≤ g y) :
        0 ≤ ((transferOp d (s.re : ℂ))^[m] (fun y => (g y : ℂ)) w).re := by
      have h := transferOp_iterate_nonneg s.re (f := fun y => (g y : ℂ))
        (fun y => Complex.zero_le_real.2 (hg y)) m w
      exact (Complex.nonneg_iff.mp h).1
    rw [fderivWithin_zero_of_notMem_closure hnot, norm_zero]
    have h₀ := nonneg (fun y => ‖f y‖) (fun _ => norm_nonneg _)
    have h₁ := nonneg (fun y => ‖fderivWithin ℝ f (orderedSimplex d) y‖) (fun _ => norm_nonneg _)
    have hC := wordDelayDerivBound_nonneg d
    have hρ := (contractionRatio_pos d).le
    positivity

/-- **The Ionescu-Tulcea–Marinescu inequality.** For `Re s > 1`, the iterates of the transfer
operator preserve continuously differentiable functions on the ordered simplex. For such
functions at points of the simplex, the within-derivatives satisfy a two-norm inequality
with `C ≥ 0`, `D ≥ 1` and `0 < ρ < 1` depending only on the dimension. The values
are dominated by the operator at the real part of the parameter applied to the input norm. -/
theorem exists_norm_fderivWithin_transferOp_iterate_le (d : ℕ) :
    ∃ C D ρ : ℝ, 0 ≤ C ∧ 1 ≤ D ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ s : ℂ, 1 < s.re → ∀ f : (Fin d → ℝ) → ℂ,
        ContDiffOn ℝ 1 f (orderedSimplex d) → ∀ m : ℕ,
          ContDiffOn ℝ 1 ((transferOp d s)^[m] f) (orderedSimplex d) ∧
          ∀ w ∈ orderedSimplex d,
            ‖(transferOp d s)^[m] f w‖ ≤
              ((transferOp d (s.re : ℂ))^[m] (fun y => (‖f y‖ : ℂ)) w).re ∧
            ‖fderivWithin ℝ ((transferOp d s)^[m] f) (orderedSimplex d) w‖ ≤
              C * ‖s‖ *
                ((transferOp d (s.re : ℂ))^[m] (fun y => (‖f y‖ : ℂ)) w).re +
              D * ρ ^ m *
                ((transferOp d (s.re : ℂ))^[m]
                  (fun y => (‖fderivWithin ℝ f (orderedSimplex d) y‖ : ℂ)) w).re := by
  set D : ℝ := (8 * ((d : ℝ) + 1) ^ 2)
  set ρ : ℝ := contractionRatio d
  set C : ℝ := wordDelayDerivBound d
  have hD : 1 ≤ D := by
    have : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤
        d)])
    dsimp [D]
    linarith
  have hρ0 : 0 < ρ := contractionRatio_pos d
  have hρ1 : ρ < 1 := contractionRatio_lt_one d
  have hC : 0 ≤ C := wordDelayDerivBound_nonneg d
  refine ⟨C, D, ρ, hC, hD, hρ0, hρ1, fun s hs f hf m => ?_⟩
  obtain ⟨K₀, hK₀⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨contDiffOn_transferOp_iterate hs hf m, fun w hw =>
    ⟨norm_transferOp_iterate_le hs hK₀ m hw, norm_fderivWithin_transferOp_iterate_le hs hf m w⟩⟩

end TauCeti
