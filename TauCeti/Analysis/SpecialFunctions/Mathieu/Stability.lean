/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Hill.Floquet
public import TauCeti.Analysis.SpecialFunctions.Mathieu.Floquet.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.ODE.Hill.Stability
import TauCeti.Analysis.SpecialFunctions.Mathieu.Ince

/-!
# Stability of Mathieu's equation with real parameters

For real `a` and `q`, the pair `(a, q)` is *stable* if every solution of Mathieu's equation
`w'' + (a - 2q cos 2z) w = 0` is bounded on `ℝ`. This file proves that `(a, q)` is stable if and
only if `|w_I(π; a, q)| < 1`, or `q = 0` and `a > 0`.

## Main results

* `TauCeti.IsMathieuSolution.isHillSolution`: for real `q`, the restriction to `ℝ` of a solution of
  Mathieu's equation solves Hill's equation with the potential `-2q cos 2x`.
* `TauCeti.hillWI_mathieu`, `TauCeti.hillWII_mathieu`, `TauCeti.hillMonodromy_mathieu`,
  `TauCeti.hillDiscriminant_mathieu`: the basic solutions, the monodromy matrix and the
  discriminant of that equation are those of Mathieu's equation, with `Δ = 2 w_I(π)`.
* `TauCeti.forall_mathieuSolution_isBounded_range_iff`: the stability criterion.

## Implementation notes

By the stability theorem for Hill's equation, `(a, q)` is stable iff `|w_I(π)| < 1` or the
monodromy matrix is `I` or `-I`. For `q ≠ 0` the second case is excluded by the uniqueness of
Floquet solutions behind Ince's theorem. For `q = 0` the equation is `w'' + a w = 0`.

## References

* J. K. Hale and H. Koçak, *Dynamics and Bifurcations*, Springer, 1991, §8.6, Lemma 8.22, p. 258,
  and Theorem 8.25, p. 259.
* NIST *Digital Library of Mathematical Functions*, §28.17, <https://dlmf.nist.gov/28.17>.
-/

public section

open Bornology Complex Set
open scoped Real

namespace TauCeti

/-! ### Mathieu's equation on the real line as a Hill equation -/

private theorem continuous_mathieuPotential (q : ℝ) :
    Continuous fun x : ℝ ↦ -2 * q * Real.cos (2 * x) := by
  fun_prop

/-- For real `q`, the restriction to `ℝ` of a solution of Mathieu's equation solves Hill's equation
`w'' + (a + Q(x)) w = 0` with `Q(x) = -2q cos 2x`. -/
theorem IsMathieuSolution.isHillSolution {a : ℂ} {q : ℝ} {w : ℂ → ℂ}
    (hw : IsMathieuSolution a q w) :
    IsHillSolution (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a fun x : ℝ ↦ w x := by
  refine isHillSolution_of_hasDerivAt (continuous_mathieuPotential q)
    (fun x ↦ (hw.differentiable x).hasDerivAt.comp_ofReal)
    (fun x ↦ (hw.hasDerivAt_deriv x).comp_ofReal.congr_deriv ?_)
  push_cast
  ring

/-- The derivative along `ℝ` of an entire function is the restriction of its derivative. -/
private theorem deriv_comp_ofReal_of_differentiable {w : ℂ → ℂ} (hw : Differentiable ℂ w) (x : ℝ) :
    deriv (fun x : ℝ ↦ w x) x = deriv w x :=
  (hw x).hasDerivAt.comp_ofReal.deriv

/-- For real `q`, the basic solution `w_I` of Hill's equation with `Q(x) = -2q cos 2x` is the
restriction of the basic solution `w_I` of Mathieu's equation. -/
theorem hillWI_mathieu (a : ℂ) (q : ℝ) :
    hillWI (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a = fun x : ℝ ↦ mathieuWI a q x := by
  have h := isMathieuSolution_mathieuWI a q
  refine (eq_hillWI (continuous_mathieuPotential q) h.isHillSolution (by simp) ?_).symm
  simp [deriv_comp_ofReal_of_differentiable h.differentiable]

/-- For real `q`, the basic solution `w_II` of Hill's equation with `Q(x) = -2q cos 2x` is the
restriction of the basic solution `w_II` of Mathieu's equation. -/
theorem hillWII_mathieu (a : ℂ) (q : ℝ) :
    hillWII (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a = fun x : ℝ ↦ mathieuWII a q x := by
  have h := isMathieuSolution_mathieuWII a q
  refine (eq_hillWII (continuous_mathieuPotential q) h.isHillSolution (by simp) ?_).symm
  simp [deriv_comp_ofReal_of_differentiable h.differentiable]

/-- For real `q`, the monodromy matrix of Hill's equation with `Q(x) = -2q cos 2x` is that of
Mathieu's equation. -/
theorem hillMonodromy_mathieu (a : ℂ) (q : ℝ) :
    hillMonodromy (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a = mathieuMonodromy a q := by
  rw [hillMonodromy_def, mathieuMonodromy_def, hillWI_mathieu, hillWII_mathieu,
    deriv_comp_ofReal_of_differentiable (isMathieuSolution_mathieuWI a q).differentiable,
    deriv_comp_ofReal_of_differentiable (isMathieuSolution_mathieuWII a q).differentiable]

/-- For real `q`, the discriminant of Hill's equation with `Q(x) = -2q cos 2x` is `2 w_I(π)`. -/
theorem hillDiscriminant_mathieu (a : ℂ) (q : ℝ) :
    hillDiscriminant (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a = 2 * mathieuWI a q π := by
  rw [← trace_hillMonodromy, hillMonodromy_mathieu, trace_mathieuMonodromy]

/-- For real `q`, every solution of Mathieu's equation is bounded on `ℝ` iff every solution of
Hill's equation with `Q(x) = -2q cos 2x` is: the solutions of the latter are the restrictions of
those of the former. -/
private theorem forall_mathieuSolution_iff_forall_hillSolution (a : ℂ) (q : ℝ) :
    (∀ w, IsMathieuSolution a q w → IsBounded (range fun x : ℝ ↦ w x)) ↔
      ∀ w, IsHillSolution (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a w → IsBounded (range w) := by
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ h _ hw.isHillSolution⟩
  have hv := ((isMathieuSolution_mathieuWI a q).smul (w 0)).add
    ((isMathieuSolution_mathieuWII a q).smul (deriv w 0))
  convert h _ hv using 2
  funext x
  have hx := hw.eq_add (continuous_mathieuPotential q) x
  rw [hillWI_mathieu, hillWII_mathieu] at hx
  simpa using hx

/-! ### The case `q = 0` -/

/-- For real `a`, every solution of `w'' + a w = 0` is bounded on `ℝ` iff `a > 0`. -/
private theorem forall_hillSolution_zero_isBounded_range_iff (a : ℝ) :
    (∀ w, IsHillSolution 0 a w → IsBounded (range w)) ↔ 0 < a := by
  refine ⟨fun h ↦ ?_, fun ha w hw ↦ ?_⟩
  · by_contra ha
    rcases (not_lt.1 ha).eq_or_lt with rfl | ha
    · -- the solution `w_II(x) = x`
      obtain ⟨C, hC⟩ := (h _ (isHillSolution_hillWII 0 _)).exists_norm_le
      have h₁ := hC _ ⟨|C| + 1, rfl⟩
      rw [ofReal_zero, hillWII_zero_potential_zero, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)] at h₁
      linarith [le_abs_self C]
    · -- the discriminant is `2 cosh (π √(-a)) > 2`
      have hs : Complex.sqrt a = √(-a) * I := by
        have h₁ := Complex.sqrt_neg_of_nonneg (zero_le_real.2 (neg_nonneg.2 ha.le))
        rwa [Complex.sqrt_of_nonneg (zero_le_real.2 (neg_nonneg.2 ha.le)), ofReal_re, ofReal_neg,
          neg_neg, mul_comm] at h₁
      have hΔ : 2 < ‖hillDiscriminant 0 a‖ := by
        rw [hillDiscriminant_zero_potential, hs, mul_right_comm, Complex.cos_mul_I, ← ofReal_mul,
          ← ofReal_cosh, norm_mul, norm_ofNat, norm_real,
          Real.norm_of_nonneg (Real.cosh_pos _).le]
        linarith [Real.one_lt_cosh.2 (mul_pos (Real.sqrt_pos.2 (neg_pos.2 ha)) Real.pi_pos).ne']
      have hI := isHillSolution_hillWI 0 a
      exact hI.not_isBounded_range_of_two_lt_norm_hillDiscriminant continuous_zero (fun _ ↦ rfl) hΔ
        (fun h₀ ↦ by simpa [hillWI_zero continuous_zero] using congrFun h₀ 0) (h _ hI)
  · refine isBounded_iff_forall_norm_le.2 ⟨‖w 0‖ + ‖deriv w 0‖ / √a, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hs : Complex.sqrt a = √a := by
      rw [Complex.sqrt_of_nonneg (zero_le_real.2 ha.le), ofReal_re]
    rw [hw.eq_add continuous_zero x, hillWI_zero_potential,
      hillWII_zero_potential (ofReal_ne_zero.2 ha.ne'), hs, ← ofReal_mul, ← ofReal_cos,
      ← ofReal_sin, ← mul_div_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_real]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    · rw [norm_div, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg a)]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)

/-! ### The stability criterion -/

/-- For `q ≠ 0` the monodromy matrix of Mathieu's equation is not a scalar matrix: otherwise `w_I`
and `w_II` would have the same multiplier. -/
theorem mathieuMonodromy_ne_smul_one {a q : ℂ} (hq : q ≠ 0) (ρ : ℂ) :
    mathieuMonodromy a q ≠ ρ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have hρ {w : ℂ → ℂ} (hw : IsMathieuSolution a q w) : ∀ z, w (z + π) = ρ * w z := by
    rw [hw.forall_add_pi_eq_mul_iff_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hI := isMathieuSolution_mathieuWI a q
  have hII := isMathieuSolution_mathieuWII a q
  obtain ⟨c, hc⟩ := hI.exists_eq_smul_of_forall_add_pi_eq_mul hq
    (fun h ↦ by simpa using congrFun h 0) (hρ hI) hII (hρ hII)
  have h₀ : c = 0 := by simpa using (congrFun hc 0).symm
  simpa [hc, h₀] using deriv_mathieuWII_zero a q

/-- **Stability of Mathieu's equation for real parameters.** For real `a` and `q`, every solution
of `w'' + (a - 2q cos 2z) w = 0` is bounded on `ℝ` if and only if `|w_I(π; a, q)| < 1`, or `q = 0`
and `a > 0`. The second case is not contained in the first: for `q = 0` and `a = 1` every solution
is bounded and `w_I(π) = -1`. -/
theorem forall_mathieuSolution_isBounded_range_iff (a q : ℝ) :
    (∀ w, IsMathieuSolution a q w → IsBounded (range fun x : ℝ ↦ w x)) ↔
      ‖mathieuWI a q π‖ < 1 ∨ q = 0 ∧ 0 < a := by
  have hQ := continuous_mathieuPotential q
  have hper : Function.Periodic (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) π := fun x ↦ by
    simp only [mul_add, Real.cos_add_two_pi]
  have hnorm : ‖hillDiscriminant (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a‖ < 2 ↔
      ‖mathieuWI a q π‖ < 1 := by
    rw [hillDiscriminant_mathieu, norm_mul, norm_ofNat]
    constructor <;> intro h <;> linarith
  rw [forall_mathieuSolution_iff_forall_hillSolution]
  have hzero (hq : q = 0) : (∀ w, IsHillSolution (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a w →
      IsBounded (range w)) ↔ 0 < a := by
    rw [← forall_hillSolution_zero_isBounded_range_iff,
      show (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) = 0 from funext fun x ↦ by simp [hq]]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hq : q = 0
    · exact Or.inr ⟨hq, (hzero hq).1 h⟩
    have hq' : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 hq
    rw [forall_hillSolution_isBounded_range_iff hQ hper, hillMonodromy_mathieu] at h
    rcases h with ⟨t, ht, hΔ⟩ | h | h
    · exact Or.inl (hnorm.1 (by rwa [hΔ, norm_real, Real.norm_eq_abs]))
    · exact absurd (by rw [h, one_smul]) (mathieuMonodromy_ne_smul_one hq' 1)
    · exact absurd (by rw [h, neg_smul, one_smul]) (mathieuMonodromy_ne_smul_one hq' (-1))
  · rintro (h | ⟨hq, ha⟩)
    · exact fun w hw ↦
        hw.isBounded_range_of_norm_hillDiscriminant_lt_two hQ hper (hnorm.2 h)
    · exact (hzero hq).2 ha

end TauCeti
