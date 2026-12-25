/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Hill.Floquet
public import TauCeti.Analysis.SpecialFunctions.Mathieu.Floquet.Basic
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.ODE.Hill.Stability
import TauCeti.Analysis.SpecialFunctions.Mathieu.Ince
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Stability of Mathieu's equation

The pair `(a, q)` is *stable* if every solution of Mathieu's equation
`w'' + (a - 2q cos 2z) w = 0` is bounded on `ℝ`. Whether it is depends on the characteristic
exponents `ν`, the solutions of `cos πν = w_I(π; a, q)`, through the multipliers `e^{±iπν}` of the
Floquet solutions. For complex `a` and `q`: if some characteristic exponent is real and not an
integer, `(a, q)` is stable; if some characteristic exponent has `Im ν ≠ 0`, every nontrivial
solution is unbounded on `ℝ`, and of the Floquet solutions with respect to `ν` and `-ν`, the one
whose multiplier has modulus less than one tends to zero at `+∞` and the other is unbounded there.
For real `a` and `q`, `(a, q)` is stable if and only if `|w_I(π; a, q)| < 1`, or `q = 0` and
`a > 0`.

## Main results

* `TauCeti.IsMathieuSolution.isBounded_range_of_cos_pi_mul_eq`: if `cos πν = w_I(π; a, q)` for a
  real `ν ∉ ℤ`, every solution is bounded on `ℝ`.
* `TauCeti.IsMathieuSolution.not_isBounded_range_of_cos_pi_mul_eq`: if `cos πν = w_I(π; a, q)`
  with `Im ν ≠ 0`, every nontrivial solution is unbounded on `ℝ`.
* `TauCeti.IsMathieuSolution.tendsto_atTop_nhds_zero_of_forall_add_pi_eq_mul`,
  `TauCeti.IsMathieuSolution.not_isBoundedUnder_atTop_of_forall_add_pi_eq_mul`: a Floquet solution
  with `w(z + π) = e^{iπν} w(z)` tends to zero at `+∞` if `Im ν > 0`, and is unbounded at `+∞`
  if `Im ν < 0` and `w ≠ 0`.
* `TauCeti.IsMathieuSolution.isHillSolution`: for real `q`, the restriction to `ℝ` of a solution of
  Mathieu's equation solves Hill's equation with the potential `-2q cos 2x`.
* `TauCeti.hillWI_mathieu`, `TauCeti.hillWII_mathieu`, `TauCeti.hillMonodromy_mathieu`,
  `TauCeti.hillDiscriminant_mathieu`: the basic solutions, the monodromy matrix and the
  discriminant of that equation are those of Mathieu's equation, with `Δ = 2 w_I(π)`.
* `TauCeti.forall_mathieuSolution_isBounded_range_iff`: the stability criterion for real `a`, `q`.

## Implementation notes

For a characteristic exponent `ν` and a solution `w`, the solution `w(z + π) - e^{iπν} w(z)` has
the multiplier `e^{-iπν}` (`TauCeti.IsMathieuSolution.floquet_add_pi_sub_mul`). For `ν ∉ ℤ` this
writes every solution as a sum of Floquet solutions with respect to `ν` and `-ν`
(`TauCeti.IsMathieuSolution.exists_eq_add_floquet`), whose restrictions to `ℝ` are bounded when
`ν` is real. When `Im ν ≠ 0` the multipliers have modulus other than one, and a solution bounded
on `ℝ` must vanish on `ℝ`, hence everywhere (`Differentiable.eq_of_ofReal_eq`).

By the stability theorem for Hill's equation, for real `a` and `q` the pair `(a, q)` is stable iff
`|w_I(π)| < 1` or the monodromy matrix is `I` or `-I`. For `q ≠ 0` the second case is excluded by
the uniqueness of Floquet solutions behind Ince's theorem (`TauCeti.mathieuMonodromy_ne_smul_one`).
For `q = 0` the equation is `w'' + a w = 0`
(`TauCeti.forall_hillSolution_zero_isBounded_range_iff`).

## References

* J. K. Hale and H. Koçak, *Dynamics and Bifurcations*, Springer, 1991, §8.6, Lemma 8.22, p. 258,
  and Theorem 8.25, p. 259.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §19.4, pp. 412–413.
* NIST *Digital Library of Mathematical Functions*, §28.17, <https://dlmf.nist.gov/28.17>.
-/

public section

open Bornology Complex Filter Set
open scoped Real Topology

namespace TauCeti

/-! ### Stability in terms of the characteristic exponents -/

section Exponents

variable {a q : ℂ} {w : ℂ → ℂ}

/-- The multiplier `e^{iπν}` of a Floquet solution has modulus `e^{-π Im ν}`. -/
private theorem norm_cexp_pi_mul_I_mul (ν : ℂ) :
    ‖cexp (π * I * ν)‖ = Real.exp (-(π * ν.im)) := by
  rw [Complex.norm_exp]
  simp

/-- The restriction to `ℝ` of a solution of Mathieu's equation with `w(z + π) = ρ w(z)` satisfies
`w(x + π) = ρ w(x)`. -/
private theorem forall_ofReal_add_pi_eq_mul {ρ : ℂ} (hm : ∀ z, w (z + π) = ρ * w z) (x : ℝ) :
    w ↑(x + π) = ρ * w x := by
  push_cast
  exact hm x

/-- A nontrivial solution of Mathieu's equation does not vanish on `ℝ`. -/
private theorem IsMathieuSolution.comp_ofReal_ne_zero (hw : IsMathieuSolution a q w)
    (hw0 : w ≠ 0) : (fun x : ℝ ↦ w x) ≠ 0 := fun h ↦
  hw0 <| hw.differentiable.eq_of_ofReal_eq (differentiable_const 0) fun t ↦ congrFun h t

/-- **Real exponents give stability** (DLMF §28.17; Whittaker–Watson §19.4). If
`cos πν = w_I(π; a, q)` for a real `ν` that is not an integer, every solution of Mathieu's
equation is bounded on `ℝ`: it is the sum of two Floquet solutions, with the multipliers `e^{±iπν}`
of modulus one. -/
theorem IsMathieuSolution.isBounded_range_of_cos_pi_mul_eq {ν : ℝ} (hν : ∀ n : ℤ, ν ≠ n)
    (hc : Complex.cos (π * ν) = mathieuWI a q π) (hw : IsMathieuSolution a q w) :
    IsBounded (range fun x : ℝ ↦ w x) := by
  obtain ⟨u, v, hu, hv, hum, hvm, rfl⟩ :=
    hw.exists_eq_add_floquet (fun n h ↦ hν n (by exact_mod_cast h)) hc
  have hb {f : ℂ → ℂ} {μ : ℝ} (hf : IsMathieuSolution a q f)
      (hm : ∀ z, f (z + π) = cexp (π * I * μ) * f z) : IsBounded (range fun x : ℝ ↦ f x) :=
    Function.isBounded_range_of_forall_add_eq_mul (forall_ofReal_add_pi_eq_mul hm)
      (by simp [norm_cexp_pi_mul_I_mul]) Real.pi_ne_zero
      (hf.differentiable.continuous.comp continuous_ofReal)
  obtain ⟨C₁, h₁⟩ := isBounded_iff_forall_norm_le.1 (hb hu hum)
  obtain ⟨C₂, h₂⟩ := isBounded_iff_forall_norm_le.1 (hb hv (μ := -ν) (by exact_mod_cast hvm))
  refine isBounded_iff_forall_norm_le.2 ⟨C₁ + C₂, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (norm_add_le _ _).trans (add_le_add (h₁ _ ⟨x, rfl⟩) (h₂ _ ⟨x, rfl⟩))

/-- **Nonreal exponents give instability** (DLMF §28.17; Whittaker–Watson §19.4). If
`cos πν = w_I(π; a, q)` with `Im ν ≠ 0`, every nontrivial solution of Mathieu's equation is
unbounded on `ℝ`. -/
theorem IsMathieuSolution.not_isBounded_range_of_cos_pi_mul_eq {ν : ℂ} (hν : ν.im ≠ 0)
    (hc : Complex.cos (π * ν) = mathieuWI a q π) (hw : IsMathieuSolution a q w) (hw0 : w ≠ 0) :
    ¬ IsBounded (range fun x : ℝ ↦ w x) := by
  have hρ : ‖cexp (π * I * ν)‖ ≠ 1 := by
    rw [norm_cexp_pi_mul_I_mul]
    simp [Real.pi_ne_zero, hν]
  have hσ : ‖cexp (π * I * -ν)‖ ≠ 1 := by
    rw [norm_cexp_pi_mul_I_mul]
    simp [Real.pi_ne_zero, hν]
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  -- `u(x) = w(x + π) - e^{iπν} w(x)` has the multiplier `e^{-iπν}` and is bounded on `ℝ`, so it
  -- vanishes there
  have hub : IsBounded (range fun x : ℝ ↦ w (x + π) - cexp (π * I * ν) * w x) := by
    refine isBounded_iff_forall_norm_le.2 ⟨C + ‖cexp (π * I * ν)‖ * C, ?_⟩
    rintro _ ⟨x, rfl⟩
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact_mod_cast hC _ ⟨x + π, rfl⟩
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _ ⟨x, rfl⟩) (norm_nonneg _)
  have hu0 : (fun x : ℝ ↦ w (x + π) - cexp (π * I * ν) * w x) = 0 := by
    by_contra h
    refine Function.not_isBounded_range_of_forall_add_eq_mul (c := π) (fun x ↦ ?_) hσ h hub
    push_cast
    exact hw.floquet_add_pi_sub_mul hc x
  -- so the restriction of `w` to `ℝ` has the multiplier `e^{iπν}`, is bounded, and vanishes
  refine Function.not_isBounded_range_of_forall_add_eq_mul (c := π) (fun x ↦ ?_) hρ
    (hw.comp_ofReal_ne_zero hw0) hb
  push_cast
  exact sub_eq_zero.1 (congrFun hu0 x)

/-- **Decaying Floquet solutions** (DLMF §28.17). A solution of Mathieu's equation with
`w(z + π) = e^{iπν} w(z)` and `Im ν > 0` tends to zero at `+∞` along `ℝ`. -/
theorem IsMathieuSolution.tendsto_atTop_nhds_zero_of_forall_add_pi_eq_mul {ν : ℂ}
    (hν : 0 < ν.im) (hw : IsMathieuSolution a q w) (hm : ∀ z, w (z + π) = cexp (π * I * ν) * w z) :
    Tendsto (fun x : ℝ ↦ w x) atTop (𝓝 0) :=
  Function.tendsto_atTop_nhds_zero_of_forall_add_eq_mul (forall_ofReal_add_pi_eq_mul hm)
    (by simpa [norm_cexp_pi_mul_I_mul] using mul_pos Real.pi_pos hν) Real.pi_pos.le
    (hw.differentiable.continuous.comp continuous_ofReal)

/-- **Growing Floquet solutions** (DLMF §28.17). A nontrivial solution of Mathieu's equation with
`w(z + π) = e^{iπν} w(z)` and `Im ν < 0` is unbounded at `+∞` along `ℝ`. -/
theorem IsMathieuSolution.not_isBoundedUnder_atTop_of_forall_add_pi_eq_mul {ν : ℂ}
    (hν : ν.im < 0) (hw : IsMathieuSolution a q w)
    (hm : ∀ z, w (z + π) = cexp (π * I * ν) * w z) (hw0 : w ≠ 0) :
    ¬ IsBoundedUnder (· ≤ ·) atTop fun x : ℝ ↦ ‖w x‖ :=
  Function.not_isBoundedUnder_atTop_of_forall_add_eq_mul (forall_ofReal_add_pi_eq_mul hm)
    (by simpa [norm_cexp_pi_mul_I_mul] using mul_neg_of_pos_of_neg Real.pi_pos hν) Real.pi_pos.le
    (hw.comp_ofReal_ne_zero hw0)

end Exponents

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

/-- For real `q`, the basic solution `w_I` of Hill's equation with `Q(x) = -2q cos 2x` is the
restriction of the basic solution `w_I` of Mathieu's equation. -/
theorem hillWI_mathieu (a : ℂ) (q : ℝ) :
    hillWI (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a = fun x : ℝ ↦ mathieuWI a q x := by
  have h := isMathieuSolution_mathieuWI a q
  refine (eq_hillWI (continuous_mathieuPotential q) h.isHillSolution (by simp) ?_).symm
  simp [(h.differentiable _).deriv_comp_ofReal]

/-- For real `q`, the basic solution `w_II` of Hill's equation with `Q(x) = -2q cos 2x` is the
restriction of the basic solution `w_II` of Mathieu's equation. -/
theorem hillWII_mathieu (a : ℂ) (q : ℝ) :
    hillWII (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a = fun x : ℝ ↦ mathieuWII a q x := by
  have h := isMathieuSolution_mathieuWII a q
  refine (eq_hillWII (continuous_mathieuPotential q) h.isHillSolution (by simp) ?_).symm
  simp [(h.differentiable _).deriv_comp_ofReal]

/-- For real `q`, the monodromy matrix of Hill's equation with `Q(x) = -2q cos 2x` is that of
Mathieu's equation. -/
theorem hillMonodromy_mathieu (a : ℂ) (q : ℝ) :
    hillMonodromy (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a = mathieuMonodromy a q := by
  rw [hillMonodromy_def, mathieuMonodromy_def, hillWI_mathieu, hillWII_mathieu,
    ((isMathieuSolution_mathieuWI a q).differentiable _).deriv_comp_ofReal,
    ((isMathieuSolution_mathieuWII a q).differentiable _).deriv_comp_ofReal]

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

/-! ### The stability criterion -/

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
