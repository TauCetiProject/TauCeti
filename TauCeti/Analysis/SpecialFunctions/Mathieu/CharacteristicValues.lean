/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Analysis.SpecialFunctions.Mathieu.BasicSolutions
public import TauCeti.Order.NthLeast
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.ODE.Hill.HalfPeriodRoots
import TauCeti.Analysis.ODE.Hill.Roots
import TauCeti.Analysis.SpecialFunctions.Mathieu.Ince
import TauCeti.Analysis.SpecialFunctions.Mathieu.Stability
import TauCeti.Analysis.SpecialFunctions.Mathieu.Translations
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ComplexLevelSet
import TauCeti.Order.Filter.AtTopBot.Parity
import TauCeti.Topology.DiscreteSubset

/-!
# Characteristic values of Mathieu's equation

Let `q` be real, and let `w_I(z; a, q)`, `w_II(z; a, q)` be the basic solutions of Mathieu's
equation `w'' + (a - 2q cos 2z) w = 0`. The four boundary value problems on `[0, π/2]` with
conditions `w = 0` or `w' = 0` at the two ends have as eigenvalues the real roots `a` of
`w_I'(π/2; a, q)`, `w_I(π/2; a, q)`, `w_II'(π/2; a, q)` and `w_II(π/2; a, q)`. Listed in increasing
order these are the *characteristic values* `a_{2m}(q)`, `a_{2m+1}(q)`, `b_{2m+1}(q)` and
`b_{2m+2}(q)`.
This file shows that each of the four sets is an increasing sequence tending to infinity, and that
the characteristic values are the parameters `a` for which there is a nonzero solution of period
`π` or `2π`.

## Main definitions

* `TauCeti.mathieuA n q`: the characteristic value `a_n(q)`, for `n ≥ 0`.
* `TauCeti.mathieuB n q`: the characteristic value `b_n(q)`, for `n ≥ 1`, with `b_0 = 0`.

## Main results

* `TauCeti.mathieuA_two_mul`, `TauCeti.mathieuA_two_mul_add_one`, `TauCeti.mathieuB_zero`,
  `TauCeti.mathieuB_two_mul_add_one`, `TauCeti.mathieuB_two_mul_add_two`: the definitions, by the
  parity of the index.
* `TauCeti.range_mathieuA_two_mul`, `TauCeti.range_mathieuA_two_mul_add_one`,
  `TauCeti.range_mathieuB_two_mul_add_one`, `TauCeti.range_mathieuB_two_mul_add_two`: the
  characteristic values are all the roots of the four boundary functions; in particular
  `TauCeti.deriv_mathieuWI_mathieuA_two_mul_pi_div_two`,
  `TauCeti.mathieuWI_mathieuA_two_mul_add_one_pi_div_two`,
  `TauCeti.deriv_mathieuWII_mathieuB_two_mul_add_one_pi_div_two`,
  `TauCeti.mathieuWII_mathieuB_two_mul_add_two_pi_div_two`.
* `TauCeti.strictMono_mathieuA_two_mul`, `TauCeti.strictMono_mathieuA_two_mul_add_one`,
  `TauCeti.strictMono_mathieuB_two_mul_add_one`, `TauCeti.strictMono_mathieuB_two_mul_add_two`:
  each of the four sequences is strictly increasing.
* `TauCeti.tendsto_mathieuA_atTop`, `TauCeti.tendsto_mathieuB_atTop`: `a_n(q), b_n(q) → ∞`.
* `TauCeti.mathieuA_even_neg`, `TauCeti.mathieuA_odd_neg`, `TauCeti.mathieuB_odd_neg`,
  `TauCeti.mathieuB_even_neg`: the symmetries under `q ↦ -q` (DLMF 28.2.26 to 28.2.28).
* `TauCeti.mathieuA_zero_right`, `TauCeti.mathieuB_zero_right`: `a_n(0) = b_n(0) = n²`.
* `TauCeti.exists_isMathieuSolution_periodic_pi_iff`,
  `TauCeti.exists_isMathieuSolution_antiperiodic_pi_iff`,
  `TauCeti.exists_isMathieuSolution_periodic_two_mul_pi_iff`: for real `q` and complex `a`, there is
  a nonzero solution of period `π`, antiperiod `π` or period `2π` if and only if `a` is a
  characteristic value of even index, of odd index, or of any index.
* `TauCeti.mathieuA_ne_mathieuB`: `a_m(q) ≠ b_n(q)` for `q ≠ 0` and `n ≥ 1`.

## Implementation notes

The four boundary functions are entire in `a` and real for real `a`. For large `a > 0` they are
close to `cos (√a π/2)` or `sin (√a π/2)`, up to a factor (`TauCeti.norm_hillWI_sub_cos_le` and its
companions), so they change sign infinitely often. By the half-period identities
`w_I(π) - 1 = 2 w_I'(π/2) w_II(π/2)` and `w_I(π) + 1 = 2 w_I(π/2) w_II'(π/2)`, their roots satisfy
`w_I(π; a, q)² = 1`, and so they are discrete and bounded below. No oscillation theorem is used.

## References

* [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov/28.2), §28.2(v), (vi).
* T. Kato, *Perturbation Theory for Linear Operators*, Example VII-3.4, pp. 389–390.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, §19.2, p. 407.
* Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
  `DLMF/Mathieu/Basic/Spectral.lean`, `DLMF/Mathieu/Basic/SpectralExistence.lean` and
  `DLMF/Mathieu/Properties/Spectra.lean`.
-/

public section

open Filter Set
open scoped Real

namespace TauCeti

variable {q : ℝ}

/-! ### The characteristic values -/

/-- The characteristic value `a_n(q)` of Mathieu's equation for real `q` (DLMF 28.2.21 and
Table 28.2.1): the `⌊n/2⌋`-th smallest real root `a`, counted from `0`, of `w_I'(π/2; a, q) = 0` for
even `n` and of `w_I(π/2; a, q) = 0` for odd `n`. -/
noncomputable def mathieuA (n : ℕ) (q : ℝ) : ℝ :=
  if Even n then nthLeast {a : ℝ | deriv (mathieuWI a q) (π / 2) = 0} (n / 2)
  else nthLeast {a : ℝ | mathieuWI a q (π / 2) = 0} (n / 2)

/-- The characteristic value `b_n(q)` of Mathieu's equation for real `q` and `n ≥ 1` (DLMF 28.2.22
and Table 28.2.1): the `⌊(n-1)/2⌋`-th smallest real root `a`, counted from `0`, of
`w_II'(π/2; a, q) = 0` for odd `n` and of `w_II(π/2; a, q) = 0` for even `n`. By convention
`b_0 = 0`. -/
noncomputable def mathieuB (n : ℕ) (q : ℝ) : ℝ :=
  if n = 0 then 0
  else if Odd n then nthLeast {a : ℝ | deriv (mathieuWII a q) (π / 2) = 0} ((n - 1) / 2)
  else nthLeast {a : ℝ | mathieuWII a q (π / 2) = 0} ((n - 1) / 2)

/-- `a_{2m}(q)` is the `m`-th smallest real root `a`, counted from `0`, of `w_I'(π/2; a, q) = 0`. -/
theorem mathieuA_two_mul (m : ℕ) (q : ℝ) :
    mathieuA (2 * m) q = nthLeast {a : ℝ | deriv (mathieuWI a q) (π / 2) = 0} m := by
  rw [mathieuA, ite_eq_left (even_two_mul m), Nat.mul_div_cancel_left m two_pos]

/-- `a_{2m+1}(q)` is the `m`-th smallest real root `a`, counted from `0`, of
`w_I(π/2; a, q) = 0`. -/
theorem mathieuA_two_mul_add_one (m : ℕ) (q : ℝ) :
    mathieuA (2 * m + 1) q = nthLeast {a : ℝ | mathieuWI a q (π / 2) = 0} m := by
  rw [mathieuA, ite_eq_right (Nat.not_even_two_mul_add_one m), show (2 * m + 1) / 2 = m by omega]

/-- `b_0 = 0`, by convention. -/
@[simp]
theorem mathieuB_zero (q : ℝ) : mathieuB 0 q = 0 := by
  rw [mathieuB, ite_eq_left rfl]

/-- `b_{2m+1}(q)` is the `m`-th smallest real root `a`, counted from `0`, of
`w_II'(π/2; a, q) = 0`. -/
theorem mathieuB_two_mul_add_one (m : ℕ) (q : ℝ) :
    mathieuB (2 * m + 1) q = nthLeast {a : ℝ | deriv (mathieuWII a q) (π / 2) = 0} m := by
  rw [mathieuB, ite_eq_right (by omega), ite_eq_left (odd_two_mul_add_one m),
    show (2 * m + 1 - 1) / 2 = m by omega]

/-- `b_{2m+2}(q)` is the `m`-th smallest real root `a`, counted from `0`, of
`w_II(π/2; a, q) = 0`. -/
theorem mathieuB_two_mul_add_two (m : ℕ) (q : ℝ) :
    mathieuB (2 * m + 2) q = nthLeast {a : ℝ | mathieuWII a q (π / 2) = 0} m := by
  rw [mathieuB, ite_eq_right (by omega),
    ite_eq_right (by rw [Nat.not_odd_iff_even]; exact ⟨m + 1, by ring⟩),
    show (2 * m + 2 - 1) / 2 = m by omega]

/-! ### The four spectra are infinite and have finitely many elements below each point -/

private theorem ofReal_pi_div_two : ((π / 2 : ℝ) : ℂ) = π / 2 := by
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]

/-- The real roots of `mathieuWI a q (π / 2)` are infinite in number. -/
theorem infinite_setOf_mathieuWI_pi_div_two_eq_zero (q : ℝ) :
    {a : ℝ | mathieuWI a q (π / 2) = 0}.Infinite := by
  simpa only [hillWI_mathieu, ofReal_pi_div_two] using
    infinite_setOf_hillWI_pi_div_two_eq_zero (continuous_mathieuPotential q)

/-- Only finitely many real roots of `mathieuWI a q (π / 2)` lie below `x`. -/
theorem finite_setOf_mathieuWI_pi_div_two_eq_zero_inter_Iio (x : ℝ) :
    ({a : ℝ | mathieuWI a q (π / 2) = 0} ∩ Iio x).Finite := by
  simpa only [hillWI_mathieu, ofReal_pi_div_two] using
    finite_setOf_hillWI_pi_div_two_eq_zero_inter_Iio (continuous_mathieuPotential q)
      (periodic_mathieuPotential q) (even_mathieuPotential q) x

/-- The real roots of `mathieuWI a q (π / 2)` form a closed discrete set bounded below. -/
theorem isClosed_isDiscrete_bddBelow_setOf_mathieuWI_pi_div_two_eq_zero (q : ℝ) :
    IsClosed {a : ℝ | mathieuWI a q (π / 2) = 0} ∧
    IsDiscrete {a : ℝ | mathieuWI a q (π / 2) = 0} ∧
    BddBelow {a : ℝ | mathieuWI a q (π / 2) = 0} :=
  isClosed_isDiscrete_bddBelow_of_finite_inter_Iio
    finite_setOf_mathieuWI_pi_div_two_eq_zero_inter_Iio

/-- The real roots of `mathieuWII a q (π / 2)` are infinite in number. -/
theorem infinite_setOf_mathieuWII_pi_div_two_eq_zero (q : ℝ) :
    {a : ℝ | mathieuWII a q (π / 2) = 0}.Infinite := by
  simpa only [hillWII_mathieu, ofReal_pi_div_two] using
    infinite_setOf_hillWII_pi_div_two_eq_zero (continuous_mathieuPotential q)

/-- Only finitely many real roots of `mathieuWII a q (π / 2)` lie below `x`. -/
theorem finite_setOf_mathieuWII_pi_div_two_eq_zero_inter_Iio (x : ℝ) :
    ({a : ℝ | mathieuWII a q (π / 2) = 0} ∩ Iio x).Finite := by
  simpa only [hillWII_mathieu, ofReal_pi_div_two] using
    finite_setOf_hillWII_pi_div_two_eq_zero_inter_Iio (continuous_mathieuPotential q)
      (periodic_mathieuPotential q) (even_mathieuPotential q) x

/-- The real roots of `mathieuWII a q (π / 2)` form a closed discrete set bounded below. -/
theorem isClosed_isDiscrete_bddBelow_setOf_mathieuWII_pi_div_two_eq_zero (q : ℝ) :
    IsClosed {a : ℝ | mathieuWII a q (π / 2) = 0} ∧
    IsDiscrete {a : ℝ | mathieuWII a q (π / 2) = 0} ∧
    BddBelow {a : ℝ | mathieuWII a q (π / 2) = 0} :=
  isClosed_isDiscrete_bddBelow_of_finite_inter_Iio
    finite_setOf_mathieuWII_pi_div_two_eq_zero_inter_Iio

/-- The real roots of `deriv (mathieuWI a q) (π / 2)` are infinite in number. -/
theorem infinite_setOf_deriv_mathieuWI_pi_div_two_eq_zero (q : ℝ) :
    {a : ℝ | deriv (mathieuWI a q) (π / 2) = 0}.Infinite := by
  simpa only [hillWI_mathieu,
    ((isMathieuSolution_mathieuWI _ _).differentiable _).deriv_comp_ofReal,
    ofReal_pi_div_two] using
    infinite_setOf_deriv_hillWI_pi_div_two_eq_zero (continuous_mathieuPotential q)

/-- Only finitely many real roots of `deriv (mathieuWI a q) (π / 2)` lie below `x`. -/
theorem finite_setOf_deriv_mathieuWI_pi_div_two_eq_zero_inter_Iio (x : ℝ) :
    ({a : ℝ | deriv (mathieuWI a q) (π / 2) = 0} ∩ Iio x).Finite := by
  simpa only [hillWI_mathieu,
    ((isMathieuSolution_mathieuWI _ _).differentiable _).deriv_comp_ofReal,
    ofReal_pi_div_two] using
    finite_setOf_deriv_hillWI_pi_div_two_eq_zero_inter_Iio (continuous_mathieuPotential q)
      (periodic_mathieuPotential q) (even_mathieuPotential q) x

/-- The real roots of `deriv (mathieuWI a q) (π / 2)` form a closed discrete set bounded below. -/
theorem isClosed_isDiscrete_bddBelow_setOf_deriv_mathieuWI_pi_div_two_eq_zero (q : ℝ) :
    IsClosed {a : ℝ | deriv (mathieuWI a q) (π / 2) = 0} ∧
    IsDiscrete {a : ℝ | deriv (mathieuWI a q) (π / 2) = 0} ∧
    BddBelow {a : ℝ | deriv (mathieuWI a q) (π / 2) = 0} :=
  isClosed_isDiscrete_bddBelow_of_finite_inter_Iio
    finite_setOf_deriv_mathieuWI_pi_div_two_eq_zero_inter_Iio

/-- The real roots of `deriv (mathieuWII a q) (π / 2)` are infinite in number. -/
theorem infinite_setOf_deriv_mathieuWII_pi_div_two_eq_zero (q : ℝ) :
    {a : ℝ | deriv (mathieuWII a q) (π / 2) = 0}.Infinite := by
  simpa only [hillWII_mathieu,
    ((isMathieuSolution_mathieuWII _ _).differentiable _).deriv_comp_ofReal,
    ofReal_pi_div_two] using
    infinite_setOf_deriv_hillWII_pi_div_two_eq_zero (continuous_mathieuPotential q)

/-- Only finitely many real roots of `deriv (mathieuWII a q) (π / 2)` lie below `x`. -/
theorem finite_setOf_deriv_mathieuWII_pi_div_two_eq_zero_inter_Iio (x : ℝ) :
    ({a : ℝ | deriv (mathieuWII a q) (π / 2) = 0} ∩ Iio x).Finite := by
  simpa only [hillWII_mathieu,
    ((isMathieuSolution_mathieuWII _ _).differentiable _).deriv_comp_ofReal,
    ofReal_pi_div_two] using
    finite_setOf_deriv_hillWII_pi_div_two_eq_zero_inter_Iio (continuous_mathieuPotential q)
      (periodic_mathieuPotential q) (even_mathieuPotential q) x

/-- The real roots of `deriv (mathieuWII a q) (π / 2)` form a closed discrete set bounded below. -/
theorem isClosed_isDiscrete_bddBelow_setOf_deriv_mathieuWII_pi_div_two_eq_zero (q : ℝ) :
    IsClosed {a : ℝ | deriv (mathieuWII a q) (π / 2) = 0} ∧
    IsDiscrete {a : ℝ | deriv (mathieuWII a q) (π / 2) = 0} ∧
    BddBelow {a : ℝ | deriv (mathieuWII a q) (π / 2) = 0} :=
  isClosed_isDiscrete_bddBelow_of_finite_inter_Iio
    finite_setOf_deriv_mathieuWII_pi_div_two_eq_zero_inter_Iio

/-! ### The characteristic values enumerate the four spectra -/

section Enumeration

variable (q)

/-- For real `q` the `a_{2m}(q)` are all the real `a` with `w_I'(π/2; a, q) = 0`, that is, for which
there is a nonzero solution with `w'(0) = w'(π/2) = 0` (DLMF Table 28.2.1). -/
theorem range_mathieuA_two_mul : range (fun m ↦ mathieuA (2 * m) q) =
    {a : ℝ | deriv (mathieuWI a q) (π / 2) = 0} := by
  simp only [mathieuA_two_mul]
  exact (infinite_setOf_deriv_mathieuWI_pi_div_two_eq_zero q).range_nthLeast
      (fun x _ ↦ finite_setOf_deriv_mathieuWI_pi_div_two_eq_zero_inter_Iio x)

/-- For real `q` the `a_{2m+1}(q)` are all the real `a` with `w_I(π/2; a, q) = 0`, that is, for
which there is a nonzero solution with `w'(0) = w(π/2) = 0` (DLMF Table 28.2.1). -/
theorem range_mathieuA_two_mul_add_one : range (fun m ↦ mathieuA (2 * m + 1) q) =
    {a : ℝ | mathieuWI a q (π / 2) = 0} := by
  simp only [mathieuA_two_mul_add_one]
  exact (infinite_setOf_mathieuWI_pi_div_two_eq_zero q).range_nthLeast
      (fun x _ ↦ finite_setOf_mathieuWI_pi_div_two_eq_zero_inter_Iio x)

/-- For real `q` the `b_{2m+1}(q)` are all the real `a` with `w_II'(π/2; a, q) = 0`, that is, for
which there is a nonzero solution with `w(0) = w'(π/2) = 0` (DLMF Table 28.2.1). -/
theorem range_mathieuB_two_mul_add_one : range (fun m ↦ mathieuB (2 * m + 1) q) =
    {a : ℝ | deriv (mathieuWII a q) (π / 2) = 0} := by
  simp only [mathieuB_two_mul_add_one]
  exact (infinite_setOf_deriv_mathieuWII_pi_div_two_eq_zero q).range_nthLeast
      (fun x _ ↦ finite_setOf_deriv_mathieuWII_pi_div_two_eq_zero_inter_Iio x)

/-- For real `q` the `b_{2m+2}(q)` are all the real `a` with `w_II(π/2; a, q) = 0`, that is, for
which there is a nonzero solution with `w(0) = w(π/2) = 0` (DLMF Table 28.2.1). -/
theorem range_mathieuB_two_mul_add_two : range (fun m ↦ mathieuB (2 * m + 2) q) =
    {a : ℝ | mathieuWII a q (π / 2) = 0} := by
  simp only [mathieuB_two_mul_add_two]
  exact (infinite_setOf_mathieuWII_pi_div_two_eq_zero q).range_nthLeast
      (fun x _ ↦ finite_setOf_mathieuWII_pi_div_two_eq_zero_inter_Iio x)

/-- `a₀(q) < a₂(q) < a₄(q) < ⋯` for real `q`. -/
theorem strictMono_mathieuA_two_mul : StrictMono fun m ↦ mathieuA (2 * m) q := by
  simp only [mathieuA_two_mul]
  exact (infinite_setOf_deriv_mathieuWI_pi_div_two_eq_zero q).strictMono_nthLeast
      (fun x _ ↦ finite_setOf_deriv_mathieuWI_pi_div_two_eq_zero_inter_Iio x)

/-- `a₁(q) < a₃(q) < a₅(q) < ⋯` for real `q`. -/
theorem strictMono_mathieuA_two_mul_add_one : StrictMono fun m ↦ mathieuA (2 * m + 1) q := by
  simp only [mathieuA_two_mul_add_one]
  exact (infinite_setOf_mathieuWI_pi_div_two_eq_zero q).strictMono_nthLeast
      (fun x _ ↦ finite_setOf_mathieuWI_pi_div_two_eq_zero_inter_Iio x)

/-- `b₁(q) < b₃(q) < b₅(q) < ⋯` for real `q`. -/
theorem strictMono_mathieuB_two_mul_add_one : StrictMono fun m ↦ mathieuB (2 * m + 1) q := by
  simp only [mathieuB_two_mul_add_one]
  exact (infinite_setOf_deriv_mathieuWII_pi_div_two_eq_zero q).strictMono_nthLeast
      (fun x _ ↦ finite_setOf_deriv_mathieuWII_pi_div_two_eq_zero_inter_Iio x)

/-- `b₂(q) < b₄(q) < b₆(q) < ⋯` for real `q`. -/
theorem strictMono_mathieuB_two_mul_add_two : StrictMono fun m ↦ mathieuB (2 * m + 2) q := by
  simp only [mathieuB_two_mul_add_two]
  exact (infinite_setOf_mathieuWII_pi_div_two_eq_zero q).strictMono_nthLeast
      (fun x _ ↦ finite_setOf_mathieuWII_pi_div_two_eq_zero_inter_Iio x)

/-- `w_I'(π/2; a, q) = 0` for `a = a_{2m}(q)`. -/
@[simp]
theorem deriv_mathieuWI_mathieuA_two_mul_pi_div_two (m : ℕ) :
    deriv (mathieuWI (mathieuA (2 * m) q) q) (π / 2) = 0 :=
  (range_mathieuA_two_mul q).subset ⟨m, rfl⟩

/-- `w_I(π/2; a, q) = 0` for `a = a_{2m+1}(q)`. -/
@[simp]
theorem mathieuWI_mathieuA_two_mul_add_one_pi_div_two (m : ℕ) :
    mathieuWI (mathieuA (2 * m + 1) q) q (π / 2) = 0 :=
  (range_mathieuA_two_mul_add_one q).subset ⟨m, rfl⟩

/-- `w_II'(π/2; a, q) = 0` for `a = b_{2m+1}(q)`. -/
@[simp]
theorem deriv_mathieuWII_mathieuB_two_mul_add_one_pi_div_two (m : ℕ) :
    deriv (mathieuWII (mathieuB (2 * m + 1) q) q) (π / 2) = 0 :=
  (range_mathieuB_two_mul_add_one q).subset ⟨m, rfl⟩

/-- `w_II(π/2; a, q) = 0` for `a = b_{2m+2}(q)`. -/
@[simp]
theorem mathieuWII_mathieuB_two_mul_add_two_pi_div_two (m : ℕ) :
    mathieuWII (mathieuB (2 * m + 2) q) q (π / 2) = 0 :=
  (range_mathieuB_two_mul_add_two q).subset ⟨m, rfl⟩

/-- For fixed real `q` the characteristic values `a_n(q)` tend to infinity with `n`. -/
theorem tendsto_mathieuA_atTop : Tendsto (fun n ↦ mathieuA n q) atTop atTop := by
  refine tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one ?_ ?_
  · simp only [mathieuA_two_mul]
    exact (infinite_setOf_deriv_mathieuWI_pi_div_two_eq_zero q).tendsto_nthLeast_atTop
      finite_setOf_deriv_mathieuWI_pi_div_two_eq_zero_inter_Iio
  · simp only [mathieuA_two_mul_add_one]
    exact (infinite_setOf_mathieuWI_pi_div_two_eq_zero q).tendsto_nthLeast_atTop
      finite_setOf_mathieuWI_pi_div_two_eq_zero_inter_Iio

/-- For fixed real `q` the characteristic values `b_n(q)` tend to infinity with `n`. -/
theorem tendsto_mathieuB_atTop : Tendsto (fun n ↦ mathieuB n q) atTop atTop := by
  refine tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one
    ((tendsto_add_atTop_iff_nat 1).1 ?_) ?_
  · simp only [mul_add_one, mathieuB_two_mul_add_two]
    exact (infinite_setOf_mathieuWII_pi_div_two_eq_zero q).tendsto_nthLeast_atTop
      finite_setOf_mathieuWII_pi_div_two_eq_zero_inter_Iio
  · simp only [mathieuB_two_mul_add_one]
    exact (infinite_setOf_deriv_mathieuWII_pi_div_two_eq_zero q).tendsto_nthLeast_atTop
      finite_setOf_deriv_mathieuWII_pi_div_two_eq_zero_inter_Iio

end Enumeration

/-! ### Symmetries -/

/-- `a_{2m}(-q) = a_{2m}(q)` (DLMF 28.2.26). -/
@[simp]
theorem mathieuA_even_neg (m : ℕ) (q : ℝ) : mathieuA (2 * m) (-q) = mathieuA (2 * m) q := by
  simp only [mathieuA_two_mul, Complex.ofReal_neg, deriv_mathieuWI_pi_div_two_neg]

/-- `a_{2m+1}(-q) = b_{2m+1}(q)` (DLMF 28.2.27). -/
@[simp]
theorem mathieuA_odd_neg (m : ℕ) (q : ℝ) :
    mathieuA (2 * m + 1) (-q) = mathieuB (2 * m + 1) q := by
  simp only [mathieuA_two_mul_add_one, mathieuB_two_mul_add_one, Complex.ofReal_neg,
    mathieuWI_pi_div_two_neg]

/-- `b_{2m+1}(-q) = a_{2m+1}(q)`, a form of DLMF 28.2.27. -/
@[simp]
theorem mathieuB_odd_neg (m : ℕ) (q : ℝ) :
    mathieuB (2 * m + 1) (-q) = mathieuA (2 * m + 1) q := by
  rw [← mathieuA_odd_neg, neg_neg]

/-- `b_{2m}(-q) = b_{2m}(q)` (DLMF 28.2.28, for `m ≥ 1`). -/
@[simp]
theorem mathieuB_even_neg (m : ℕ) (q : ℝ) : mathieuB (2 * m) (-q) = mathieuB (2 * m) q := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [mul_add_one, mathieuB_two_mul_add_two, Complex.ofReal_neg,
      mathieuWII_pi_div_two_neg]

/-! ### The case `q = 0` -/

/-- A set of real numbers `a = s²`, with `s` complex, is the set of the squares of the `f m`. -/
private theorem setOf_eq_range_sq {S : Set ℝ} {f : ℕ → ℕ}
    (h : ∀ s : ℂ, (∃ a ∈ S, (a : ℂ) = s ^ 2) → ∃ m, s ^ 2 = (f m : ℂ) ^ 2)
    (hf : ∀ m, (f m : ℝ) ^ 2 ∈ S) : S = range fun m ↦ (f m : ℝ) ^ 2 := by
  refine Subset.antisymm (fun a ha ↦ ?_) (range_subset_iff.2 hf)
  have hs : (a : ℂ) = Complex.sqrt a ^ 2 := (Complex.sq_sqrt _).symm
  obtain ⟨m, hm⟩ := h _ ⟨a, ha, hs⟩
  exact ⟨m, by exact_mod_cast (hs.trans hm).symm⟩

private theorem setOf_deriv_mathieuWI_zero : {a : ℝ | deriv (mathieuWI a 0) (π / 2) = 0} =
    range fun m : ℕ ↦ ((2 * m : ℕ) : ℝ) ^ 2 := by
  have hderiv (s : ℂ) : deriv (mathieuWI (s ^ 2) 0) (π / 2) =
      -Complex.sin (s * (π / 2)) * s := by
    rw [funext (mathieuWI_sq_zero s)]
    exact (((hasDerivAt_id _).const_mul s).ccos.congr_deriv (by simp)).deriv
  refine setOf_eq_range_sq (fun s ⟨a, ha, has⟩ ↦ ?_) fun m ↦ ?_
  · rw [mem_ofPred_eq, has, hderiv, mul_eq_zero, neg_eq_zero] at ha
    rcases ha with ha | rfl
    exacts [Complex.exists_sq_eq_of_sin_mul_pi_div_two_eq_zero ha, ⟨0, by simp⟩]
  · rw [mem_ofPred_eq, Complex.ofReal_pow, hderiv]
    have : Complex.sin (((2 * m : ℕ) : ℝ) * (π / 2)) = 0 := by
      rw [← Complex.sin_nat_mul_pi m]
      congr 1
      push_cast
      ring
    rw [this, neg_zero, zero_mul]

private theorem setOf_mathieuWI_zero : {a : ℝ | mathieuWI a 0 (π / 2) = 0} =
    range fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
  refine setOf_eq_range_sq (fun s ⟨a, ha, has⟩ ↦ ?_) fun m ↦ ?_
  · rw [mem_ofPred_eq, has, mathieuWI_sq_zero] at ha
    exact Complex.exists_sq_eq_of_cos_mul_pi_div_two_eq_zero ha
  · rw [mem_ofPred_eq, Complex.ofReal_pow, mathieuWI_sq_zero, Complex.cos_eq_zero_iff]
    exact ⟨m, by push_cast; ring⟩

private theorem setOf_mathieuWII_zero : {a : ℝ | mathieuWII a 0 (π / 2) = 0} =
    range fun m : ℕ ↦ ((2 * m + 2 : ℕ) : ℝ) ^ 2 := by
  refine setOf_eq_range_sq (fun s ⟨a, ha, has⟩ ↦ ?_) fun m ↦ ?_
  · rw [mem_ofPred_eq, has] at ha
    have hs : s ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, mathieuWII_zero_zero] at ha
      exact div_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) two_ne_zero ha
    rw [mathieuWII_sq_zero hs, div_eq_zero_iff, or_iff_left hs] at ha
    obtain ⟨m, hm⟩ := Complex.exists_sq_eq_of_sin_mul_pi_div_two_eq_zero ha
    cases m with
    | zero => exact absurd (by simpa using hm) hs
    | succ m => exact ⟨m, by rw [hm, mul_add_one]⟩
  · have hm : (((2 * m + 2 : ℕ) : ℝ) : ℂ) ≠ 0 := by norm_cast
    rw [mem_ofPred_eq, Complex.ofReal_pow, mathieuWII_sq_zero hm, div_eq_zero_iff,
      Complex.sin_eq_zero_iff]
    exact .inl ⟨m + 1, by push_cast; ring⟩

private theorem strictMono_natCast_sq {f : ℕ → ℕ} (hf : StrictMono f) :
    StrictMono fun m ↦ (f m : ℝ) ^ 2 :=
  fun _ _ h ↦ pow_lt_pow_left₀ (Nat.cast_lt.2 (hf h)) (Nat.cast_nonneg _) two_ne_zero

/-- `a_n(0) = n²`. -/
@[simp]
theorem mathieuA_zero_right (n : ℕ) : mathieuA n 0 = n ^ 2 := by
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · rw [mathieuA_two_mul, Complex.ofReal_zero, setOf_deriv_mathieuWI_zero]
    exact (strictMono_natCast_sq fun _ _ h ↦ by omega).nthLeast_range m
  · rw [mathieuA_two_mul_add_one, Complex.ofReal_zero, setOf_mathieuWI_zero]
    exact (strictMono_natCast_sq fun _ _ h ↦ by omega).nthLeast_range m

/-- `b_n(0) = n²`. For `n = 0` this is the convention `b_0 = 0`. -/
@[simp]
theorem mathieuB_zero_right (n : ℕ) : mathieuB n 0 = n ^ 2 := by
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · cases m with
    | zero => simp
    | succ m =>
      rw [mul_add_one, mathieuB_two_mul_add_two, Complex.ofReal_zero, setOf_mathieuWII_zero]
      exact (strictMono_natCast_sq fun _ _ h ↦ by omega).nthLeast_range m
  · rw [← mathieuA_odd_neg, neg_zero, mathieuA_zero_right]

/-! ### Periodic solutions -/

section Periodic

variable {a : ℂ}

/-- For real `q`, if `w_I(π; a, q) = t` with `-1 ≤ t ≤ 1`, then `a` is real. -/
theorem exists_eq_ofReal_of_mathieuWI_pi_eq {t : ℝ} (ht : |t| ≤ 1)
    (h : mathieuWI a q π = t) : ∃ r : ℝ, a = r := by
  refine ⟨a.re, (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 ?_)).symm⟩
  refine im_eq_zero_of_hillDiscriminant_eq_ofReal (continuous_mathieuPotential q) (t := 2 * t)
    (by rw [abs_mul, abs_two]; linarith) ?_
  rw [hillDiscriminant_mathieu, h, Complex.ofReal_mul, Complex.ofReal_ofNat]

private theorem exists_eq_ofReal_iff_mem_range {f : ℕ → ℝ} {F : ℂ → ℂ}
    (hf : range f = {a : ℝ | F a = 0}) {r : ℝ} : (∃ m, (r : ℂ) = f m) ↔ F r = 0 := by
  have h : r ∈ range f ↔ F r = 0 := by rw [hf, mem_ofPred_eq]
  rw [← h]
  exact exists_congr fun m ↦ by rw [Complex.ofReal_inj, eq_comm]

private theorem exists_mathieuSolution_multiplier_iff {t : ℝ} (ht : t ^ 2 = 1)
    {f g : ℕ → ℝ} {F G : ℂ → ℂ}
    (hroot : ∀ r : ℝ, mathieuWI r q π = t ↔ F r = 0 ∨ G r = 0)
    (hf : range f = {r : ℝ | F r = 0}) (hg : range g = {r : ℝ | G r = 0}) :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ ∀ z, w (z + π) = t * w z) ↔
      ∃ m, a = f m ∨ a = g m := by
  have ht' : (t : ℂ) ^ 2 = 1 := by exact_mod_cast ht
  have hreal (r : ℝ) : mathieuWI r q π = t ↔ ∃ m, (r : ℂ) = f m ∨ (r : ℂ) = g m := by
    rw [hroot, exists_or, exists_eq_ofReal_iff_mem_range hf, exists_eq_ofReal_iff_mem_range hg]
  rw [exists_mathieuSolution_forall_add_pi_eq_mul_iff]
  constructor
  · intro h
    have he : mathieuWI a q π = t := by
      linear_combination - (t : ℂ) / 2 * h + ((t : ℂ) / 2 - mathieuWI a q π) * ht'
    obtain ⟨r, rfl⟩ := exists_eq_ofReal_of_mathieuWI_pi_eq
      (by rw [abs_le]; constructor <;> nlinarith) he
    exact (hreal r).1 he
  · intro h
    have he : mathieuWI a q π = t := by
      rcases h with ⟨m, rfl | rfl⟩
      exacts [(hreal _).2 ⟨m, .inl rfl⟩, (hreal _).2 ⟨m, .inr rfl⟩]
    rw [he]
    linear_combination -ht'

/-- For real `q` and complex `a`, Mathieu's equation has a nonzero entire solution of period `π` if
and only if `a` is one of the characteristic values `a_{2m}(q)`, `b_{2m+2}(q)`, `m ≥ 0`. -/
theorem exists_isMathieuSolution_periodic_pi_iff :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Periodic w π) ↔
      ∃ m, a = mathieuA (2 * m) q ∨ a = mathieuB (2 * m + 2) q := by
  simpa only [Complex.ofReal_one, one_mul, Function.Periodic] using
    (exists_mathieuSolution_multiplier_iff (a := a) (q := q) (t := 1) (by norm_num)
      (F := fun a ↦ deriv (mathieuWI a q) (π / 2))
      (G := fun a ↦ mathieuWII a q (π / 2))
      (fun r ↦ by simp only [Complex.ofReal_one, mathieuWI_pi_eq_one_iff])
      (range_mathieuA_two_mul q) (range_mathieuB_two_mul_add_two q))

/-- For real `q` and complex `a`, Mathieu's equation has a nonzero entire solution of antiperiod `π`
if and only if `a` is one of the characteristic values `a_{2m+1}(q)`, `b_{2m+1}(q)`, `m ≥ 0`. -/
theorem exists_isMathieuSolution_antiperiodic_pi_iff :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Antiperiodic w π) ↔
      ∃ m, a = mathieuA (2 * m + 1) q ∨ a = mathieuB (2 * m + 1) q := by
  simpa only [Complex.ofReal_one, Complex.ofReal_neg, neg_one_mul, Function.Antiperiodic] using
    (exists_mathieuSolution_multiplier_iff (a := a) (q := q) (t := -1) (by norm_num)
      (F := fun a ↦ mathieuWI a q (π / 2))
      (G := fun a ↦ deriv (mathieuWII a q) (π / 2))
      (fun r ↦ by simp only [Complex.ofReal_one, Complex.ofReal_neg, mathieuWI_pi_eq_neg_one_iff])
      (range_mathieuA_two_mul_add_one q) (range_mathieuB_two_mul_add_one q))

/-- For real `q` and complex `a`, Mathieu's equation has a nonzero entire solution of period `2π` if
and only if `a = a_n(q)` for some `n ≥ 0` or `a = b_n(q)` for some `n ≥ 1`. -/
theorem exists_isMathieuSolution_periodic_two_mul_pi_iff :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Periodic w (2 * π)) ↔
      ∃ n, a = mathieuA n q ∨ n ≠ 0 ∧ a = mathieuB n q := by
  have h1 : (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Periodic w (2 * π)) ↔
      (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Periodic w π) ∨
        ∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Antiperiodic w π := by
    constructor
    · rintro ⟨w, hw, hw0, hper⟩
      by_cases h : (fun z ↦ w (z + π)) + w = 0
      · exact .inr ⟨w, hw, hw0, fun z ↦ eq_neg_of_add_eq_zero_left (congrFun h z)⟩
      · refine .inl ⟨_, hw.comp_add_pi.add hw, h, fun z ↦ ?_⟩
        simp only [Pi.add_apply]
        rw [add_assoc, ← two_mul, hper, add_comm]
    · rintro (⟨w, hw, hw0, h⟩ | ⟨w, hw, hw0, h⟩)
      · exact ⟨w, hw, hw0, by simpa using h.nat_mul 2⟩
      · exact ⟨w, hw, hw0, h.periodic_two_mul⟩
  rw [h1, exists_isMathieuSolution_periodic_pi_iff, exists_isMathieuSolution_antiperiodic_pi_iff]
  constructor
  · rintro (⟨m, h | h⟩ | ⟨m, h | h⟩)
    exacts [⟨_, .inl h⟩, ⟨_, .inr ⟨by omega, h⟩⟩, ⟨_, .inl h⟩, ⟨_, .inr ⟨by omega, h⟩⟩]
  · rintro ⟨n, h⟩
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · rcases h with h | ⟨hm, h⟩
      · exact .inl ⟨m, .inl h⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul hm)
        exact .inl ⟨k, .inr h⟩
    · exact .inr ⟨m, h.imp_right And.right⟩

end Periodic

/-- For real `q ≠ 0`, no even and odd basic solutions of period `2π` coexist (Ince).
Thus the two families of characteristic values are disjoint, excluding the placeholder `b₀`. -/
theorem mathieuA_ne_mathieuB {m n : ℕ} (hn : n ≠ 0) (hq : q ≠ 0) :
    mathieuA m q ≠ mathieuB n q := by
  intro h
  refine mathieuMonodromy_ne_smul_one (a := mathieuA m q) (Complex.ofReal_ne_zero.2 hq)
    (mathieuWI (mathieuA m q) q π) ?_
  have hA : deriv (mathieuWI (mathieuA m q) q) π = 0 := by
    rw [deriv_mathieuWI_pi]
    obtain ⟨k, rfl | rfl⟩ := m.even_or_odd' <;> simp
  have hB : mathieuWII (mathieuA m q) q π = 0 := by
    rw [h, mathieuWII_pi]
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (right_ne_zero_of_mul hn)
      simp [mul_add_one]
    · simp
  rw [mathieuMonodromy_def, hB, hA, ← mathieuWI_pi_eq_deriv_mathieuWII_pi]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end TauCeti
