/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Convex.Uniform.TwoUniform
public import TauCeti.Analysis.Fourier.BooleanCube.Noise.TwoPointMoment
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.MeasureTheory.Integral.ReverseMinkowski

/-!
# The squared norm of a finite `ℓᵖ` product

Let `E i`, for `i` in a finite type, be real normed spaces and `1 ≤ p ≤ 2`. If every `E i` is
two-uniformly convex with constant `c`, then the `ℓᵖ` product `PiLp p E` is two-uniformly convex
with constant `c (p - 1)`:

`‖x‖ ^ 2 + c (p - 1) ‖y‖ ^ 2 ≤ (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2`.

For inner product spaces `E i`, in particular for `E i = ℝ`, the constant is `p - 1`. This is the
commutative and finite case of the inequality of Ball, Carlen and Lieb. Hence `‖·‖ ^ 2 / 2` is
`(p - 1)`-strongly convex for the `ℓᵖ` norm. For `1 < p < ∞` it is also differentiable everywhere,
the origin included. With these two properties it serves as the mirror map of the `p`-norm
algorithms of online convex optimization, which for `1 < p ≤ 2` interpolate between the geometries
of the `ℓ¹` and the Euclidean norm. At `p = 1` the constant vanishes: the `ℓ¹` norm of a plane is
not strictly convex.

The proof follows Ball, Carlen and Lieb. In each `E i`, Bonami's two-point inequality bounds
`‖x i‖ ^ 2 + c (p - 1) ‖y i‖ ^ 2` by the square of the `p`-th moment of `x i ± y i`, and the
reverse Minkowski inequality with exponent `p / 2 ≤ 1` sums these bounds over `i`.

## Main results

* `TauCeti.isTwoUniformlyConvex_piLp`: the two-uniform convexity of `PiLp p E`.
* `PiLp.strongConvexOn_norm_sq_div_two`: for inner product spaces `E i` and `1 ≤ p ≤ 2`, the
  function `‖·‖ ^ 2 / 2` is `(p - 1)`-strongly convex on every convex set of `PiLp p E`.
* `PiLp.differentiable_norm_sq`: for inner product spaces `E i` and `1 < p < ∞`, the function
  `‖·‖ ^ 2` is differentiable on `PiLp p E`.

## References

* K. Ball, E. A. Carlen and E. H. Lieb, *Sharp uniform convexity and smoothness inequalities for
  trace norms*, Invent. Math. 115 (1994), 463–482.
* F. Orabona, *A modern introduction to online learning*, arXiv:1912.13213, Lemma 6.35, for the
  strong convexity on `ℝ ^ d`.

## Provenance

Adapted from LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/Analysis/Convex/PNorm.lean`, declarations `PiLp.norm_sq_add_mul_norm_sq_le` and
`PiLp.strongConvexOn_norm_sq_div_two`, stated there for real coordinates. Here the coordinates are
in two-uniformly convex spaces, and the two-point inequality is Bonami's.
-/

public section

open Finset
open scoped ENNReal

namespace TauCeti

/-- In a real seminormed space that is two-uniformly convex with constant `c`, for `1 ≤ p ≤ 2`,
`‖x‖ ^ 2 + c (p - 1) ‖y‖ ^ 2` is at most the square of the two-point moment
`((‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2) ^ p⁻¹`. At `p = 2` this is the definition of two-uniform
convexity. -/
theorem IsTwoUniformlyConvex.norm_sq_add_mul_norm_sq_le_twoPointMoment_sq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c p : ℝ} (h : IsTwoUniformlyConvex E c)
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (x y : E) :
    ‖x‖ ^ 2 + c * (p - 1) * ‖y‖ ^ 2 ≤ twoPointMoment p x y ^ 2 := by
  have hρ := Real.sq_sqrt (sub_nonneg.2 hp₁)
  have hρ₁ : |√(p - 1)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    linarith
  calc ‖x‖ ^ 2 + c * (p - 1) * ‖y‖ ^ 2
      = ‖x‖ ^ 2 + c * ‖√(p - 1) • y‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hρ]
        ring
    _ ≤ (‖x + √(p - 1) • y‖ ^ 2 + ‖x - √(p - 1) • y‖ ^ 2) / 2 :=
        isTwoUniformlyConvex_iff.1 h _ _
    _ = twoPointMoment 2 x (√(p - 1) • y) ^ 2 := by
        simp only [twoPointMoment_def, Real.rpow_two, ← one_div]
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    _ ≤ twoPointMoment p x y ^ 2 := by
        gcongr
        · exact twoPointMoment_nonneg _ _ _
        · rw [twoPointMoment_eq_twoPointNorm p]
          exact (twoPointMoment_smul_le_twoPointNorm zero_le_two hρ₁ x y).trans
            (twoPointNorm_mul_le hp₂ one_lt_two (by rw [hρ]; linarith) _ _)

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : ι → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {c : ℝ}

private theorem isTwoUniformlyConvex_piLp_of_nonneg (hc : 0 ≤ c) (hp : p ≤ 2)
    (h : ∀ i, IsTwoUniformlyConvex (E i) c) :
    IsTwoUniformlyConvex (PiLp p E) (c * (p.toReal - 1)) := by
  refine isTwoUniformlyConvex_iff.2 fun x y ↦ ?_
  have hP₁ : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp)
      (Fact.out : 1 ≤ p)
  have hP₂ : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp
  have hP₀ : 0 < p.toReal := zero_lt_one.trans_le hP₁
  have hC : 0 ≤ c * (p.toReal - 1) := mul_nonneg hc (sub_nonneg.2 hP₁)
  have h_pow {u : ℝ} (hu : 0 ≤ u) : (u ^ 2) ^ (p.toReal / 2) = u ^ p.toReal := by
    rw [← Real.rpow_natCast_mul hu, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  have h_sq (z : PiLp p E) : ‖z‖ ^ 2 = (‖z‖ ^ p.toReal) ^ (1 / (p.toReal / 2)) := by
    rw [← h_pow (norm_nonneg z), ← Real.rpow_mul (sq_nonneg _),
      mul_one_div_cancel (by positivity), Real.rpow_one]
  calc ‖x‖ ^ 2 + c * (p.toReal - 1) * ‖y‖ ^ 2
      = (∑ i, (‖x i‖ ^ 2) ^ (p.toReal / 2)) ^ (1 / (p.toReal / 2)) +
          (∑ i, (c * (p.toReal - 1) * ‖y i‖ ^ 2) ^ (p.toReal / 2)) ^ (1 / (p.toReal / 2)) := by
        simp_rw [Real.mul_rpow hC (sq_nonneg _), h_pow (norm_nonneg _), ← mul_sum,
          ← PiLp.norm_rpow_eq_sum hP₀]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC,
          mul_one_div_cancel (by positivity), Real.rpow_one, ← h_sq, ← h_sq]
    _ ≤ (∑ i, (‖x i‖ ^ 2 + c * (p.toReal - 1) * ‖y i‖ ^ 2) ^ (p.toReal / 2)) ^
          (1 / (p.toReal / 2)) :=
        Real.Lp_add_Lp_le_of_le_one _ (by positivity) (by linarith) (fun _ _ ↦ sq_nonneg _)
          fun _ _ ↦ mul_nonneg hC (sq_nonneg _)
    _ ≤ (∑ i, (twoPointMoment p.toReal (x i) (y i) ^ 2) ^ (p.toReal / 2)) ^
          (1 / (p.toReal / 2)) := by
        gcongr with i
        exact (h i).norm_sq_add_mul_norm_sq_le_twoPointMoment_sq hP₁ hP₂ _ _
    _ = (1 / 2 * ‖x + y‖ ^ p.toReal + 1 / 2 * ‖x - y‖ ^ p.toReal) ^ (1 / (p.toReal / 2)) := by
        simp_rw [h_pow (twoPointMoment_nonneg _ _ _), PiLp.norm_rpow_eq_sum hP₀,
          twoPointMoment_def, PiLp.add_apply, PiLp.sub_apply, mul_sum, ← sum_add_distrib]
        congr 2 with i
        rw [Real.rpow_inv_rpow (by positivity) hP₀.ne']
        ring
    _ ≤ 1 / 2 * (‖x + y‖ ^ p.toReal) ^ (1 / (p.toReal / 2)) +
          1 / 2 * (‖x - y‖ ^ p.toReal) ^ (1 / (p.toReal / 2)) :=
        (convexOn_rpow ((one_le_div (by positivity)).2 (by linarith))).2
          (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity)) one_half_pos.le
          one_half_pos.le (add_halves 1)
    _ = (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 := by
        rw [← h_sq, ← h_sq]
        ring

/-- **The inequality of Ball, Carlen and Lieb for finite `ℓᵖ` products.** For `1 ≤ p ≤ 2`, if each
of the finitely many real seminormed spaces `E i` is two-uniformly convex with constant `c`, then
`PiLp p E` is two-uniformly convex with constant `c * (p - 1)`. -/
theorem isTwoUniformlyConvex_piLp (hp : p ≤ 2) (h : ∀ i, IsTwoUniformlyConvex (E i) c) :
    IsTwoUniformlyConvex (PiLp p E) (c * (p.toReal - 1)) := by
  rcases le_total 0 c with hc | hc
  · exact isTwoUniformlyConvex_piLp_of_nonneg hc hp h
  · have hP₁ : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp)
        (Fact.out : 1 ≤ p)
    exact (isTwoUniformlyConvex_zero _).mono
      (mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.2 hP₁))

end TauCeti

namespace PiLp

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- **The squared `ℓᵖ` norm is strongly convex.** For `1 ≤ p ≤ 2` and real inner product spaces
`E i`, for instance `E i = ℝ`, the function `‖·‖ ^ 2 / 2` is `(p - 1)`-strongly convex, for the
`ℓᵖ` norm, on every convex set of `PiLp p E`. -/
theorem strongConvexOn_norm_sq_div_two (hp : p ≤ 2) {s : Set (PiLp p E)} (hs : Convex ℝ s) :
    StrongConvexOn s (p.toReal - 1) fun x ↦ ‖x‖ ^ 2 / 2 := by
  simpa using (TauCeti.isTwoUniformlyConvex_piLp hp fun i ↦
    TauCeti.isTwoUniformlyConvex_one_of_innerProductSpace ℝ).strongConvexOn_norm_sq_div_two hs

/-- For `1 < p < ∞` and real inner product spaces `E i`, the squared norm of `PiLp p E` is
differentiable everywhere, the origin included. -/
theorem differentiable_norm_sq (hp₁ : 1 < p) (hp : p ≠ ∞) :
    Differentiable ℝ fun x : PiLp p E ↦ ‖x‖ ^ 2 := by
  have hP₁ : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp hp₁
  have hP₀ : 0 < p.toReal := zero_lt_one.trans hP₁
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact (Asymptotics.IsBigO.hasFDerivAt (n := 2) (by simpa using Asymptotics.isBigO_refl _ _)
      one_lt_two).differentiableAt
  · have hsum : DifferentiableAt ℝ (fun x : PiLp p E ↦ ∑ i, ‖x i‖ ^ p.toReal) x :=
      .fun_sum fun i _ ↦ (differentiable_norm_rpow hP₁ _).comp x
        (proj (𝕜 := ℝ) p E i).differentiableAt
    have hx' : ∑ i, ‖x i‖ ^ p.toReal ≠ 0 := by
      rw [← norm_rpow_eq_sum hP₀]
      exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _).ne'
    simp only [norm_eq_sum hP₀]
    exact (hsum.rpow_const (Or.inl hx')).pow 2

end PiLp
