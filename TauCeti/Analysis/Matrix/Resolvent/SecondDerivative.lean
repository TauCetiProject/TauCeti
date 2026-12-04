/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.Derivative

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.RingInverse

/-!
# Second derivatives of resolvent traces

Let `A` be a complex square matrix and `z` a scalar with `A - z • 1` invertible, for instance a
Hermitian `A` and a nonreal `z`, and let `R = (A - z • 1)⁻¹`. A complex entry `w` placed at
position `(p, q)`, together with its conjugate at `(q, p)`, perturbs `A` by the Hermitian matrix
`w • E + conj w • Eᴴ`, where `E` is the matrix unit at `(p, q)`. Writing `w = c (u + i v)` with
real coordinates `u` and `v`, the second derivatives of the resolvent trace in `u` and in `v` are
`2 tr(R B R B R)` for `B = c • E + conj c • Eᴴ` and for `B = (i c) • E + conj (i c) • Eᴴ`. Their
difference is

`4 (c² R q p (R²) q p + conj c ² R p q (R²) p q)`:

the mixed terms in `E` and `Eᴴ` cancel. For Hermitian `A` and nonreal `z`, the sum of these
differences over any set of positions is at most `8 ‖c‖² N |Im z|⁻³` in norm, where `N` is the
dimension, by the Cauchy–Schwarz inequality and the bound of the Frobenius norm by `√N` times the
operator norm. Each single second derivative is only bounded by a constant times
`‖c‖² |Im z|⁻³`, so summing these bounds over all `N²` positions gives only
`N² ‖c‖² |Im z|⁻³`; the cancellation gains the factor `N`.

In Gaussian comparison arguments for random matrices with independent complex entries, these
differences are the second-order terms produced by changing the pseudo-variance `E w²` of the
entries while keeping `E |w|²` fixed. With `‖c‖² = 1/n` and the normalized trace of a
`2n`-dimensional Hermitian dilation they are of order `1/n`, so the limits of normalized
resolvent traces do not depend on the pseudo-variance.

Along an affine family `y ↦ A + Λ y` whose value at `x` is Hermitian, the second derivative of the
resolvent trace at `x` is bounded by `2 N ‖Λ‖² |Im z|⁻³`, by the ring-inverse bound
`TauCeti.norm_iteratedFDeriv_two_ringInverse_add_le` and `|tr M| ≤ N ‖M‖`. For a Hermitian family
this bound is uniform in `x`, which is the bounded-second-derivative hypothesis of Gaussian
interpolation (`TauCeti.Probability.hasDerivAt_integral_multivariateGaussian_interpolate`).

## Main results

* `Matrix.iteratedDeriv_two_trace_inv_add_smul_sub_smul_one`: the second derivative
  `2 tr(R B R B R)` of a resolvent trace along a perturbation `B`.
* `Matrix.iteratedDeriv_two_trace_inv_add_smul_single_sub_iteratedDeriv_two`: the exact
  difference of the second derivatives along the real and imaginary directions of one entry.
* `Matrix.IsHermitian.norm_sum_iteratedDeriv_two_trace_inv_add_smul_single_sub_iteratedDeriv_two_le`
  bounds the sum of these differences over any set of positions by `8 ‖c‖² N |Im z|⁻³`.
* `Matrix.IsHermitian.norm_iteratedFDeriv_two_trace_inv_add_sub_smul_one_le`: along an affine
  family `y ↦ A + Λ y`, Hermitian at `x`, the second derivative of the resolvent trace at `x` has
  norm at most `2 N ‖Λ‖² |Im z|⁻³`.
* `Matrix.contDiff_trace_inv_add_sub_smul_one`: along an affine family `y ↦ A + Λ y` with
  `A + Λ y - z • 1` invertible for every `y`, the resolvent trace is smooth.

## References

* C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, §4.5
  (the limit of the singular-value laws of `X/√n - z` depends only on `E |w|²`).
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Lemma 7.2.7
  (Gaussian interpolation).
-/

public section

noncomputable section

open Complex Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace `tr(R E R E R)` for the matrix unit `E` at `(p, q)` is `R q p (R²) q p`. -/
private theorem trace_mul_single_mul_single_mul (R : Matrix n n ℂ) (p q : n) :
    (R * single p q 1 * R * single p q 1 * R).trace = R q p * (R * R) q p := by
  have h : single p q (1 : ℂ) * (R * (single p q 1 * R)) = single p q (R q p) * R := by
    simp only [← Matrix.mul_assoc, single_mul_mul_single, one_mul, mul_one]
  simp only [Matrix.mul_assoc]
  rw [h, trace_mul_comm, Matrix.mul_assoc, trace_single_mul, smul_eq_mul]

omit [DecidableEq n] in
/-- Expansion of `tr(R B R B R)` for `B = a • E + b • F`. -/
private theorem trace_mul_smul_add_smul_sq (R E F : Matrix n n ℂ) (a b : ℂ) :
    (R * (a • E + b • F) * R * (a • E + b • F) * R).trace =
      a ^ 2 * (R * E * R * E * R).trace +
        a * b * ((R * E * R * F * R).trace + (R * F * R * E * R).trace) +
          b ^ 2 * (R * F * R * F * R).trace := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add,
    trace_smul, smul_eq_mul]
  ring

/-- The second derivative of a resolvent trace along any perturbation `B` is
`2 tr(R B R B R)`, where `R` is the resolvent at the evaluation point. Invertibility is needed
only at that point. -/
theorem iteratedDeriv_two_trace_inv_add_smul_sub_smul_one {A B : Matrix n n ℂ} {t : ℝ} {z : ℂ}
    (h : IsUnit (A + t • B - z • 1)) :
    iteratedDeriv 2 (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹.trace) t =
      2 * ((A + t • B - z • 1)⁻¹ * B * (A + t • B - z • 1)⁻¹ * B *
        (A + t • B - z • 1)⁻¹).trace := by
  let L := (traceLinearMap n ℝ ℂ).toContinuousLinearMap
  have hL (M : Matrix n n ℂ) : L M = M.trace := by simp [L]
  have hs : ContDiffAt ℝ 2 (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹) t := by
    have hd : ContDiff ℝ 2 (fun s : ℝ ↦ A + s • B - z • 1) := by fun_prop
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using hd.contDiffAt.inverse h
  have heq : (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹.trace) =
      L ∘ (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹) := by
    ext s
    exact (hL _).symm
  have hk := TauCeti.iteratedDeriv_ringInverse_add_smul (A - z • 1) B 2
    (by rwa [sub_add_eq_add_sub])
  simp only [sub_add_eq_add_sub, ← Matrix.nonsing_inv_eq_ringInverse] at hk
  rw [heq, L.iteratedDeriv_comp_left hs le_rfl, hL, hk, trace_smul]
  norm_num [pow_two, Matrix.mul_assoc]

omit [Fintype n] in
/-- The perturbation `c • E + conj c • Eᴴ` of an entry and its conjugate. -/
private theorem single_add_conjTranspose_single (p q : n) (c : ℂ) :
    single p q c + (single p q c)ᴴ = c • single p q 1 + conj c • single q p 1 := by
  rw [conjTranspose_single, smul_single, smul_single, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one, starRingEnd_apply]

/-- **Real and imaginary directions of one entry.** The second derivatives of a resolvent trace
along `c • E + conj c • Eᴴ` and along `(i c) • E + conj (i c) • Eᴴ`, where `E` is the matrix unit
at `(p, q)`, differ by `4 (c² R q p (R²) q p + conj c ² R p q (R²) p q)`. Invertibility is needed
only at the evaluation point. -/
theorem iteratedDeriv_two_trace_inv_add_smul_single_sub_iteratedDeriv_two {A : Matrix n n ℂ}
    {z : ℂ} (h : IsUnit (A - z • 1)) (p q : n) (c : ℂ) :
    let R := (A - z • 1)⁻¹
    iteratedDeriv 2
        (fun t : ℝ ↦ (A + t • (single p q c + (single p q c)ᴴ) - z • 1)⁻¹.trace) 0 -
      iteratedDeriv 2
        (fun t : ℝ ↦ (A + t • (single p q (I * c) + (single p q (I * c))ᴴ) - z • 1)⁻¹.trace)
        0 =
      4 * (c ^ 2 * (R q p * (R * R) q p) + conj c ^ 2 * (R p q * (R * R) p q)) := by
  dsimp only
  have h₀ (B : Matrix n n ℂ) : IsUnit (A + (0 : ℝ) • B - z • 1) := by simpa using h
  rw [iteratedDeriv_two_trace_inv_add_smul_sub_smul_one (h₀ _),
    iteratedDeriv_two_trace_inv_add_smul_sub_smul_one (h₀ _)]
  simp only [zero_smul, add_zero, single_add_conjTranspose_single, trace_mul_smul_add_smul_sq]
  set R := (A - z • 1)⁻¹
  rw [trace_mul_single_mul_single_mul R p q, trace_mul_single_mul_single_mul R q p, map_mul,
    conj_I]
  linear_combination (2 * c * conj c * ((R * single p q 1 * R * single q p 1 * R).trace +
    (R * single q p 1 * R * single p q 1 * R).trace) -
      2 * (c ^ 2 * (R q p * (R * R) q p) + conj c ^ 2 * (R p q * (R * R) p q))) * I_sq

namespace IsHermitian

/-- **Pseudo-variance cancellation.** Summed over any set `s` of positions, the differences
between the second derivatives of a resolvent trace along the real and imaginary directions
`c • E + conj c • Eᴴ` and `(i c) • E + conj (i c) • Eᴴ` of the entries are at most
`8 ‖c‖² N |Im z|⁻³` in norm, where `N` is the dimension. Each single second derivative can be of
order `‖c‖² |Im z|⁻³`, so the bound gains a factor `N` over the trivial bound when `s` has order
`N²` positions. -/
theorem norm_sum_iteratedDeriv_two_trace_inv_add_smul_single_sub_iteratedDeriv_two_le
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℂ) (s : Finset (n × n)) {z : ℂ} (hz : z.im ≠ 0) :
    ‖∑ pq ∈ s, (iteratedDeriv 2 (fun t : ℝ ↦
          (A + t • (single pq.1 pq.2 c + (single pq.1 pq.2 c)ᴴ) - z • 1)⁻¹.trace) 0 -
        iteratedDeriv 2 (fun t : ℝ ↦
          (A + t • (single pq.1 pq.2 (I * c) + (single pq.1 pq.2 (I * c))ᴴ) -
            z • 1)⁻¹.trace) 0)‖ ≤
      8 * ‖c‖ ^ 2 * Fintype.card n * |z.im|⁻¹ ^ 3 := by
  set R := (A - z • 1)⁻¹ with hR
  have hRn : ‖R‖ ≤ |z.im|⁻¹ := by
    simpa using hA.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz)
  have hRR : ‖R‖ * ‖R * R‖ ≤ |z.im|⁻¹ ^ 3 := by
    rw [pow_three]
    gcongr
    exact (norm_mul_le R R).trans (by gcongr)
  simp only [iteratedDeriv_two_trace_inv_add_smul_single_sub_iteratedDeriv_two
    (hA.isUnit_sub_smul_one_of_im_ne_zero hz) _ _ c, ← hR]
  -- The positions `(q, p)` of the swapped set are again distinct.
  have hswap : ∑ pq ∈ s, ‖R pq.2 pq.1‖ * ‖(R * R) pq.2 pq.1‖ =
      ∑ pq ∈ s.image Prod.swap, ‖R pq.1 pq.2‖ * ‖(R * R) pq.1 pq.2‖ := by
    rw [sum_image fun x _ y _ h ↦ Prod.swap_injective h]
    simp only [Prod.fst_swap, Prod.snd_swap]
  -- Cauchy–Schwarz, with the Frobenius norm at most `√N` times the operator norm.
  have hCS (t : Finset (n × n)) : ∑ pq ∈ t, ‖R pq.1 pq.2‖ * ‖(R * R) pq.1 pq.2‖ ≤
      Fintype.card n * (‖R‖ * ‖R * R‖) := by
    have hM := R.sum_norm_sq_le_card_mul_l2_opNorm_sq t
    have hM' := (R * R).sum_norm_sq_le_card_mul_l2_opNorm_sq t
    calc
      _ ≤ √(∑ pq ∈ t, ‖R pq.1 pq.2‖ ^ 2) * √(∑ pq ∈ t, ‖(R * R) pq.1 pq.2‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt t _ _
      _ ≤ √(Fintype.card n * ‖R‖ ^ 2) * √(Fintype.card n * ‖R * R‖ ^ 2) := by gcongr
      _ = Fintype.card n * (‖R‖ * ‖R * R‖) := by
        rw [← Real.sqrt_mul (by positivity), show (Fintype.card n : ℝ) * ‖R‖ ^ 2 *
          (Fintype.card n * ‖R * R‖ ^ 2) = (Fintype.card n * (‖R‖ * ‖R * R‖)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
  calc
    _ ≤ ∑ pq ∈ s, ‖4 * (c ^ 2 * (R pq.2 pq.1 * (R * R) pq.2 pq.1) +
        conj c ^ 2 * (R pq.1 pq.2 * (R * R) pq.1 pq.2))‖ := norm_sum_le _ _
    _ ≤ ∑ pq ∈ s, 4 * ‖c‖ ^ 2 * (‖R pq.2 pq.1‖ * ‖(R * R) pq.2 pq.1‖ +
        ‖R pq.1 pq.2‖ * ‖(R * R) pq.1 pq.2‖) := by
      refine sum_le_sum fun pq _ ↦ ?_
      rw [norm_mul, mul_add]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans_eq ?_
      simp only [norm_mul, norm_pow, Complex.norm_conj, RCLike.norm_ofNat]
      ring
    _ = 4 * ‖c‖ ^ 2 * (∑ pq ∈ s.image Prod.swap, ‖R pq.1 pq.2‖ * ‖(R * R) pq.1 pq.2‖ +
        ∑ pq ∈ s, ‖R pq.1 pq.2‖ * ‖(R * R) pq.1 pq.2‖) := by
      rw [← hswap, ← sum_add_distrib, mul_sum]
    _ ≤ 4 * ‖c‖ ^ 2 * (Fintype.card n * (‖R‖ * ‖R * R‖) +
        Fintype.card n * (‖R‖ * ‖R * R‖)) := by gcongr <;> exact hCS _
    _ = 8 * ‖c‖ ^ 2 * Fintype.card n * (‖R‖ * ‖R * R‖) := by ring
    _ ≤ _ := by gcongr

/-- **Second derivatives of resolvent traces along affine families.** If `A + Λ x` is Hermitian
and `z` is nonreal, then the second derivative at `x` of `y ↦ tr((A + Λ y - z • 1)⁻¹)` has norm at
most `2 N ‖Λ‖² |Im z|⁻³`, where `N` is the dimension and `‖Λ‖` is measured with the `ℓ²` operator
norm on matrices. For a family of Hermitian matrices the bound is uniform in `x`. Over `𝕜 = ℝ`
the hypothesis on `z` never holds; real matrices are covered by viewing them as complex matrices. -/
theorem norm_iteratedFDeriv_two_trace_inv_add_sub_smul_one_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Matrix n n 𝕜} {Λ : E →L[ℝ] Matrix n n 𝕜}
    {x : E} (hx : (A + Λ x).IsHermitian) {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ (A + Λ y - z • 1)⁻¹.trace) x‖ ≤
      2 * Fintype.card n * ‖Λ‖ ^ 2 * |RCLike.im z|⁻¹ ^ 3 := by
  let L := (traceLinearMap n ℝ 𝕜).toContinuousLinearMap
  have hL : ‖L‖ ≤ Fintype.card n :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M ↦ by
      simpa [L] using norm_trace_le_card_mul_l2_opNorm M
  have heq : (fun y ↦ (A + Λ y - z • 1)⁻¹.trace) =
      L ∘ fun y ↦ Ring.inverse ((A - z • 1) + Λ y) := by
    ext y
    simp [L, nonsing_inv_eq_ringInverse, add_sub_right_comm]
  have hu : IsUnit ((A - z • 1) + Λ x) := by
    simpa only [add_sub_right_comm] using hx.isUnit_sub_smul_one_of_im_ne_zero hz
  have hR : ‖Ring.inverse ((A - z • 1) + Λ x)‖ ≤ |RCLike.im z|⁻¹ := by
    simpa [nonsing_inv_eq_ringInverse, add_sub_right_comm] using
      hx.l2_opNorm_inv_sub_smul_one_le hz
  have hd : ContDiffAt ℝ 2 (fun y ↦ Ring.inverse ((A - z • 1) + Λ y)) x :=
    (contDiffAt_const.add Λ.contDiff.contDiffAt).inverse hu
  rw [heq]
  calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 (fun y ↦ Ring.inverse ((A - z • 1) + Λ y)) x‖ :=
        L.norm_iteratedFDeriv_comp_left hd le_rfl
    _ ≤ Fintype.card n * (2 * ‖Λ‖ ^ 2 * |RCLike.im z|⁻¹ ^ 3) := by
        gcongr
        exact (TauCeti.norm_iteratedFDeriv_two_ringInverse_add_le _ Λ hu).trans (by gcongr)
    _ = _ := by ring

end IsHermitian

/-- **Smoothness of resolvent traces along affine families.** If `A + Λ y - z • 1` is invertible
for every `y`, for instance when every `A + Λ y` is Hermitian and `z` is nonreal, then
`y ↦ tr((A + Λ y - z • 1)⁻¹)` is smooth. With
`IsHermitian.norm_iteratedFDeriv_two_trace_inv_add_sub_smul_one_le` this gives the `C²`
hypotheses of Gaussian interpolation. -/
theorem contDiff_trace_inv_add_sub_smul_one {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Matrix n n 𝕜} {Λ : E →L[ℝ] Matrix n n 𝕜} {z : 𝕜}
    (h : ∀ x, IsUnit (A + Λ x - z • 1)) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun y ↦ (A + Λ y - z • 1)⁻¹.trace) := by
  let L := (traceLinearMap n ℝ 𝕜).toContinuousLinearMap
  have heq : (fun y ↦ (A + Λ y - z • 1)⁻¹.trace) =
      L ∘ fun y ↦ Ring.inverse ((A - z • 1) + Λ y) := by
    ext y
    simp [L, nonsing_inv_eq_ringInverse, add_sub_right_comm]
  rw [heq, contDiff_iff_contDiffAt]
  intro x
  have hu : IsUnit ((A - z • 1) + Λ x) := by simpa only [add_sub_right_comm] using h x
  exact L.contDiff.contDiffAt.comp x ((contDiffAt_const.add Λ.contDiff.contDiffAt).inverse hu)

end Matrix
