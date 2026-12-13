/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import TauCeti.Analysis.Matrix.Trace.Rank
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Mul

/-!
# Derivative of a matrix resolvent

For a matrix family `A` differentiable at `x`, the Fréchet derivative of the resolvent is
`v ↦ -R * A' v * R`, where `R = (A x - z • 1)⁻¹` and the shifted matrix is invertible at
`x`. For Hermitian `A` and `B`, the resolvent of `A + t • B` at a nonreal shift has
derivative `-R * B * R` along the real parameter `t`.

## Main results

* `HasFDerivAt.matrix_inv_sub_smul_one` gives the Fréchet derivative at an invertible shift.
* `HasFDerivAt.matrix_inv_sub_smul_one_apply` gives the corresponding entrywise derivative.
* `Matrix.IsHermitian.hasDerivAt_inv_add_smul_sub_smul_one` gives the matrix derivative.
* `Matrix.IsHermitian.hasDerivAt_inv_add_smul_sub_smul_one_apply` gives the entrywise derivative.
* `Matrix.IsHermitian.hasDerivAt_inv_add_smul_single_sub_smul_one_apply` specializes to a
  diagonal matrix unit: the derivative of entry `(i,j)` is `-R i k * R k j`.
* `ContDiff.matrix_inv_sub_smul_one` gives smoothness for families at invertible shifts.
* `Matrix.contDiff_trace_inv_add_sub_smul_one`: along an affine family `y ↦ A + Λ y` with
  `A + Λ y - z • 1` invertible for every `y`, the resolvent trace is smooth.
* `Matrix.IsHermitian.iteratedDeriv_inv_add_smul_sub_smul_one` gives the derivative of every
  order: `R⁽ᵏ⁾ = (-1)ᵏ k! R (B R)ᵏ`.
* `Matrix.IsHermitian.norm_iteratedDeriv_inv_add_smul_sub_smul_one_le` bounds it uniformly by
  `k! ‖B‖ᵏ / |Im z|ᵏ⁺¹` in the Euclidean operator norm.
* `Matrix.IsHermitian.norm_iteratedDeriv_succ_normalized_trace_inv_add_smul_sub_smul_one_le`
  gives the rank-sensitive bound for complex normalized resolvent traces.

These uniform bounds supply the derivative hypotheses in Lindeberg replacement of matrix entries.

## References

* T. Tao, *Topics in Random Matrix Theory*, American Mathematical Society (2012), §§2.2, 2.4.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator ContDiff Nat

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- The Fréchet derivative of the resolvent of a matrix family is `v ↦ -R * A' v * R`,
where `R = (A x - z • 1)⁻¹`. The shifted matrix need only be invertible at `x`. -/
theorem HasFDerivAt.matrix_inv_sub_smul_one {𝕜 K n E : Type*} [RCLike K]
    [Fintype n] [DecidableEq n] [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAlgebra 𝕜 (Matrix n n K)] {A : E → Matrix n n K}
    {A' : E →L[𝕜] Matrix n n K} {x : E} {z : K} (hA : HasFDerivAt A A' x)
    (hz : IsUnit (A x - z • 1)) :
    HasFDerivAt (fun y ↦ (A y - z • 1)⁻¹)
      (-(ContinuousLinearMap.mulLeftRight 𝕜 _ (A x - z • 1)⁻¹ (A x - z • 1)⁻¹ ∘L A')) x := by
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using (hA.sub_const (z • 1)).ringInverse hz

/-- The real Fréchet derivative of an entry of a matrix resolvent at an invertible shifted
matrix is the corresponding entry of the matrix derivative. -/
theorem HasFDerivAt.matrix_inv_sub_smul_one_apply {K n E : Type*} [RCLike K]
    [Fintype n] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix n n K} {A' : E →L[ℝ] Matrix n n K} {x : E} {z : K}
    (hA : HasFDerivAt A A' x) (hz : IsUnit (A x - z • 1)) (i j : n) :
    HasFDerivAt (fun y ↦ (A y - z • 1)⁻¹ i j)
      ((Matrix.entryLinearMap ℝ K i j).toContinuousLinearMap ∘L
        (-(ContinuousLinearMap.mulLeftRight ℝ _ (A x - z • 1)⁻¹ (A x - z • 1)⁻¹ ∘L A'))) x := by
  let e := (Matrix.entryLinearMap ℝ K i j).toContinuousLinearMap
  have heq : (fun y ↦ (A y - z • 1)⁻¹ i j) = e ∘ (fun y ↦ (A y - z • 1)⁻¹) := by
    funext y
    simp only [Function.comp_apply, e, LinearMap.coe_toContinuousLinearMap',
      Matrix.entryLinearMap_apply]
  rw [heq]
  exact e.hasFDerivAt.comp x (hA.matrix_inv_sub_smul_one hz)

namespace Matrix

/-- The matrix resolvent is smooth near any matrix where its shifted value is invertible. -/
theorem contDiffAt_inv_sub_smul_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} {z : 𝕜} (h : IsUnit (A - z • 1)) (k : ℕ∞ω) :
    ContDiffAt 𝕜 k (fun M : Matrix n n 𝕜 ↦ (M - z • 1)⁻¹) A := by
  have hd : ContDiffAt 𝕜 k (fun M : Matrix n n 𝕜 ↦ M - z • 1) A := by fun_prop
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using hd.inverse h

end Matrix

/-- The resolvent of a smooth matrix family is smooth if every shifted matrix is invertible.
This applies to Hermitian families at a nonreal parameter. -/
theorem ContDiff.matrix_inv_sub_smul_one {𝕜 K n E : Type*} [RCLike K]
    [Fintype n] [DecidableEq n] [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAlgebra 𝕜 (Matrix n n K)] {k : ℕ∞ω}
    {A : E → Matrix n n K} (hA : ContDiff 𝕜 k A) {z : K}
    (hz : ∀ x, IsUnit (A x - z • 1)) :
    ContDiff 𝕜 k (fun x ↦ (A x - z • 1)⁻¹) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using
    (hA.sub contDiff_const).contDiffAt.inverse (hz x)

namespace Matrix

/-- **Smoothness of resolvent traces along affine families.** If `A + Λ y - z • 1` is invertible
for every `y`, for instance when every `A + Λ y` is Hermitian and `z` is nonreal, then
`y ↦ tr((A + Λ y - z • 1)⁻¹)` is smooth. With
`IsHermitian.norm_iteratedFDeriv_two_trace_inv_add_sub_smul_one_le` this gives the `C²`
hypotheses of Gaussian interpolation. -/
theorem contDiff_trace_inv_add_sub_smul_one {𝕜 n E : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Matrix n n 𝕜}
    {Λ : E →L[ℝ] Matrix n n 𝕜} {z : 𝕜} (h : ∀ x, IsUnit (A + Λ x - z • 1)) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun y ↦ (A + Λ y - z • 1)⁻¹.trace) :=
  (traceLinearMap n ℝ 𝕜).toContinuousLinearMap.contDiff.comp
    ((contDiff_const.add Λ.contDiff).matrix_inv_sub_smul_one h)

/-- Every positive-order derivative of the inverse of an affine matrix pencil has rank at most
that of the perturbation. Invertibility is needed only at the evaluation point. -/
theorem rank_iteratedDeriv_succ_inv_add_smul_le {𝕜₀ 𝕜 n : Type*}
    [NontriviallyNormedField 𝕜₀] [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [NormedAlgebra 𝕜₀ (Matrix n n 𝕜)] {A B : Matrix n n 𝕜} (k : ℕ) {t : 𝕜₀}
    (ht : IsUnit (A + t • B)) :
    (iteratedDeriv (k + 1) (fun s : 𝕜₀ ↦ (A + s • B)⁻¹) t).rank ≤ B.rank := by
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  rw [TauCeti.iteratedDeriv_ringInverse_add_smul A B (k + 1) ht]
  let R := Ring.inverse (A + t • B)
  let c := (-1 : 𝕜₀) ^ (k + 1) * (Nat.factorial (k + 1) : 𝕜₀)
  calc
    _ = (((c • R) * B) * (R * (B * R) ^ k)).rank := by
      congr 1
      simp only [R, c, pow_succ', smul_mul_assoc, mul_assoc]
    _ ≤ ((c • R) * B).rank := rank_mul_le_left _ _
    _ ≤ B.rank := rank_mul_le_right _ _

end Matrix

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
include hA hB

/-- The derivative of the resolvent along a Hermitian perturbation. -/
theorem hasDerivAt_inv_add_smul_sub_smul_one (t : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹)
      (-((A + t • B - z • 1)⁻¹ * B * (A + t • B - z • 1)⁻¹)) t := by
  have h : (A + t • B).IsHermitian := by
    apply hA.add
    exact hB.smul (by simp [IsSelfAdjoint])
  obtain ⟨u, hu⟩ := h.isUnit_sub_smul_one_of_im_ne_zero hz
  have hd : HasDerivAt (fun s : ℝ ↦ A + s • B - z • 1) B t := by
    simpa only [one_smul] using! (((hasDerivAt_id t).smul_const B).const_add A).sub_const
      (z • (1 : Matrix n n ℂ))
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hd hu
  simpa [Matrix.nonsing_inv_eq_ringInverse, hu, ContinuousLinearMap.mulLeftRight_apply] using! hi

/-- The derivative of an individual entry of the resolvent. -/
theorem hasDerivAt_inv_add_smul_sub_smul_one_apply (t : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (i j : n) :
    HasDerivAt (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹ i j)
      (-((A + t • B - z • 1)⁻¹ * B * (A + t • B - z • 1)⁻¹) i j) t := by
  have h := (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hA.hasDerivAt_inv_add_smul_sub_smul_one hB t hz)
  simpa using! h

/-- The resolvent along a Hermitian perturbation is smooth on the whole real line, of every
finite or infinite order, whenever the spectral parameter is nonreal. -/
theorem contDiff_inv_add_smul_sub_smul_one {z : ℂ} (hz : z.im ≠ 0) (k : ℕ∞ω) :
    ContDiff ℝ k (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹) := by
  refine ContDiff.matrix_inv_sub_smul_one (A := fun t : ℝ ↦ A + t • B) (by fun_prop) ?_
  intro t
  have h : (A + t • B).IsHermitian := hA.add (hB.smul (by simp [IsSelfAdjoint]))
  exact h.isUnit_sub_smul_one_of_im_ne_zero hz

/-- All real derivatives of a Hermitian resolvent along a Hermitian perturbation, in their
noncommutative order. No commutation of `A` and `B` is assumed. -/
theorem iteratedDeriv_inv_add_smul_sub_smul_one (k : ℕ) (t : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    iteratedDeriv k (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹) t =
      ((-1 : ℝ) ^ k * (Nat.factorial k : ℝ)) •
        ((A + t • B - z • 1)⁻¹ * (B * (A + t • B - z • 1)⁻¹) ^ k) := by
  have h : (A + t • B).IsHermitian := hA.add (hB.smul (by simp [IsSelfAdjoint]))
  simpa only [sub_add_eq_add_sub, ← Matrix.nonsing_inv_eq_ringInverse] using
    TauCeti.iteratedDeriv_ringInverse_add_smul (A - z • 1) B k
      (by simpa only [sub_add_eq_add_sub] using h.isUnit_sub_smul_one_of_im_ne_zero hz)

/-- Uniform operator-norm bounds for the derivatives of a Hermitian resolvent, including order
zero and empty matrix index types. -/
theorem norm_iteratedDeriv_inv_add_smul_sub_smul_one_le (k : ℕ) (t : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    ‖iteratedDeriv k (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹) t‖ ≤
      (Nat.factorial k : ℝ) * ‖B‖ ^ k * |z.im|⁻¹ ^ (k + 1) := by
  by_cases hn : IsEmpty n
  · let := hn
    rw [Subsingleton.elim (iteratedDeriv k (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹) t) 0,
      norm_zero]
    positivity
  · have : Nonempty n := not_isEmpty_iff.mp hn
    rw [hA.iteratedDeriv_inv_add_smul_sub_smul_one hB k t hz, norm_smul]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast]
    have hH : (A + t • B).IsHermitian := hA.add (hB.smul (by simp [IsSelfAdjoint]))
    have hR : ‖(A + t • B - z • 1)⁻¹‖ ≤ |z.im|⁻¹ :=
      hH.l2_opNorm_inv_sub_smul_one_le hz
    calc
      _ ≤ (Nat.factorial k : ℝ) *
          (‖(A + t • B - z • 1)⁻¹‖ * (‖B‖ * ‖(A + t • B - z • 1)⁻¹‖) ^ k) := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
          ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) _))
          (norm_nonneg _))
      _ ≤ (Nat.factorial k : ℝ) * (|z.im|⁻¹ * (‖B‖ * |z.im|⁻¹) ^ k) := by gcongr
      _ = _ := by rw [mul_pow, pow_succ]; ring

/-- Every positive-order derivative of a resolvent has rank at most that of the perturbation. -/
theorem rank_iteratedDeriv_succ_inv_add_smul_sub_smul_one_le
    (k : ℕ) (t : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (iteratedDeriv (k + 1) (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹) t).rank ≤ B.rank := by
  have h : (A + t • B).IsHermitian := hA.add (hB.smul (by simp [IsSelfAdjoint]))
  have hu : IsUnit ((A - z • 1) + t • B) := by
    rw [sub_add_eq_add_sub]
    exact h.isUnit_sub_smul_one_of_im_ne_zero hz
  simp_rw [← sub_add_eq_add_sub]
  exact Matrix.rank_iteratedDeriv_succ_inv_add_smul_le (𝕜₀ := ℝ) k hu

/-- Positive-order derivatives of complex resolvent traces are bounded by the perturbation
rank times the operator-norm derivative bound. The matrix norm is the Euclidean operator norm. -/
theorem norm_iteratedDeriv_succ_trace_inv_add_smul_sub_smul_one_le
    (k : ℕ) (t : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖iteratedDeriv (k + 1)
      (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹.trace) t‖ ≤
      (B.rank : ℝ) *
        ((Nat.factorial (k + 1) : ℝ) * ‖B‖ ^ (k + 1) * |z.im|⁻¹ ^ (k + 2)) := by
  let L := (traceLinearMap n ℝ ℂ).toContinuousLinearMap
  have hL (M : Matrix n n ℂ) : L M = M.trace := by simp [L]
  have hs := hA.contDiff_inv_add_smul_sub_smul_one hB hz (k + 1)
  have heq : (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹.trace) =
      L ∘ (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹) := by
    ext s
    exact (hL _).symm
  rw [heq, L.iteratedDeriv_comp_left hs.contDiffAt le_rfl, hL]
  let D := iteratedDeriv (k + 1) (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹) t
  have hr : D.rank ≤ B.rank := hA.rank_iteratedDeriv_succ_inv_add_smul_sub_smul_one_le hB k t hz
  calc
    _ ≤ (D.rank : ℝ) * ‖D‖ := norm_trace_le_rank_mul_l2_opNorm D
    _ ≤ (B.rank : ℝ) * ‖D‖ := by gcongr
    _ ≤ _ := by
      gcongr
      exact hA.norm_iteratedDeriv_inv_add_smul_sub_smul_one_le hB (k + 1) t hz

/-- Positive-order derivatives of complex normalized resolvent traces have a bound proportional
to the perturbation rank divided by the dimension. The matrix norm is the Euclidean operator
norm, and empty index types are allowed. -/
theorem norm_iteratedDeriv_succ_normalized_trace_inv_add_smul_sub_smul_one_le
    (k : ℕ) (t : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖iteratedDeriv (k + 1)
      (fun s : ℝ ↦ (Fintype.card n : ℂ)⁻¹ * (A + s • B - z • 1)⁻¹.trace) t‖ ≤
      (B.rank : ℝ) / Fintype.card n *
        ((Nat.factorial (k + 1) : ℝ) * ‖B‖ ^ (k + 1) * |z.im|⁻¹ ^ (k + 2)) := by
  rw [iteratedDeriv_const_mul_field, norm_mul, norm_inv, RCLike.norm_natCast]
  calc
    _ ≤ (Fintype.card n : ℝ)⁻¹ * ((B.rank : ℝ) *
        ((Nat.factorial (k + 1) : ℝ) * ‖B‖ ^ (k + 1) * |z.im|⁻¹ ^ (k + 2))) := by
      gcongr
      exact hA.norm_iteratedDeriv_succ_trace_inv_add_smul_sub_smul_one_le hB k t hz
    _ = _ := by rw [div_eq_mul_inv]; ring

end Matrix.IsHermitian

namespace Matrix

/-- Perturbing one diagonal entry gives the negative product of the corresponding column and row
of the resolvent. -/
theorem IsHermitian.hasDerivAt_inv_add_smul_single_sub_smul_one_apply
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (t : ℝ) {z : ℂ} (hz : z.im ≠ 0) (i j k : n) :
    HasDerivAt (fun s : ℝ ↦ (A + s • single k k (1 : ℂ) - z • 1)⁻¹ i j)
      (-((A + t • single k k (1 : ℂ) - z • 1)⁻¹ i k *
        (A + t • single k k (1 : ℂ) - z • 1)⁻¹ k j)) t := by
  have hB : (single k k (1 : ℂ)).IsHermitian := by
    simp [IsHermitian, conjTranspose_single]
  have h := hA.hasDerivAt_inv_add_smul_sub_smul_one_apply hB t hz i j
  have hm (R : Matrix n n ℂ) : (R * single k k (1 : ℂ) * R) i j = R i k * R k j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      rw [mul_single_apply_of_ne _ k k i b hbk]
      simp
    · simp
  simpa only [hm, neg_apply] using h

end Matrix
