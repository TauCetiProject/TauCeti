/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive

import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.Trace
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Determinant and trace of a positive operator

For a positive operator `A` on an inner product space of finite dimension `n` over `ℝ` or `ℂ`, the
determinant and the trace satisfy `n * (det A) ^ (1 / n) ≤ tr A`, with equality only for multiples
of the identity. This file reads the equality case for operators of determinant one.

A positive operator whose determinant is bounded below and whose trace is bounded above is
uniformly elliptic: its smallest eigenvalue is at least `det A / (tr A) ^ (n - 1)`, because the
other `n - 1` eigenvalues are at most the trace. This file states that bound for the quadratic form
of `A`, and transports it through a linear change of variables `L`: if the operator
`(L⁻¹)† A L⁻¹`, which is `A` read in the coordinates `L`, has a large determinant and a small
trace, then `‖A‖` is at least a multiple of `‖L‖²`.

## Main declarations

* `LinearMap.IsPositive.eq_one_of_re_det_eq_one_of_re_trace_le_finrank`: a positive operator of
  determinant one and trace at most `n` is the identity.
* `LinearMap.IsPositive.det_le_trace_div_finrank_pow`: `det A ≤ (tr A / n) ^ n` for a positive
  operator `A` on a real space of dimension `n`.
* `LinearMap.IsPositive.finrank_le_trace_of_det_eq_one`: a positive operator of determinant one on
  a real space of dimension `n` has trace at least `n`.
* `ContinuousLinearMap.IsPositive.det_nonneg`: a positive continuous linear operator on a
  finite-dimensional space has nonnegative determinant.
* `LinearMap.IsPositive.re_det_mul_norm_sq_le`: `det A * ‖x‖² ≤ ⟪A x, x⟫ * (tr A) ^ (n - 1)`.
* `ContinuousLinearMap.IsPositive.det_mul_norm_sq_le_of_continuousLinearEquiv`:
  `det A * ‖L‖² ≤ (det L)² * (‖A‖ * (∑ i, ⟪A (L⁻¹ eᵢ), L⁻¹ eᵢ⟫) ^ (n - 1))`, `e` orthonormal.
* `ContinuousLinearMap.IsPositive.mul_norm_sq_le_of_sum_inner_le`: the resulting lower bound for
  `‖A‖` by a multiple of `‖L‖²`, from bounds on `det A`, on `det L` and on the trace in the
  coordinates `L`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, §7.8.
-/

public section

open Module RCLike
open scoped InnerProductSpace

open scoped ComplexOrder in
/-- A positive continuous linear operator on a finite-dimensional inner product space has
nonnegative determinant. -/
theorem ContinuousLinearMap.IsPositive.det_nonneg {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {A : E →L[𝕜] E} (hA : A.IsPositive) : 0 ≤ A.det := by
  rw [ContinuousLinearMap.det]
  exact hA.toLinearMap.det_nonneg

/-- **The quadratic form of a positive operator is bounded below by its determinant and trace.** On
an inner product space of finite dimension `n` over `ℝ` or `ℂ`, a positive operator `A` satisfies
`re (det A) * ‖x‖² ≤ re ⟪A x, x⟫ * (re (tr A)) ^ (n - 1)` for every `x`. -/
theorem LinearMap.IsPositive.re_det_mul_norm_sq_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {A : E →ₗ[𝕜] E} (hA : A.IsPositive) (x : E) :
    re A.det * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫_𝕜 * re (LinearMap.trace 𝕜 E A) ^ (finrank 𝕜 E - 1) := by
  rcases Nat.eq_zero_or_pos (finrank 𝕜 E) with h0 | h0
  · have := finrank_zero_iff.1 h0
    simp [Subsingleton.elim x 0]
  let ev := hA.isSymmetric.eigenvalues rfl
  have hev (i) : 0 ≤ ev i := hA.nonneg_eigenvalues rfl i
  have hsum : re (LinearMap.trace 𝕜 E A) = ∑ i, ev i :=
    hA.isSymmetric.re_trace_eq_sum_eigenvalues rfl
  have hdet : re A.det = ∏ i, ev i := by
    rw [hA.isSymmetric.det_eq_prod_eigenvalues rfl, ← ofReal_prod, ofReal_re]
  let k : Fin (finrank 𝕜 E) := ⟨finrank 𝕜 E - 1, by omega⟩
  -- The eigenvalues other than the smallest are at most the trace.
  have hothers : ∏ i ∈ Finset.univ.erase k, ev i ≤
      re (LinearMap.trace 𝕜 E A) ^ (finrank 𝕜 E - 1) := by
    refine (Finset.prod_le_prod₀ (fun i _ => hev i) fun i _ => ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin])
    exact hsum ▸ Finset.single_le_sum (fun j _ => hev j) (Finset.mem_univ i)
  have hsmall : ev k * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫_𝕜 :=
    hA.isSymmetric.eigenvalues_last_mul_norm_sq_le_re_inner_apply_self rfl h0 x
  calc re A.det * ‖x‖ ^ 2 = ev k * ‖x‖ ^ 2 * ∏ i ∈ Finset.univ.erase k, ev i := by
        rw [hdet, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        ring
    _ ≤ re ⟪A x, x⟫_𝕜 * re (LinearMap.trace 𝕜 E A) ^ (finrank 𝕜 E - 1) :=
        mul_le_mul hsmall hothers (Finset.prod_nonneg fun i _ => hev i) (hA.re_inner_nonneg_left x)

/-- **The norm of a positive operator from its determinant and trace in other coordinates.** Let
`A` be a positive operator on a real inner product space of finite dimension `n`, let `L` be an
invertible linear map and `b` an orthonormal basis. The operator `(L⁻¹)† A L⁻¹` has determinant
`det A / (det L)²` and trace `∑ i, ⟪A (L⁻¹ bᵢ), L⁻¹ bᵢ⟫`, and
`det A * ‖L‖² ≤ (det L)² * (‖A‖ * (∑ i, ⟪A (L⁻¹ bᵢ), L⁻¹ bᵢ⟫) ^ (n - 1))`. -/
theorem ContinuousLinearMap.IsPositive.det_mul_norm_sq_le_of_continuousLinearEquiv {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {A : E →L[ℝ] E} (hA : A.IsPositive) (L : E ≃L[ℝ] E) (b : OrthonormalBasis ι ℝ E) :
    A.det * ‖(L : E →L[ℝ] E)‖ ^ 2 ≤ (L : E →L[ℝ] E).det ^ 2 *
      (‖A‖ * (∑ i, ⟪A (L.symm (b i)), L.symm (b i)⟫_ℝ) ^ (finrank ℝ E - 1)) := by
  set M : E →ₗ[ℝ] E := ((L.symm : E →L[ℝ] E) : E →ₗ[ℝ] E)
  set S := ∑ i, ⟪A (L.symm (b i)), L.symm (b i)⟫_ℝ
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hA.inner_nonneg_left _
  set B : E →ₗ[ℝ] E := M.adjoint ∘ₗ (A : E →ₗ[ℝ] E) ∘ₗ M
  have hB : B.IsPositive := hA.toLinearMap.adjoint_conj M
  have hBinner (y : E) : ⟪B y, y⟫_ℝ = ⟪A (L.symm y), L.symm y⟫_ℝ := by
    simp [B, M, LinearMap.adjoint_inner_left]
  have hBtrace : LinearMap.trace ℝ E B = S := by
    rw [LinearMap.trace_eq_sum_inner B b]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, hBinner]
  have hLdet : (L : E →L[ℝ] E).det * LinearMap.det M = 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_comp]
    convert LinearMap.det_id (A := ℝ) (M := E)
    ext y
    simp [M]
  have hBdet : (L : E →L[ℝ] E).det ^ 2 * LinearMap.det B = A.det := by
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_adjoint, star_trivial]
    calc _ = ((L : E →L[ℝ] E).det * LinearMap.det M) ^ 2 * LinearMap.det (A : E →ₗ[ℝ] E) := by ring
      _ = A.det := by rw [hLdet]; simp [ContinuousLinearMap.det]
  set R := (L : E →L[ℝ] E).det ^ 2 * (‖A‖ * S ^ (finrank ℝ E - 1))
  have hR : 0 ≤ R := by positivity
  have hAdet : 0 ≤ A.det := hA.det_nonneg
  have hpoint (x : E) : A.det * ‖L x‖ ^ 2 ≤ R * ‖x‖ ^ 2 := by
    have h := hB.re_det_mul_norm_sq_le (L x)
    simp only [re_to_real, hBinner, hBtrace, L.symm_apply_apply] at h
    have hAx : ⟪A x, x⟫_ℝ ≤ ‖A‖ * ‖x‖ ^ 2 :=
      (real_inner_le_norm _ _).trans (by nlinarith [A.le_opNorm x, norm_nonneg x])
    calc A.det * ‖L x‖ ^ 2
        = (L : E →L[ℝ] E).det ^ 2 * (LinearMap.det B * ‖L x‖ ^ 2) := by rw [← hBdet]; ring
      _ ≤ (L : E →L[ℝ] E).det ^ 2 * (‖A‖ * ‖x‖ ^ 2 * S ^ (finrank ℝ E - 1)) := by
          gcongr ?_ * ?_
          exact h.trans (by gcongr)
      _ = R * ‖x‖ ^ 2 := by ring
  rcases hAdet.eq_or_lt with h0 | h0
  · rwa [← h0, zero_mul]
  refine (le_div_iff₀' h0).1 ((Real.le_sqrt (norm_nonneg _) (by positivity)).1 ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' h0]
  exact hpoint x

/-- **A positive operator with large determinant and small trace in other coordinates is large.**
Let `A` be a positive operator on a real inner product space of finite dimension `n` with
`lam ≤ det A`, where `0 < lam`, let `L` be an invertible linear map and `b` an orthonormal basis. If
`(det L)² * H ^ n ≤ Q * lam` with `0 < H`, and the trace `∑ i, ⟪A (L⁻¹ bᵢ), L⁻¹ bᵢ⟫` of `A` in the
coordinates `L` is at most `Z * H`, then `H * ‖L‖² ≤ Q * Z ^ (n - 1) * ‖A‖`. -/
theorem ContinuousLinearMap.IsPositive.mul_norm_sq_le_of_sum_inner_le {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {A : E →L[ℝ] E} (hA : A.IsPositive) (L : E ≃L[ℝ] E) (b : OrthonormalBasis ι ℝ E)
    {lam Q H Z : ℝ} (hlam : 0 < lam) (hH : 0 < H) (hdet : lam ≤ A.det)
    (hL : (L : E →L[ℝ] E).det ^ 2 * H ^ finrank ℝ E ≤ Q * lam)
    (hsum : ∑ i, ⟪A (L.symm (b i)), L.symm (b i)⟫_ℝ ≤ Z * H) :
    H * ‖(L : E →L[ℝ] E)‖ ^ 2 ≤ Q * Z ^ (finrank ℝ E - 1) * ‖A‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 (B : E →L[ℝ] E) : ‖B‖ = 0 := by rw [Subsingleton.elim B 0, norm_zero]
    simp [h0]
  set n := finrank ℝ E
  have hHn : H ^ n = H * H ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel finrank_pos]
  set N := ‖(L : E →L[ℝ] E)‖
  have hsum0 : 0 ≤ ∑ i, ⟪A (L.symm (b i)), L.symm (b i)⟫_ℝ :=
    Finset.sum_nonneg fun i _ => hA.inner_nonneg_left _
  have hP : 0 ≤ ‖A‖ * (Z * H) ^ (n - 1) :=
    mul_nonneg (norm_nonneg _) (pow_nonneg (hsum0.trans hsum) _)
  refine le_of_mul_le_mul_left (a := lam * H ^ (n - 1)) ?_ (by positivity)
  calc lam * H ^ (n - 1) * (H * N ^ 2) = lam * N ^ 2 * H ^ n := by rw [hHn]; ring
    _ ≤ A.det * N ^ 2 * H ^ n := by gcongr
    _ ≤ (L : E →L[ℝ] E).det ^ 2 * (‖A‖ * (Z * H) ^ (n - 1)) * H ^ n := by
        gcongr ?_ * H ^ n
        exact (hA.det_mul_norm_sq_le_of_continuousLinearEquiv L b).trans (by gcongr)
    _ = (L : E →L[ℝ] E).det ^ 2 * H ^ n * (‖A‖ * (Z * H) ^ (n - 1)) := by ring
    _ ≤ Q * lam * (‖A‖ * (Z * H) ^ (n - 1)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

open scoped ComplexOrder

/-- A positive operator on an `n`-dimensional inner product space whose determinant has real part
one and whose trace has real part at most `n` is the identity. -/
theorem LinearMap.IsPositive.eq_one_of_re_det_eq_one_of_re_trace_le_finrank {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {A : E →ₗ[𝕜] E} (hA : A.IsPositive) (hdet : re A.det = 1)
    (htr : re (LinearMap.trace 𝕜 E A) ≤ finrank 𝕜 E) : A = 1 := by
  let b := stdOrthonormalBasis 𝕜 E
  let N := LinearMap.toMatrix b.toBasis b.toBasis A
  have hpos : N.PosSemidef := (LinearMap.posSemidef_toMatrix_iff b).2 hA
  have hNdet : N.det = A.det := LinearMap.det_toMatrix b.toBasis A
  have hNtr : N.trace = LinearMap.trace 𝕜 E A :=
    (LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis A).symm
  have hN : N = 1 := hpos.eq_one_of_re_det_eq_one_of_re_trace_le_card (by rw [hNdet, hdet])
    (by rwa [hNtr, Fintype.card_fin])
  exact (LinearMap.toMatrix b.toBasis b.toBasis).injective
    (hN.trans (LinearMap.toMatrix_one b.toBasis).symm)

/-- **The determinant–trace inequality for a positive operator.** On a real inner product space of
finite dimension `n`, a positive operator `A` satisfies `det A ≤ (tr A / n) ^ n`: the geometric mean
of the eigenvalues is at most their arithmetic mean. For `n = 0` both sides are `1`. -/
theorem LinearMap.IsPositive.det_le_trace_div_finrank_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} (hA : A.IsPositive) :
    A.det ≤ (LinearMap.trace ℝ E A / finrank ℝ E) ^ finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have h := ((LinearMap.posSemidef_toMatrix_iff b).2 hA).det_le_trace_div_card_pow
  rwa [LinearMap.det_toMatrix, ← LinearMap.trace_eq_matrix_trace, Fintype.card_fin] at h

/-- A positive operator of determinant one on a real inner product space of finite dimension `n` has
trace at least `n`, by the determinant–trace inequality
`LinearMap.IsPositive.det_le_trace_div_finrank_pow`. -/
theorem LinearMap.IsPositive.finrank_le_trace_of_det_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} (hA : A.IsPositive)
    (hdet : A.det = 1) : (finrank ℝ E : ℝ) ≤ LinearMap.trace ℝ E A := by
  rcases (finrank ℝ E).eq_zero_or_pos with hn | hn
  · rw [hn, Nat.cast_zero]
    exact hA.trace_nonneg
  have hn' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  have hamgm : 1 ≤ (LinearMap.trace ℝ E A / finrank ℝ E) ^ finrank ℝ E :=
    hdet ▸ hA.det_le_trace_div_finrank_pow
  exact (one_le_div hn').1
    ((one_le_pow_iff_of_nonneg (div_nonneg hA.trace_nonneg hn'.le) hn.ne').1 hamgm)
