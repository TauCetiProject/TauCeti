/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Derivatives
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Smoothing for equations with a compact positive inverse

A continuous pivot-space curve solving `T x' + x = 0` at positive times, for a symmetric
positive semidefinite compact operator `T`, has positive-time derivatives bounded by
`n! t⁻ⁿ ‖x(0)‖`. The evolution acts on the coefficients in a Hilbert eigenbasis by the
multiplication semigroup with multiplier `1 / μ`, where `μ` is the eigenvalue of `T`.
The initial datum of such a curve has zero coefficients in the kernel of `T`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Lemma 3.2, the spectral smoothing estimate for the homogeneous heat equation.
-/

public section

open Filter Module.End Set TauCeti TauCeti.Semigroups
open scoped InnerProductSpace NNReal Topology

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} {x : ℝ → H}

private theorem repr_apply_deriv_add_eq_zero {ι : Type*} (b : HilbertBasis ι ℝ H)
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {μ : ι → ℝ}
    (hb : ∀ i, T (b i) = μ i • b i)
    (hx : ∀ s > 0, DifferentiableAt ℝ x s)
    (he : ∀ s > 0, T (deriv x s) + x s = 0) (i : ι) :
    ∀ s > 0, μ i * deriv (fun r ↦ b.repr (x r) i) s + b.repr (x s) i = 0 := by
  intro s hs
  have hd := ((innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt s (hx s hs).hasDerivAt).deriv
  simp only [Function.comp_def, innerSL_apply_apply] at hd
  simp only [HilbertBasis.repr_apply_apply, hd]
  have h := congrArg (fun z ↦ ⟪b i, z⟫_ℝ) (he s hs)
  rw [inner_add_right, inner_zero_right,
    ← (by simpa only [ContinuousLinearMap.coe_coe] using hT (b i) (deriv x s) :
      ⟪T (b i), deriv x s⟫_ℝ = ⟪b i, T (deriv x s)⟫_ℝ)] at h
  simpa only [hb, real_inner_smul_left] using h

/-- The coefficients of a continuous curve on nonnegative times satisfying `T x' + x = 0`
at positive times evolve by the ℓ² multiplication semigroup in a Hilbert eigenbasis of a
symmetric positive semidefinite compact `T`. -/
theorem exists_hilbertBasis_eq_multiplication_of_apply_deriv_add_eq_zero [CompleteSpace H]
    (hTc : IsCompactOperator T) (hT : T.IsPositive) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ s > 0, DifferentiableAt ℝ x s) (he : ∀ s > 0, T (deriv x s) + x s = 0) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (m : s → ℝ≥0),
      (∀ i, T (b i) = ((m i : ℝ)⁻¹) • b i) ∧
      ∀ t > 0, b.repr (x t) = (ContractionSemigroup.ofLpMultiplication
        (p := 2) (by norm_num) m).toStronglyContinuousSemigroup.realOperator t (b.repr (x 0)) := by
  obtain ⟨s, b, μ, hb, hev⟩ := T.exists_hilbertBasis_forall_hasEigenvector hTc hT.isSymmetric
  have hTμ (i : s) : T (b i) = μ i • b i := by
    have hi := mem_eigenspace_iff.mp (hev i).1
    simpa only [hb, ContinuousLinearMap.coe_coe] using hi
  have hμ (i : s) : 0 ≤ μ i := by
    simpa only [hTμ, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1,
      one_pow, mul_one] using hT.inner_nonneg_left (b i)
  let m : s → ℝ≥0 := fun i ↦ NNReal.mk (μ i)⁻¹ (inv_nonneg.mpr (hμ i))
  refine ⟨s, b, m, fun i ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [m, NNReal.coe_mk, inv_inv] using hTμ i
  · ext i
    rw [ContractionSemigroup.ofLpMultiplication_realOperator_apply (by norm_num) m ht.le]
    have hd (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ (fun a ↦ b.repr (x a) i) r := by
      simpa only [HilbertBasis.repr_apply_apply, Function.comp_def, innerSL_apply_apply] using
        ((innerSL ℝ (b i)).differentiableAt.comp r (hx r hr))
    have hco : ContinuousOn (fun a ↦ b.repr (x a) i) (Ici 0) := by
      simpa only [HilbertBasis.repr_apply_apply, Function.comp_def, innerSL_apply_apply] using
        (innerSL ℝ (b i)).continuous.comp_continuousOn hc
    simpa only [m, NNReal.coe_mk] using eq_exp_mul_of_mul_deriv_add_eq_zero hco hd ht
      (repr_apply_deriv_add_eq_zero b hT.isSymmetric hTμ hx he i)

/-- Positive-time smoothing for a continuous curve on nonnegative times solving
`T x' + x = 0` with symmetric positive semidefinite compact `T`. At every positive time
the `n`th derivative is differentiable and has norm at most `n! / t^n` times
the norm at time zero. -/
theorem differentiableAt_iteratedDeriv_and_norm_le_of_apply_deriv_add_eq_zero [CompleteSpace H]
    (hTc : IsCompactOperator T) (hT : T.IsPositive) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ s > 0, DifferentiableAt ℝ x s) (he : ∀ s > 0, T (deriv x s) + x s = 0)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (iteratedDeriv n x) t ∧
      ‖iteratedDeriv n x t‖ ≤ n.factorial / t ^ n * ‖x 0‖ := by
  obtain ⟨s, b, m, -, h⟩ := exists_hilbertBasis_eq_multiplication_of_apply_deriv_add_eq_zero
    hTc hT hc hx he
  have hp : (2 : ENNReal) ≠ ⊤ := by norm_num
  let M := (ContractionSemigroup.ofLpMultiplication hp m).toStronglyContinuousSemigroup
  let f := fun r ↦ M.realOperator r (b.repr (x 0))
  let L := b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hderiv {k : ℕ} {r : ℝ} (hr : 0 < r) :
      HasDerivAt (L ∘ iteratedDeriv k f) (L (iteratedDeriv (k + 1) f r)) r := by
    obtain ⟨z, hz, -⟩ := ContractionSemigroup.exists_hasDerivAt_ofLpMultiplication_iteratedDeriv
      hp m (b.repr (x 0)) k hr
    rw [iteratedDeriv_succ, hz.deriv]
    exact L.hasFDerivAt.comp_hasDerivAt r hz
  have htransfer (k : ℕ) : EqOn (iteratedDeriv k x) (L ∘ iteratedDeriv k f) (Ioi 0) := by
    induction k with
    | zero =>
      intro r hr
      simp only [iteratedDeriv_zero, Function.comp_apply, L, f, M,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      rw [← h r hr, LinearIsometryEquiv.symm_apply_apply]
    | succ k ih =>
      intro r hr
      have heq := ih.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr)
      rw [iteratedDeriv_succ, heq.deriv_eq, (hderiv hr).deriv, Function.comp_apply]
  have hc' := (hderiv ht).congr_of_eventuallyEq
    ((htransfer n).eventuallyEq_of_mem (Ioi_mem_nhds ht))
  refine ⟨hc'.differentiableAt, ?_⟩
  rw [htransfer n ht, Function.comp_apply]
  simpa only [L, f, M, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map] using
    ContractionSemigroup.norm_ofLpMultiplication_iteratedDeriv_le hp m (b.repr (x 0)) n ht

/-- A continuous solution of `T x' + x = 0` for a symmetric positive semidefinite compact
operator `T` is bounded in norm at nonnegative times by its initial norm. -/
theorem norm_le_of_apply_deriv_add_eq_zero [CompleteSpace H]
    (hTc : IsCompactOperator T) (hT : T.IsPositive) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ s > 0, DifferentiableAt ℝ x s) (he : ∀ s > 0, T (deriv x s) + x s = 0)
    {t : ℝ} (ht : 0 ≤ t) : ‖x t‖ ≤ ‖x 0‖ := by
  rcases ht.eq_or_lt with rfl | ht
  · exact le_rfl
  · simpa using
      (differentiableAt_iteratedDeriv_and_norm_le_of_apply_deriv_add_eq_zero
        hTc hT hc hx he 0 ht).2

end ContinuousLinearMap
