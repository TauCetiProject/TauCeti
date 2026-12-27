/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.CauchyProblem.InverseEvolution
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Derivatives
public import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Eigenspace
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Smoothing for equations with a compact positive inverse

A continuous pivot-space curve solving `T x' + x = 0` at positive times, for a symmetric
positive semidefinite compact operator `T`, has positive-time derivatives bounded by
`n! t⁻ⁿ ‖x(0)‖`. If `x(0) = T g`, the derivative of order `n + 1` is bounded by `n! t⁻ⁿ ‖g‖`.
The compact spectral theorem supplies a Hilbert eigenbasis of `T`, in which
the evolution acts on the coefficients by the multiplication semigroup with multiplier `1 / μ`,
where `μ` is the eigenvalue of `T` (`HilbertBasis.repr_eq_ofLpMultiplication`).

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

/-- The coefficients of a continuous curve on nonnegative times satisfying `T x' + x = 0`
at positive times evolve by the ℓ² multiplication semigroup in a Hilbert eigenbasis of a
symmetric positive semidefinite compact `T`. For a prescribed eigenbasis, use
`HilbertBasis.repr_eq_ofLpMultiplication`. -/
theorem exists_hilbertBasis_repr_eq_ofLpMultiplication [CompleteSpace H]
    (hTc : IsCompactOperator T) (hT : T.IsPositive) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ s > 0, DifferentiableAt ℝ x s) (he : ∀ s > 0, T (deriv x s) + x s = 0) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (m : s → ℝ≥0),
      (∀ i, T (b i) = ((m i : ℝ)⁻¹) • b i) ∧
      ∀ t > 0, b.repr (x t) = (ContractionSemigroup.ofLpMultiplication
        (p := 2) (by norm_num) m).toStronglyContinuousSemigroup.realOperator t (b.repr (x 0)) := by
  obtain ⟨s, b, μ, hb, hev⟩ := T.exists_hilbertBasis_forall_hasEigenvector hTc hT.isSymmetric
  have hμ (i : s) : 0 ≤ μ i :=
    eigenvalue_nonneg_of_nonneg (hasEigenvalue_of_hasEigenvector (hev i)) hT.re_inner_nonneg_right
  let m : s → ℝ≥0 := fun i ↦ NNReal.mk (μ i)⁻¹ (inv_nonneg.mpr (hμ i))
  have hTm (i : s) : T (b i) = ((m i : ℝ)⁻¹) • b i := by
    have hi := mem_eigenspace_iff.mp (hev i).1
    simpa only [m, NNReal.coe_mk, inv_inv, hb, ContinuousLinearMap.coe_coe] using hi
  exact ⟨s, b, m, hTm, fun t ht ↦ b.repr_eq_ofLpMultiplication m hTm hc hx he ht⟩

/-- In a Hilbert eigenbasis of a symmetric positive semidefinite compact `T`, the coefficients of
every positive-time derivative of a solution of `T x' + x = 0` are those of the same derivative of
the ℓ² multiplication semigroup orbit. -/
private theorem exists_hilbertBasis_repr_iteratedDeriv_eq [CompleteSpace H]
    (hTc : IsCompactOperator T) (hT : T.IsPositive) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ s > 0, DifferentiableAt ℝ x s) (he : ∀ s > 0, T (deriv x s) + x s = 0) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (m : s → ℝ≥0),
      (∀ i, T (b i) = ((m i : ℝ)⁻¹) • b i) ∧
      ∀ (n : ℕ), ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv n x) t ∧
        b.repr (iteratedDeriv n x t) = iteratedDeriv n (fun r ↦
          (ContractionSemigroup.ofLpMultiplication (p := 2) (by norm_num)
            m).toStronglyContinuousSemigroup.realOperator r (b.repr (x 0))) t := by
  obtain ⟨s, b, m, hb, h⟩ := exists_hilbertBasis_repr_eq_ofLpMultiplication hTc hT hc hx he
  refine ⟨s, b, m, hb, fun n t ht ↦ ?_⟩
  have hp : (2 : ENNReal) ≠ ⊤ := by norm_num
  let M := (ContractionSemigroup.ofLpMultiplication hp m).toStronglyContinuousSemigroup
  let f := fun r ↦ M.realOperator r (b.repr (x 0))
  let L := b.repr.symm.toContinuousLinearEquiv
  have horbit : EqOn x (L ∘ f) (Ioi 0) := by
    intro r hr
    simp only [Function.comp_apply, L, f, M, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [← h r hr, LinearIsometryEquiv.symm_apply_apply]
  have htransfer : EqOn (iteratedDeriv n x) (L ∘ iteratedDeriv n f) (Ioi 0) := by
    intro r hr
    rw [horbit.iteratedDeriv_of_isOpen isOpen_Ioi n hr]
    simp only [Function.comp_apply, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, ContinuousLinearEquiv.coe_coe]
  obtain ⟨z, hz, -⟩ := ContractionSemigroup.exists_hasDerivAt_ofLpMultiplication_iteratedDeriv
    hp m (b.repr (x 0)) n ht
  refine ⟨((L.hasFDerivAt.comp_hasDerivAt t hz).congr_of_eventuallyEq
    (htransfer.eventuallyEq_of_mem (Ioi_mem_nhds ht))).differentiableAt, ?_⟩
  rw [htransfer ht, Function.comp_apply]
  exact b.repr.apply_symm_apply _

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
  obtain ⟨s, b, m, -, h⟩ := exists_hilbertBasis_repr_iteratedDeriv_eq hTc hT hc hx he
  refine ⟨(h n t ht).1, ?_⟩
  rw [← b.repr.norm_map, (h n t ht).2, ← b.repr.norm_map (x 0)]
  exact ContractionSemigroup.norm_ofLpMultiplication_iteratedDeriv_le _ m _ n ht

/-- **Smoothing from data in the range of the inverse.** If the initial value of a continuous curve
solving `T x' + x = 0` at positive times is `T g`, for a symmetric positive semidefinite compact
`T`, then the derivatives of the curve gain one order: the derivative of order `n + 1` at `t > 0`
has norm at most `n! / t^n * ‖g‖`. In particular `‖x'(t)‖ ≤ ‖g‖`. -/
theorem norm_iteratedDeriv_succ_le_of_apply_deriv_add_eq_zero [CompleteSpace H]
    (hTc : IsCompactOperator T) (hT : T.IsPositive) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ s > 0, DifferentiableAt ℝ x s) (he : ∀ s > 0, T (deriv x s) + x s = 0)
    {g : H} (hg : x 0 = T g) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖iteratedDeriv (n + 1) x t‖ ≤ n.factorial / t ^ n * ‖g‖ := by
  obtain ⟨s, b, m, hb, h⟩ := exists_hilbertBasis_repr_iteratedDeriv_eq hTc hT hc hx he
  have hp : (2 : ENNReal) ≠ ⊤ := by norm_num
  rw [← b.repr.norm_map, (h (n + 1) t ht).2, ← b.repr.norm_map g]
  refine le_trans (lp.norm_mono (by norm_num) fun i ↦ ?_)
    (ContractionSemigroup.norm_ofLpMultiplication_iteratedDeriv_le hp m (b.repr g) n ht)
  have hgi : b.repr (x 0) i = (m i : ℝ)⁻¹ * b.repr g i := by
    rw [hg, b.repr_apply_apply, b.repr_apply_apply, b.inner_apply_of_apply_eq_smul hb]
  rw [ContractionSemigroup.ofLpMultiplication_iteratedDeriv_apply hp m _ _ ht,
    ContractionSemigroup.ofLpMultiplication_iteratedDeriv_apply hp m _ _ ht, hgi]
  calc
    _ = ‖(m i : ℝ) * (m i : ℝ)⁻¹‖ *
        ‖(-(m i : ℝ)) ^ n * Real.exp (-(t * m i)) * b.repr g i‖ := by
      rw [← norm_mul, ← norm_neg]
      congr 1
      ring
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_inv_le_one)

end ContinuousLinearMap
