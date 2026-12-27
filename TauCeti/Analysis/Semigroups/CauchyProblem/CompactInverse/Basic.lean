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
`n! t⁻ⁿ ‖x(0)‖`. The compact spectral theorem supplies a Hilbert eigenbasis of `T`, in which
the evolution acts on the coefficients by the multiplication semigroup with multiplier `1 / μ`,
where `μ` is the eigenvalue of `T` (`HilbertBasis.repr_eq_ofLpMultiplication`).

Such a curve exists from every initial value orthogonal to the kernel of `T`
(`ContinuousLinearMap.exists_continuousOn_apply_deriv_add_eq_zero`), in particular from every
initial value when `T` is injective.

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

/-- A symmetric positive semidefinite compact operator has a Hilbert eigenbasis with eigenvalues
written as the inverses of nonnegative rates, the rate zero standing for the kernel. -/
private theorem exists_hilbertBasis_apply_eq_inv_smul [CompleteSpace H]
    (hTc : IsCompactOperator T) (hT : T.IsPositive) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (m : s → ℝ≥0), ∀ i, T (b i) = ((m i : ℝ)⁻¹) • b i := by
  obtain ⟨s, b, μ, hb, hev⟩ := T.exists_hilbertBasis_forall_hasEigenvector hTc hT.isSymmetric
  have hμ (i : s) : 0 ≤ μ i :=
    eigenvalue_nonneg_of_nonneg (hasEigenvalue_of_hasEigenvector (hev i)) hT.re_inner_nonneg_right
  refine ⟨s, b, fun i ↦ NNReal.mk (μ i)⁻¹ (inv_nonneg.mpr (hμ i)), fun i ↦ ?_⟩
  have hi := mem_eigenspace_iff.mp (hev i).1
  simpa only [NNReal.coe_mk, inv_inv, hb, ContinuousLinearMap.coe_coe] using hi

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
  obtain ⟨s, b, m, hTm⟩ := exists_hilbertBasis_apply_eq_inv_smul hTc hT
  exact ⟨s, b, m, hTm, fun t ht ↦ b.repr_eq_ofLpMultiplication m hTm hc hx he ht⟩

/-- For a symmetric positive semidefinite compact `T`, every vector `v` orthogonal to the kernel
of `T` is the initial value of a continuous curve on nonnegative times solving `T x' + x = 0` at
positive times. Orthogonality to the kernel is necessary, since `x` takes values in the range of
`T` at positive times. -/
theorem exists_continuousOn_apply_deriv_add_eq_zero [CompleteSpace H]
    (hTc : IsCompactOperator T) (hT : T.IsPositive) {v : H}
    (hv : v ∈ (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ) :
    ∃ x : ℝ → H, x 0 = v ∧ ContinuousOn x (Ici 0) ∧ (∀ s > 0, DifferentiableAt ℝ x s) ∧
      ∀ s > 0, T (deriv x s) + x s = 0 := by
  obtain ⟨s, b, m, hTm⟩ := exists_hilbertBasis_apply_eq_inv_smul hTc hT
  have hp : (2 : ENNReal) ≠ ⊤ := by norm_num
  let M := (ContractionSemigroup.ofLpMultiplication hp m).toStronglyContinuousSemigroup
  let L := b.repr.symm.toContinuousLinearEquiv
  have hderiv {t : ℝ} (ht : 0 < t) : ∃ y, HasDerivAt (fun r ↦ L (M.realOperator r (b.repr v)))
      (L y) t ∧ ∀ i, y i = -(m i : ℝ) * Real.exp (-(t * m i)) * b.repr v i := by
    obtain ⟨y, hy, hyi⟩ := ContractionSemigroup.exists_hasDerivAt_ofLpMultiplication_iteratedDeriv
      hp m (b.repr v) 0 ht
    rw [iteratedDeriv_zero] at hy
    exact ⟨y, L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hy, by simpa using hyi⟩
  refine ⟨fun r ↦ L (M.realOperator r (b.repr v)), ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp [M, L]
  · exact (L.continuous.comp (M.continuous_realOperator_apply _)).continuousOn
  · obtain ⟨y, hy, -⟩ := hderiv ht
    exact hy.differentiableAt
  · obtain ⟨y, hy, hyi⟩ := hderiv ht
    rw [hy.deriv]
    apply b.repr.injective
    ext i
    have hT' : b.repr (T (L y)) i = (m i : ℝ)⁻¹ * y i := by
      rw [b.repr_apply_apply, b.inner_apply_of_apply_eq_smul hTm, ← b.repr_apply_apply]
      simp [L]
    have hM : b.repr (L (M.realOperator t (b.repr v))) i =
        Real.exp (-(t * m i)) * b.repr v i := by
      simp only [L, M, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.apply_symm_apply]
      exact ContractionSemigroup.ofLpMultiplication_realOperator_apply_apply hp m ht.le _ i
    rw [map_add, map_zero, FunLike.coe_add, Pi.add_apply, hT', hM, hyi, FunLike.coe_zero,
      Pi.zero_apply]
    by_cases hm : (m i : ℝ) = 0
    · have hker : b i ∈ LinearMap.ker (T : H →ₗ[ℝ] H) := by simp [hTm, hm]
      rw [b.repr_apply_apply, (Submodule.mem_orthogonal _ _).1 hv _ hker]
      simp
    · field_simp
      ring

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
  obtain ⟨s, b, m, -, h⟩ := exists_hilbertBasis_repr_eq_ofLpMultiplication hTc hT hc hx he
  have hp : (2 : ENNReal) ≠ ⊤ := by norm_num
  let M := (ContractionSemigroup.ofLpMultiplication hp m).toStronglyContinuousSemigroup
  let f := fun r ↦ M.realOperator r (b.repr (x 0))
  let L := b.repr.symm.toContinuousLinearEquiv
  have hderiv {k : ℕ} {r : ℝ} (hr : 0 < r) :
      HasDerivAt (L ∘ iteratedDeriv k f) (L (iteratedDeriv (k + 1) f r)) r := by
    obtain ⟨z, hz, -⟩ := ContractionSemigroup.exists_hasDerivAt_ofLpMultiplication_iteratedDeriv
      hp m (b.repr (x 0)) k hr
    rw [iteratedDeriv_succ, hz.deriv]
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hz
  have horbit : EqOn x (L ∘ f) (Ioi 0) := by
    intro r hr
    simp only [Function.comp_apply, L, f, M, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [← h r hr, LinearIsometryEquiv.symm_apply_apply]
  have htransfer : EqOn (iteratedDeriv n x) (L ∘ iteratedDeriv n f) (Ioi 0) := by
    intro r hr
    rw [horbit.iteratedDeriv_of_isOpen isOpen_Ioi n hr]
    simp only [Function.comp_apply, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, ContinuousLinearEquiv.coe_coe]
  have hc' := (hderiv ht).congr_of_eventuallyEq
    (htransfer.eventuallyEq_of_mem (Ioi_mem_nhds ht))
  refine ⟨hc'.differentiableAt, ?_⟩
  rw [htransfer ht, Function.comp_apply]
  simpa only [L, f, M, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map] using
    ContractionSemigroup.norm_ofLpMultiplication_iteratedDeriv_le hp m (b.repr (x 0)) n ht

end ContinuousLinearMap
