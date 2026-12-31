/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.CauchyProblem.InverseEvolution
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Derivatives
public import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Smoothing for equations with a compact positive inverse

A continuous pivot-space curve solving `T x' + x = 0` at positive times, for a symmetric
positive semidefinite compact operator `T`, has positive-time derivatives bounded by
`n! t⁻ⁿ ‖x(0)‖`. The compact spectral theorem supplies a Hilbert eigenbasis of `T`, in which
the evolution acts on the coefficients by the multiplication semigroup with multiplier `1 / μ`,
where `μ` is the eigenvalue of `T` (`HilbertBasis.repr_eq_ofLpMultiplication`).

When the initial value lies in the range of `T`, say `x(0) = T g`, one derivative is gained: the
`(n + 1)`st derivative is bounded by `n! t⁻ⁿ ‖g‖`. For the heat equation with zero Dirichlet
boundary values this is the smoothing of initial data `v ∈ H¹₀(Ω)` with `Δv ∈ L²(Ω)`, used for the
smooth-data Galerkin error estimate.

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

/-- If the coefficients of `x` in a Hilbert basis agree with a curve `f` in `ℓ²` at positive
times, then every positive-time derivative of `x` has the corresponding derivative of `f` as
coefficients. -/
private theorem eqOn_iteratedDeriv_repr_symm {ι : Type*} (b : HilbertBasis ι ℝ H)
    {f : ℝ → lp (fun _ : ι ↦ ℝ) 2} (h : ∀ t > 0, b.repr (x t) = f t) (n : ℕ) :
    EqOn (iteratedDeriv n x) (fun r ↦ b.repr.symm (iteratedDeriv n f r)) (Ioi 0) := by
  let L := b.repr.symm.toContinuousLinearEquiv
  have horbit : EqOn x (L ∘ f) (Ioi 0) := by
    intro r hr
    simp only [Function.comp_apply, L, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [← h r hr, LinearIsometryEquiv.symm_apply_apply]
  intro r hr
  rw [horbit.iteratedDeriv_of_isOpen isOpen_Ioi n hr, L.iteratedDeriv_comp_left]
  simp only [L, LinearIsometryEquiv.coe_toContinuousLinearEquiv]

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
  have htransfer : EqOn (iteratedDeriv n x) (L ∘ iteratedDeriv n f) (Ioi 0) :=
    eqOn_iteratedDeriv_repr_symm b h n
  have hc' := (hderiv ht).congr_of_eventuallyEq
    (htransfer.eventuallyEq_of_mem (Ioi_mem_nhds ht))
  refine ⟨hc'.differentiableAt, ?_⟩
  rw [htransfer ht, Function.comp_apply]
  simpa only [L, f, M, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map] using
    ContractionSemigroup.norm_ofLpMultiplication_iteratedDeriv_le hp m (b.repr (x 0)) n ht

/-- Positive-time smoothing for initial data in the range of `T`. Let `x` be a continuous curve on
nonnegative times solving `T x' + x = 0` at positive times, for a symmetric positive semidefinite
compact `T`, and let `x 0 = T g`. At every positive time the `(n + 1)`st derivative has norm at
most `n! / t^n` times `‖g‖`; in particular `‖x'(t)‖ ≤ ‖g‖` and `‖x''(t)‖ ≤ ‖g‖ / t`. For the heat
equation, where `T` is the inverse of the negative Dirichlet Laplacian, let the solution have
initial value `v = T g`, that is, `v ∈ H¹₀(Ω)` with `-Δv = g ∈ L²(Ω)`. Then its `(n + 1)`st time
derivative is bounded by `n! t⁻ⁿ ‖Δv‖`; in particular `‖u'(t)‖ ≤ ‖Δv‖`. -/
theorem norm_iteratedDeriv_succ_le_of_apply_deriv_add_eq_zero_of_eq_apply [CompleteSpace H]
    (hTc : IsCompactOperator T) (hT : T.IsPositive) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ s > 0, DifferentiableAt ℝ x s) (he : ∀ s > 0, T (deriv x s) + x s = 0)
    {g : H} (hg : x 0 = T g) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖iteratedDeriv (n + 1) x t‖ ≤ n.factorial / t ^ n * ‖g‖ := by
  obtain ⟨s, b, m, hTm, h⟩ := exists_hilbertBasis_repr_eq_ofLpMultiplication hTc hT hc hx he
  have hp : (2 : ENNReal) ≠ ⊤ := by norm_num
  let M := (ContractionSemigroup.ofLpMultiplication hp m).toStronglyContinuousSemigroup
  -- The coefficients of `x 0 = T g` are those of `g` divided by the multiplier.
  have hcoef (i : s) : b.repr (x 0) i = (m i : ℝ)⁻¹ * b.repr g i := by
    rw [hg, b.repr_apply_apply, b.repr_apply_apply, ← ContinuousLinearMap.coe_coe T,
      ← hT.isSymmetric (b i) g, ContinuousLinearMap.coe_coe, hTm, real_inner_smul_left]
  rw [eqOn_iteratedDeriv_repr_symm b h (n + 1) ht, LinearIsometryEquiv.norm_map]
  calc
    _ ≤ ‖iteratedDeriv n (fun r ↦ M.realOperator r (b.repr g)) t‖ :=
      lp.norm_mono (by norm_num) fun i ↦ by
        simp only [M, ContractionSemigroup.ofLpMultiplication_iteratedDeriv_apply hp m _ _ ht,
          hcoef, Real.norm_eq_abs]
        -- `(-m)^(n+1) e^{-tm} m⁻¹ = (-m)^n e^{-tm} (-(m m⁻¹))`, and `0 ≤ m m⁻¹ ≤ 1`.
        have hm : |-((m i : ℝ) * (m i : ℝ)⁻¹)| ≤ 1 := by
          rw [abs_neg, abs_of_nonneg (by positivity)]
          exact mul_inv_le_one
        calc
          _ = |(-(m i : ℝ)) ^ n * Real.exp (-(t * m i)) * b.repr g i| *
              |-((m i : ℝ) * (m i : ℝ)⁻¹)| := by
            rw [← abs_mul]
            congr 1
            ring
          _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) hm
    _ ≤ n.factorial / t ^ n * ‖b.repr g‖ :=
      ContractionSemigroup.norm_ofLpMultiplication_iteratedDeriv_le hp m (b.repr g) n ht
    _ = _ := by rw [LinearIsometryEquiv.norm_map]

end ContinuousLinearMap
